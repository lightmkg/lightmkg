import asyncio
import json
import os
import re
import random
import sys
import hashlib
import socket
import signal
import ipaddress
import math
from typing import Dict, Optional

# Ensure the app directory is on the Python path
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))

import secrets
import time
import uuid
import aiofiles
from datetime import datetime, timedelta
from zoneinfo import ZoneInfo
from urllib.parse import quote, parse_qsl
from collections import deque, defaultdict
import base64
import io
import shutil
import tarfile
import subprocess
import tempfile
import logging

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
logger = logging.getLogger("Spider-Gateway")

try:
    import qrcode
    from PIL import Image
    QR_AVAILABLE = True
except ImportError:
    QR_AVAILABLE = False
    logger.warning("qrcode/PIL not installed -- QR endpoints will return 501")

from pathlib import Path

from fastapi import FastAPI, Request, HTTPException, WebSocket, WebSocketDisconnect, Depends
from fastapi.responses import Response, HTMLResponse, JSONResponse, RedirectResponse, FileResponse
from fastapi.staticfiles import StaticFiles
from fastapi.middleware.cors import CORSMiddleware
import uvicorn
import httpx

# Import xhttp_siz10 router (must come after app is created)
# xhttp_siz10 does `from main import ...`. When run as `python main.py` this
# module is named `__main__`; alias ourselves as `main` so submodule imports
# resolve to THIS module (prevents a second, circular copy of main).
import sys as _sys
_sys.modules.setdefault("main", _sys.modules[__name__])

from lite import CloudflareWorkerError, cf_disabled
cf_attach_worker_domain = cf_delete_worker_domain = cf_deploy_worker_domain = cf_disabled
cf_list_accounts = cf_list_zones = cf_sync_worker_domain_users = cf_disabled

# Telegram Web Proxy (TWP): framing, MTProxy crypto, signing key and relay.
import twp as _twp

# Tunnel Management (TM): multi-server tunnel-chain control plane. It owns the
# graph overlay, the topology/role/route algorithm and the TM inbound; it reuses
# the Node storage, the API-key channel and the VLESS relay pipeline that are
# already defined here. Imported after the `main` alias above so its lazy
# `sys.modules["main"]` lookups always resolve to THIS module.
from lite import tm as _tm, relays as _relays

_tm_load_state = _tm.load_state
_tm_dump_state = _tm.dump_state

IRAN_TZ = ZoneInfo("Asia/Tehran")

app = FastAPI(title="Scorpion", docs_url=None, redoc_url=None)

# Import and include xhttp_siz10 router - deferred until globals are defined
xhttp_router = None

PANEL_PORT = 8080


def _env_port(default: int = PANEL_PORT) -> int:
    """Return the canonical SpiderPanel listen port.

    Provider-injected PORT values are intentionally ignored. The panel itself
    always listens on 8080; a platform reverse proxy may still expose another
    public port/domain in front of it.
    """
    return PANEL_PORT


CONFIG = {
    "port": PANEL_PORT,
    "secret": os.environ.get("SECRET_KEY", "spider-panel-secret-key-v2"),
    # Public host is discovered at runtime. Never use localhost as a public
    # endpoint or as a value embedded in client configs.
    "host": "",
}

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=True,
    allow_methods=["*"],
    allow_headers=["*"],
)

# ── Persistence ───────────────────────────────────────────────────────────────
DATA_DIR = Path(os.environ.get("DATA_DIR", "/data"))
DATA_FILE = DATA_DIR / "spider_state.json"
SAVE_LOCK = asyncio.Lock()

# ── Official MTProxy runtime paths/settings ──────────────────────────────────
# Every Telegram inbound owns one MTProxy process. The process listens on the
# inbound's Internal Port (-H). Its statistics socket is localhost-only and
# must be unique per inbound so multiple Telegram inbounds cannot collide.
TG_DIR = DATA_DIR / "mtproxy"
BIN = Path(os.environ.get("MTPROXY_BIN", "/usr/local/bin/mtproto-proxy"))
if not BIN.exists():
    _project_mtproxy = Path(os.path.dirname(os.path.abspath(__file__))) / "mtproto-proxy"
    if _project_mtproxy.exists():
        BIN = _project_mtproxy
SECRET_RE = re.compile(r"^[0-9a-fA-F]{32}$")
WORKERS = max(1, int(os.environ.get("MTPROXY_WORKERS", "1") or "1"))
STATS_BASE = max(1024, int(os.environ.get("MTPROXY_STATS_BASE", "18080") or "18080"))

def _mtproxy_bin_path() -> Path:
    """Resolve MTProxy binary at runtime so post-import installs are honored."""
    configured = Path(os.environ.get("MTPROXY_BIN", "")).expanduser() if os.environ.get("MTPROXY_BIN") else None
    candidates = [
        configured,
        Path("/usr/local/bin/mtproto-proxy"),
        Path(os.path.dirname(os.path.abspath(__file__))) / "mtproto-proxy",
    ]
    for candidate in candidates:
        if candidate and candidate.exists() and candidate.is_file():
            return candidate
    return BIN

# ── IP scanner live-saved files (first 10 working IPs per source) ─────────────
SCANNED_DIR = Path(os.path.dirname(os.path.abspath(__file__))) / "data" / "scanned"
# Fallback to DATA_DIR if the project-local dir doesn't exist (e.g. /data on Railway)
if not SCANNED_DIR.exists():
    SCANNED_DIR = DATA_DIR / "scanned"
_SCANNED_TYPES = {"cf", "railway", "spf-ip", "spf-sni"}
_SCANNED_MAX = 10
# Monotonic per-type sequence number for /api/scanner/save. Every write carries
# the seq it last saw; the server rejects stale writes (seq mismatch) so a
# clear() can never be overwritten by a scan save that was already in flight.
SCANNED_SEQ: dict = {}


def _read_scanned_ips(ctype: str) -> list:
    """Return the saved ip:port entries for a scanned source (first 10)."""
    if ctype not in _SCANNED_TYPES:
        return []
    f = SCANNED_DIR / f"{ctype}.txt"
    if not f.is_file():
        return []
    out, seen = [], set()
    for line in f.read_text(errors="ignore").splitlines():
        line = line.strip()
        if not line:
            continue
        if ":" in line:
            ip, _, port = line.rpartition(":")
        elif " " in line:
            ip, _, port = line.partition(" ")
        elif "|" in line:
            # spf-sni format: sni|ip:port
            continue
        else:
            ip, port = line, "443"
        ip, port = ip.strip(), port.strip()
        if not ip or not port:
            continue
        tok = f"{ip}:{port}"
        if tok in seen:
            continue
        seen.add(tok)
        out.append(tok)
        if len(out) >= _SCANNED_MAX:
            break
    return out


def _save_scanned_ips(ctype: str, entries: list, replace: bool = False) -> list:
    """Persist ip:port entries to the source file, capped at first 10.

    merge=True keeps existing entries and appends new ones (used when saving
    one newly-found IP); replace=True writes entries as the new list (used by
    the scanner to keep the file in sync with the current best-10).
    """
    if ctype not in _SCANNED_TYPES:
        return []
    try:
        SCANNED_DIR.mkdir(parents=True, exist_ok=True)
    except Exception:
        return _read_scanned_ips(ctype)
    merged, seen = [], set()
    if not replace:
        merged = list(_read_scanned_ips(ctype))
        seen = set(merged)
    for e in entries:
        e = str(e).strip()
        if not e or e in seen:
            continue
        seen.add(e)
        merged.append(e)
    merged = merged[:_SCANNED_MAX]
    try:
        f = SCANNED_DIR / f"{ctype}.txt"
        f.write_text("\n".join(merged) + ("\n" if merged else ""), encoding="utf-8")
    except Exception as e:
        logger.warning(f"Could not save scanned ips: {e}")
    return merged

def _is_real_listener_inbound(ib: dict) -> bool:
    proto = str(ib.get("protocol") or "").lower()
    sec = str(ib.get("security") or "").lower()
    return proto == "telegram" or proto == "reality" or sec == "reality"


def _listener_port_in_use(port: int, exclude_id: str | None = None) -> str | None:
    try:
        port = int(port)
    except Exception:
        return "invalid"
    if port == int(CONFIG.get("port") or 8080):
        return "panel"
    for iid, ib in INBOUNDS.items():
        if exclude_id is not None and str(iid) == str(exclude_id):
            continue
        if not _is_real_listener_inbound(ib):
            continue
        try:
            ip = int(ib.get("port") or 0)
        except Exception:
            continue
        if ip == port:
            return str(iid)
    return None


def _validate_listener_port(port: int, exclude_id: str | None = None) -> None:
    try:
        port = int(port)
    except Exception:
        raise HTTPException(status_code=400, detail="Internal Port must be a number")
    if not 1 <= port <= 65535:
        raise HTTPException(status_code=400, detail="Internal Port must be between 1 and 65535")
    owner = _listener_port_in_use(port, exclude_id=exclude_id)
    if owner == "panel":
        raise HTTPException(status_code=409, detail=f"Internal Port {port} is already used by the SpiderPanel HTTP server")
    if owner and owner != "invalid":
        raise HTTPException(status_code=409, detail=f"Internal Port {port} is already used by inbound {owner}")


async def load_state():
    global LINKS, AUTH, SUBS, USERS, SETTINGS, GROUPS, IP_POOL, IP_BLACKLIST, INBOUNDS, NODES, PENDING_NODE_DELETIONS, PROXIES
    try:
        DATA_DIR.mkdir(parents=True, exist_ok=True)
        if DATA_FILE.exists():
            async with aiofiles.open(DATA_FILE, "r", encoding="utf-8") as f:
                raw = await f.read()
            data = json.loads(raw)
            LINKS.update(data.get("links", {}))
            SUBS.update(data.get("subs", {}))
            USERS.update(data.get("users", {}))
            # Always load saved password hash (no secret-key guard — causes password reset bugs)
            if "password_hash" in data:
                AUTH["password_hash"] = data["password_hash"]
            # Also store saved_secret so future saves remain consistent
            if "saved_secret" in data:
                CONFIG["secret"] = data["saved_secret"]
            if "settings" in data:
                SETTINGS.update(data["settings"])
            if SETTINGS.get("domain") and not SETTINGS.get("domain_source"):
                SETTINGS["domain_source"] = "saved"
            # Accept both the current nested settings format and the canonical
            # top-level state keys used by the Node replication architecture.
            if data.get("panel_api_key"):
                SETTINGS["panel_api_key"] = str(data.get("panel_api_key") or "").strip()
            if isinstance(data.get("server_info"), dict):
                SETTINGS.update({
                    k: v for k, v in data["server_info"].items()
                    if k in {"server_ip", "public_ip", "country", "country_code", "country_flag", "server_info_detected_at", "detected_at"}
                })
                if data["server_info"].get("public_ip") and not SETTINGS.get("server_ip"):
                    SETTINGS["server_ip"] = data["server_info"]["public_ip"]
                if data["server_info"].get("detected_at") and not SETTINGS.get("server_info_detected_at"):
                    SETTINGS["server_info_detected_at"] = data["server_info"]["detected_at"]
            # Migrate legacy `security_token` into the canonical panel API key.
            legacy_key = str(SETTINGS.get("security_token") or "").strip()
            panel_key = str(SETTINGS.get("panel_api_key") or legacy_key or "").strip()
            if not panel_key:
                panel_key = "spdr_" + secrets.token_urlsafe(24)
            if not panel_key.startswith("spdr_"):
                panel_key = "spdr_" + panel_key
            SETTINGS["panel_api_key"] = panel_key
            SETTINGS["security_token"] = panel_key
            GROUPS.update(data.get("groups", {}))
            INBOUNDS.update(data.get("inbounds", {}))
            NODES.update(data.get("nodes", {}))
            PENDING_NODE_DELETIONS.update(data.get("pending_node_deletions", {}))
            BOT_ORDERS.update(data.get("bot_orders", {}))
            if isinstance(data.get("proxies"), dict):
                PROXIES.update(data["proxies"])
            # Per-user Web Proxy secrets, keyed by the built-in inbound id.
            # Reused across restarts — never regenerated on load.
            _wps = data.get("web_proxy_secrets")
            if isinstance(_wps, dict):
                WEB_PROXY_SECRETS.clear()
                for _iid, _mapping in _wps.items():
                    if isinstance(_mapping, dict):
                        WEB_PROXY_SECRETS[str(_iid)] = {
                            str(k): str(v) for k, v in _mapping.items()
                            if re.fullmatch(r"[0-9a-f]{32}", str(v or ""))
                        }
            IP_POOL.clear()
            IP_POOL.extend(data.get("ip_pool", []))
            IP_BLACKLIST.clear()
            IP_BLACKLIST.update(data.get("ip_blacklist", []))
            if isinstance(data.get("vercel_domain"), dict):
                _saved_vercel = data["vercel_domain"]
                VERCEL.update(_saved_vercel)
                # Saved configurations made by the previous XHTTP relay have no
                # protocol marker; they must be removed and redeployed because
                # a Vercel project contains its own immutable relay code.
                VERCEL["legacy_protocol"] = bool(
                    VERCEL.get("connected") and str(_saved_vercel.get("protocol") or "").lower() != "ws"
                )
                if VERCEL["legacy_protocol"]:
                    # Keep the legacy marker in persisted state across unrelated
                    # save_state() calls until the admin deletes/recreates it.
                    VERCEL["protocol"] = "xhttp"
                # A deployment lock is process-local and must never survive restart.
                VERCEL["deploying"] = False
                # Old/partial state is tolerated, but an incomplete connection
                # is never exposed as connected to the browser.
                if not VERCEL.get("token") or not VERCEL.get("project_name") or not VERCEL.get("domain"):
                    VERCEL["connected"] = False
            if isinstance(data.get("worker_domain"), dict):
                WORKER_DOMAIN.update(data["worker_domain"])
                WORKER_DOMAIN["deploying"] = False
                if not all(WORKER_DOMAIN.get(k) for k in ("token", "account_id", "worker_name")):
                    WORKER_DOMAIN["connected"] = False
            if isinstance(data.get("worker"), dict):
                # Preserve connected=True state from saved state; don't let startup logic reset it.
                was_connected = data["worker"].get("connected", False)
                WORKER.update(data["worker"])
                if was_connected:
                    WORKER["connected"] = True
            # Tunnel Management: the graph overlay is restored as-is; the
            # servers it points at are the ordinary Node records loaded above.
            _tm_load_state(data.get("tm"))
            logger.info(f"State loaded: {len(LINKS)} links, {len(SUBS)} subs, {len(USERS)} users, {len(GROUPS)} groups, {len(IP_POOL)} ips, {len(INBOUNDS)} inbounds, {len(NODES)} nodes")
    except Exception as e:
        logger.warning(f"Could not load state: {e}")
    # Rebuild path index from all users and links
    _rebuild_path_index()
    # Migrate: auto-create links for users that have config_uuid but no link
    _migrate_user_links()
    # Migrate: legacy bare-hex config UUIDs → proper hyphenated UUIDs
    _migrate_user_uuids()
    # Rebuild again so the re-keyed links/paths are indexed.
    _rebuild_path_index()
    if normalize_relay_links():
        asyncio.create_task(save_state())


def _migrate_user_links():
    """Ensure every user with a config_uuid has a corresponding link in LINKS."""
    created = 0
    for uid, u in USERS.items():
        cuuid = u.get("config_uuid")
        if not cuuid:
            continue
        if cuuid in LINKS:
            continue
        LINKS[cuuid] = {
            "label": u.get("username", uid),
            "limit_bytes": u.get("traffic_limit_bytes", 0),
            "used_bytes": u.get("traffic_used_bytes", 0),
            "created_at": u.get("created_at", datetime.now().isoformat()),
            "active": (u.get("status", "active") == "active"),
            "expires_at": u.get("expire_at"),
            "note": f"لینک کاربر {u.get('username', uid)}",
            "is_default": False,
            "sub_id": None,
            "protocol": u.get("protocol", "vless"),
            "path": (u.get("path") or "").strip().lstrip("/"),
            "user_id": uid,
        }
        created += 1
    if created:
        logger.info(f"_migrate_user_links: created {created} missing links for existing users")


_UUID_RE = re.compile(r"^[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12}$", re.I)


def _is_valid_uuid(s) -> bool:
    return bool(s and _UUID_RE.match(str(s)))


def _migrate_user_uuids():
    """Migrate legacy 32-char (bare-hex) config UUIDs to proper hyphenated UUIDs.

    Old generate_uuid() returned secrets.token_hex(16) with no dashes, which VLESS
    clients and the worker's uuid validation both reject. This rekeys the user,
    its stored path, the synced link, and PATH_INDEX to a valid UUID.
    """
    migrated = 0
    for uid, u in USERS.items():
        cuuid = u.get("config_uuid") or ""
        if _is_valid_uuid(cuuid):
            continue
        new_uuid = str(uuid.uuid4())
        u["config_uuid"] = new_uuid
        # Rewrite any stored path that embeds the old uuid (e.g. /ws/{uuid}).
        old_path = str(u.get("path") or "").strip()
        if old_path:
            u["path"] = old_path.replace(cuuid, new_uuid)
        # Re-key the synced link (keyed by config_uuid) and fix its path.
        if cuuid and cuuid in LINKS:
            link = LINKS.pop(cuuid)
            link_path = str(link.get("path") or "")
            if cuuid and link_path:
                link["path"] = link_path.replace(cuuid, new_uuid)
            LINKS[new_uuid] = link
        # Drop stale PATH_INDEX entries that pointed at the old uuid.
        for k in list(PATH_INDEX.keys()):
            if PATH_INDEX[k] == cuuid:
                PATH_INDEX.pop(k)
        PATH_INDEX[new_uuid] = new_uuid
        migrated += 1
    if migrated:
        logger.info(f"_migrate_user_uuids: migrated {migrated} user UUIDs to hyphenated format")
        asyncio.create_task(save_state())


def _rebuild_path_index():
    """Rebuild PATH_INDEX from all USERS and LINKS with stored paths."""
    PATH_INDEX.clear()
    # From users — store clean path (no /ws/ prefix)
    for uid, u in USERS.items():
        path = (u.get("path") or "").strip().lstrip("/")
        # Strip any old /ws/ prefix from stored paths
        if path.startswith("ws/"):
            path = path[3:]
        config_uuid = u.get("config_uuid") or uid
        if path:
            PATH_INDEX[path] = config_uuid
    # From legacy links
    for lid, link in LINKS.items():
        link_path = (link.get("path") or "").strip().lstrip("/")
        if link_path.startswith("ws/"):
            link_path = link_path[3:]
        if link_path:
            PATH_INDEX[link_path] = lid
    # Backward compat: index by config_uuid for old /ws/{uuid} clients
    for uid, u in USERS.items():
        config_uuid = u.get("config_uuid") or uid
        PATH_INDEX[config_uuid] = config_uuid
    logger.info(f"PATH_INDEX rebuilt: {len(PATH_INDEX)} entries")

async def save_state():
    async with SAVE_LOCK:
        try:
            DATA_DIR.mkdir(parents=True, exist_ok=True)
            _panel_key = _get_panel_api_key_sync() if "_get_panel_api_key_sync" in globals() else str(SETTINGS.get("panel_api_key") or SETTINGS.get("security_token") or "")
            _server_info = {
                "public_ip": str(SETTINGS.get("server_ip") or ""),
                "country": str(SETTINGS.get("country") or ""),
                "country_code": str(SETTINGS.get("country_code") or "").upper(),
                "country_flag": str(SETTINGS.get("country_flag") or "🌐"),
                "detected_at": SETTINGS.get("server_info_detected_at") or None,
            }
            data = {
                "links": dict(LINKS),
                "users": dict(USERS),
                "subs": dict(SUBS),
                "settings": dict(SETTINGS),
                "panel_api_key": _panel_key,
                "server_info": _server_info,
                "groups": dict(GROUPS),
                "inbounds": dict(INBOUNDS),
                "ip_pool": list(IP_POOL),
                "ip_blacklist": list(IP_BLACKLIST),
                "worker": dict(WORKER),
                "vercel_domain": {**VERCEL, "deploying": False},
                "worker_domain": {**WORKER_DOMAIN, "deploying": False},
                "nodes": dict(NODES),
                "pending_node_deletions": dict(PENDING_NODE_DELETIONS),
                "bot_orders": dict(BOT_ORDERS),
                "proxies": dict(PROXIES),
                "web_proxy_secrets": {k: dict(v) for k, v in WEB_PROXY_SECRETS.items()},
                # Tunnel Management owns only its graph overlay here; the server
                # credentials and health live in `nodes` like every other Node.
                "tm": _tm_dump_state(),
                "password_hash": AUTH["password_hash"],
                "saved_secret": CONFIG["secret"],
                "saved_at": datetime.now().isoformat(),
            }
            tmp = DATA_FILE.with_suffix(".tmp")
            async with aiofiles.open(tmp, "w", encoding="utf-8") as f:
                await f.write(json.dumps(data, ensure_ascii=False, indent=2))
            tmp.replace(DATA_FILE)
            try:
                os.chmod(DATA_FILE, 0o600)
            except Exception:
                pass
        except Exception as e:
            logger.warning(f"Could not save state: {e}")

# ── In-memory state ───────────────────────────────────────────────────────────
connections: dict = {}
_USER_SPEED_LIMITERS: dict = {}
stats = {
    "total_bytes": 0,
    "total_requests": 0,
    "total_errors": 0,
    "start_time": time.time(),
}
error_logs: deque = deque(maxlen=500)
activity_logs: deque = deque(maxlen=2000)
hourly_traffic: dict = defaultdict(int)
http_client: httpx.AsyncClient | None = None
LINKS: dict = {}
LINKS_LOCK = asyncio.Lock()
PATH_INDEX: dict = {}          # random_path -> uuid
PATH_INDEX_LOCK = asyncio.Lock()
SUBS: dict = {}
SUBS_LOCK = asyncio.Lock()
USERS: dict = {}
USERS_LOCK = asyncio.Lock()

# ── Remote nodes (other SpiderPanel instances we sync configs to) ──────────────
# node_id -> {domain, api_key, name, added_at, last_status, last_checked,
#             latency_ms, user_count, error}
NODES: dict = {}
NODES_LOCK = asyncio.Lock()
PENDING_NODE_DELETIONS: dict = {}  # node_id -> [{"config_uuid", "queued_at", "username"}]
PENDING_NODE_DELETIONS_LOCK = asyncio.Lock()
NODE_HEARTBEAT_TASK = None

# ── Settings ──────────────────────────────────────────────────────────────
SETTINGS = {
    # Canonical SpiderPanel-to-SpiderPanel API credential. `security_token`
    # remains as a backwards-compatible alias for older features.
    "panel_api_key": "spdr_" + secrets.token_urlsafe(24),
    "server_ip": "",
    "country": "",
    "country_code": "",
    "country_flag": "",
    "server_info_detected_at": "",
    "panel_api_key_rotated_at": "",
    "websocket_mode": True,
    "xhttp_mode": True,
    "default_connection_mode": "ws",  # ws, xhttp, tcp
    "default_tls_ws_ech_preset": "cf-config",
    "max_ip_per_user": 3,
    "bandwidth_limit_mbps": 100,
    "live_monitoring": True,
    "auto_ip_rotation": False,
    "security_token": "spdr_" + secrets.token_urlsafe(24),
    # Custom backgrounds (uploaded by admin)
    "bg_login": "",
    "bg_dashboard": "",
    "bg_sub": "",
    # Panel audio (uploaded by admin)
    "panel_audio": "",
    "panel_audio_enabled": False,
    # Telegram bot automation. The token is stored server-side only and never
    # returned to the browser in full. Channel Bot is scheduled/push-only;
    # Sell Bot reuses the same token for private-chat commands and approvals.
    "telegram_bot": {
        "token": "",
        "channel": {
            "enabled": False,
            "channel": "",
            "interval_minutes": 60,
            "username_prefix": "spider",
            "traffic_limit_gb": 0,
            "expire_days": 30,
            "inbound_id": "",
            "last_run_at": "",
            "last_user_id": "",
            "last_message_id": 0,
            "success_count": 0,
            "error_count": 0,
            "last_error": "",
            "next_run_at": "",
        },
        "sell": {
            "enabled": False,
            "admin_chat_id": "",
            "support_username": "",
            "plan_name": "1 ماهه",
            "price": "",
            "traffic_gb": 50,
            "expire_days": 30,
            "payment_url": "",
            "required_channels": [],
            "welcome_text": "سلام 👋\nبرای مشاهده پلن‌ها /plans را بفرستید.",
            "last_update_at": "",
            "last_error": "",
            "offset": 0,
        },
    },
    # Reality defaults (3x-ui style)
    "reality": {
        "port": 1234,
        "dest": "is1-ssl.mzstatic.com:443",
        "sni": "is1-ssl.mzstatic.com",
        "public_key": "",
        "private_key": "",
        "short_id": "5a3ff5a13d",
        "spiderx": "/",
        "fingerprint": "chrome",
        "external_domain": "",
        "external_port": 443,
    },
    # XHTTP settings (3x-ui style)
    "xhttp": {
        "path": "/",
        "host": "",
        "mode": "auto",
        "xPaddingBytes": "100-1000",
        "scMaxEachPostBytes": "1000000",
        "scMaxBufferedPosts": 30,
        "scStreamUpServerSecs": "20-80",
    },
}
SETTINGS_LOCK = asyncio.Lock()

# ── Inbounds (for user config generation) ────────────────────────────────
INBOUNDS: dict = {}  # inbound_id → {name, protocol, port, network, security, domain, sni, external_port, fingerprint, reality_settings, xhttp_settings, created_at}
# Built-in Web Proxy secrets: inbound_id → {user_id → 32-hex secret}. Kept
# separate from the native MTProxy `telegram_secret` and persisted with state.
WEB_PROXY_SECRETS: dict = {}
WEB_PROXY_SECRETS_LOCK = asyncio.Lock()
INBOUNDS_LOCK = asyncio.Lock()

# ── Groups ─────────────────────────────────────────────────────────────────
GROUPS: dict = {}  # group_id → {name, description, user_ids, ip_pool, rules, created_at}
GROUPS_LOCK = asyncio.Lock()

# ── IP Pool & Blacklist ────────────────────────────────────────────────────
IP_POOL: list = []  # list of {ip, status, latency_ms, location, assigned_user, last_check}
IP_POOL_LOCK = asyncio.Lock()
IP_BLACKLIST: set = set()
IP_BLACKLIST_LOCK = asyncio.Lock()

# ── IP per user tracking ───────────────────────────────────────────────────
USER_IP_MAP: dict = defaultdict(set)  # user_id → set of IPs used
USER_IP_MAP_LOCK = asyncio.Lock()
# Live connection count per (user/link, IP). USER_IP_MAP is a set of *distinct*
# IPs, so a single disconnect used to drop an IP other live connections still
# used and silently free up limit budget.
IP_LIVE: dict = defaultdict(lambda: defaultdict(int))
# IPs an admin assigned by hand — never dropped just because no connection
# from them is open right now.
IP_MANUAL: dict = defaultdict(set)

# ── External proxies (PROXY tab) ───────────────────────────────────────────
# Manual egress proxies the admin adds once and then hands out to users.
# Each proxy gets its own TLS+WS path namespace /px/{proxy_id}/{uuid} so a user
# can hold one config per proxy while every config stays on the panel domain.
#
#   PROXIES[proxy_id] = {
#     id, name, protocol: "socks5"|"http", host, port, username, password,
#     country, country_code, country_flag, active, ping_ms, working,
#     egress_ip, last_test_at, created_at, assigned: {user_id: config_uuid},
#     error
#   }
#
# `password` is stored so a saved proxy keeps working across restarts; it is
# never returned by the API (the list endpoint masks it).
PROXIES: dict = {}
PROXIES_LOCK = asyncio.Lock()

# ── Cloudflare Worker manager ──────────────────────────────────────────────
# Railway only hosts the panel; user traffic flows Client → Worker → Proxy IP.
# The API token lives ONLY here (server-side, persisted to /data state), never
# sent to the frontend. `proxies` maps a country code → {country, proxy, port}.
WORKER: dict = {
    "connected": False,
    "account_id": "",
    "worker_name": "",
    "worker_domain": "",
    "worker_url": "",
    "pages_project_name": "",
    "pages_project_id": "",
    "pages_url": "",
    "token": "",
    # Cloudflare auth email (for Global API Key auth: cfk_... tokens).
    # Control token: a random secret baked into the deployed worker. The panel
    # uses it to call the worker's admin API (update proxy map, etc.) after
    # deploy — the worker only accepts calls carrying this Bearer token.
    "control_token": "",
    # Panel domain injected into the worker so it can expose panel info.
    "panel_domain": "",
    # KV namespace id + title for the worker's dedicated SPIDER_KV binding
    # ({worker_name}-db — one namespace per worker, never shared).
    "kv_namespace_id": "",
    "kv_namespace_title": "",
    # Remote-control status pulled from the worker's /panel/status API.
    "remote_status": "",
    "last_heartbeat": "",
    "worker_users_online": 0,
    "worker_traffic_bytes": 0,
    "worker_user_count": 0,
    "proxies": {},
    "last_sync": "",
    "last_error": "",
    "source_url": "https://raw.githubusercontent.com/NiREvil/vless/main/sub/ProxyIP-Daily.md",
    "auto_sync": True,
    "sync_error": "",
    "sync_count": 0,
    "routing_status": {},
    # Tunnel: dedicated KV + inbound (user → Railway → Worker → site)
    "tunnel_kv_namespace_id": "",
    "tunnel_kv_namespace_title": "",
    "tunnel_enabled": False,
    "tunnel_created_at": "",
    "tunnel_logs": [],
    # Reverse: dedicated KV + mode flag (user → Worker → Railway → site)
    "reverse_kv_namespace_id": "",
    "reverse_kv_namespace_title": "",
}
WORKER_LOCK = asyncio.Lock()
# Serialize source syncs (hourly loop + manual button can't overlap).
WORKER_SYNC_LOCK = asyncio.Lock()

# ── Vercel TLS + WebSocket relay ────────────────────────────────────────────
# The token is server-side only. New Vercel configs use /ws/vl/{uuid}; older
# saved projects are flagged as legacy so they can be deleted and recreated.
VERCEL: dict = {
    "connected": False,
    "deploying": False,
    "token": "",
    "project_name": "",
    "domain": "",
    "url": "",
    "target_domain": "",
    "deploy_id": "",
    "project_id": "",
    "relay_path": "/ws/vl",
    "public_path": "/ws/vl",
    "protocol": "ws",
    "legacy_protocol": False,
    "created_at": "",
    "last_error": "",
}
VERCEL_LOCK = asyncio.Lock()

# Standalone Pages Domain deployments are separate from the Pages-based
# Worker manager above. The Cloudflare token stays in server state only.
WORKER_DOMAIN: dict = {
    "connected": False,
    "deploying": False,
    "token": "",
    "control_token": "",
    "account_id": "",
    "account_name": "",
    "platform": "pages",
    "worker_name": "",
    "pages_project_name": "",
    "pages_project_id": "",
    "worker_domain": "",
    "worker_url": "",
    "kv_namespace_id": "",
    "kv_namespace_title": "",
    "custom_domain": "",
    "custom_domain_id": "",
    "zone_id": "",
    "zone_name": "",
    "created_at": "",
    "last_error": "",
}
WORKER_DOMAIN_LOCK = asyncio.Lock()
WORKER_DOMAIN_SYNC_LOCK = asyncio.Lock()

# ── Telegram Bot automation ─────────────────────────────────────────────────
# One scheduler handles channel publishing. One long-poller handles Sell Bot
# commands. They intentionally share the configured Telegram bot token so a
# single BotFather bot can do both jobs without update-stream conflicts.
BOT_SCHEDULER_TASK = None
BOT_POLL_TASK = None
BOT_WAKE = asyncio.Event()
BOT_ORDERS: dict = {}  # order_id -> {chat_id, username, plan, status, created_at, ...}
BOT_ADMIN_WIZARD: dict = {}  # admin_id -> {mode, step, plan, started_at}
BOT_ADMIN_WIZARD_LOCK = asyncio.Lock()
BOT_ORDERS_LOCK = asyncio.Lock()
BOT_LAST_UPDATE_LOCK = asyncio.Lock()
BOT_CUSTOMER_UI: dict = {}  # chat_id -> {menu_message_id, section, updated_at}
BOT_CUSTOMER_UI_LOCK = asyncio.Lock()
BOT_EXPIRY_TASK = None

# ── Telegram Proxy Instances ────────────────────────────────────────────────
# Maps inbound_id → MTProtoProxyServer instance
TG_PROXY_INSTANCES: dict = {}

# پروتکل‌های پشتیبانی‌شده برای هر کانفیگ
PROTOCOLS = ("vless-ws", "xhttp-packet-up", "xhttp-stream-up", "xhttp-stream-one")

USER_PROTOCOLS = ("vless", "vmess", "trojan", "shadowsocks", "reality")
DEFAULT_PROTOCOL = "vless-ws"

def log_activity(kind: str, message: str, level: str = "info"):
    """ثبت یک رخداد در لاگ فعالیت‌ها (ساخت/حذف/ویرایش کانفیگ، ورود، و...)."""
    activity_logs.append({
        "kind": kind,
        "level": level,
        "message": message,
        "time": datetime.now().isoformat(),
    })

# ── Auth ──────────────────────────────────────────────────────────────────────
SESSION_COOKIE = "spider_session"
SESSION_TTL = 60 * 60 * 24 * 7

def hash_password(pw: str) -> str:
    return hashlib.sha256(f"{pw}{CONFIG['secret']}".encode()).hexdigest()

AUTH = {"password_hash": hash_password(os.environ.get("ADMIN_PASSWORD", "admin"))}
SESSIONS: dict = {}
SESSIONS_LOCK = asyncio.Lock()

async def create_session() -> str:
    token = secrets.token_urlsafe(32)
    async with SESSIONS_LOCK:
        SESSIONS[token] = time.time() + SESSION_TTL
    return token

async def is_valid_session(token: str | None) -> bool:
    if not token:
        return False
    async with SESSIONS_LOCK:
        exp = SESSIONS.get(token)
        if exp is None:
            return False
        if exp < time.time():
            SESSIONS.pop(token, None)
            return False
        return True

async def destroy_session(token: str | None):
    if not token:
        return
    async with SESSIONS_LOCK:
        SESSIONS.pop(token, None)

async def require_auth(request: Request):
    token = request.cookies.get(SESSION_COOKIE)
    if not await is_valid_session(token):
        raise HTTPException(status_code=401, detail="unauthorized")
    return token

async def require_replication_auth(request: Request):
    """Authenticate local admins with the session cookie or remote SpiderPanels
    with X-API-Key. The API-key path is intentionally used only on replication
    endpoints, never as a blanket replacement for the browser session."""
    token = request.cookies.get(SESSION_COOKIE)
    if await is_valid_session(token):
        return {"kind": "session", "token": token}
    key = str(request.headers.get("X-API-Key") or "").strip()
    if not key:
        # Backward compatibility with older SpiderPanel peers. New clients use X-API-Key.
        key = str(request.headers.get("X-Node-Key") or "").strip()
    async with SETTINGS_LOCK:
        expected = str(SETTINGS.get("panel_api_key") or SETTINGS.get("security_token") or "")
    if key and expected and secrets.compare_digest(key, expected):
        return {"kind": "api_key"}
    raise HTTPException(status_code=401, detail="unauthorized")


# ── Reality + Xray helpers ─────────────────────────────────────────────────────
def _valid_mldsa65_seed(value: str) -> bool:
    """Return True only for an ML-DSA-65 seed with Xray's expected 32-byte size."""
    import base64 as b64
    if not value:
        return False
    raw = str(value).strip().replace("-", "+").replace("_", "/")
    raw += "=" * (-len(raw) % 4)
    try:
        return len(b64.b64decode(raw, validate=True)) == 32
    except Exception:
        return False


def _sanitize_mldsa65_settings(rs: dict) -> bool:
    """Drop stale/invalid post-quantum Reality material instead of breaking Xray startup.

    Xray documents mldsa65Seed as optional and generated by `xray mldsa65`.
    Older panel state could contain a 64-byte placeholder seed and a fabricated
    verify key; those values are not a valid ML-DSA-65 keypair.
    """
    changed = False
    seed = str(rs.get("mldsa65_seed") or "").strip()
    if seed and not _valid_mldsa65_seed(seed):
        rs.pop("mldsa65_seed", None)
        changed = True
        logger.warning("Removed invalid Reality mldsa65 seed from persisted state")
    # The verify key is optional too. The previous fallback generated a
    # synthetic value that cannot verify an ML-DSA signature. Remove it unless
    # it has the exact encoded ML-DSA-65 public-key size.
    verify = str(rs.get("mldsa65_verify") or "").strip()
    if verify:
        raw = verify.replace("-", "+").replace("_", "/")
        raw += "=" * (-len(raw) % 4)
        try:
            verify_len = len(__import__("base64").b64decode(raw, validate=True))
        except Exception:
            verify_len = 0
        if verify_len != 1952:
            rs.pop("mldsa65_verify", None)
            changed = True
            logger.warning("Removed invalid Reality mldsa65 verify key")
    if not rs.get("mldsa65_seed") and rs.pop("mldsa65_verify", None) is not None:
        changed = True
        logger.warning("Removed stale Reality mldsa65 verify key")
    return changed


def _xray_gen_keypair(cmd: str, timeout: float = 5.0) -> dict:
    """Run an Xray key-generation command (x25519 | mldsa65) and parse the
    'Name: value' lines. Keys are produced by the Xray binary itself so they
    always match what the running Xray instance expects."""
    import subprocess
    bin_path = _xray_bin_path()
    if not bin_path.exists():
        return {}
    try:
        proc = subprocess.run([str(bin_path), cmd], capture_output=True, text=True, timeout=timeout)
    except Exception as e:
        logger.warning(f"xray {cmd} keygen failed: {e}")
        return {}
    out = {}
    for line in (proc.stdout or "").splitlines():
        if ":" in line:
            k, _, v = line.partition(":")
            out[k.strip().lower()] = v.strip()
    return out


def _gen_reality_settings() -> dict:
    """Generate REALITY keys using the Xray binary itself: the x25519 key pair
    (private + public) via `xray x25519` and the ML-DSA-65 seed/verify via
    `xray mldsa65`. Falls back to the cryptography lib only if Xray is missing.
    short_id is a random hex string (Xray accepts any hex short id)."""
    import base64 as b64
    xk = _xray_gen_keypair("x25519")
    mk = _xray_gen_keypair("mldsa65")
    priv = xk.get("privatekey", "")
    pub = xk.get("password (publickey)", "")
    seed = mk.get("seed", "")
    verify = mk.get("verify", "")
    if priv and pub:
        return {
            "private_key": priv,
            "public_key": pub,
            "short_id": secrets.token_hex(5)[:10],
            "spiderx": "/",
            "dest": "is1-ssl.mzstatic.com:443",
            "mldsa65_seed": seed,
            "mldsa65_verify": verify,
        }
    # Xray not available: fall back to a Python x25519 keypair so the panel
    # still produces a working config shape.
    mldsa_seed = secrets.token_bytes(64)
    try:
        priv_key, pub_key = _xray_x25519_keypair()
        return {
            "private_key": priv_key,
            "public_key": pub_key,
            "short_id": secrets.token_hex(5)[:10],
            "spiderx": "/",
            "dest": "is1-ssl.mzstatic.com:443",
            # ML-DSA is optional; do not persist a synthetic keypair.
        }
    except ImportError:
        return {
            "private_key": "", "public_key": "", "short_id": "5a3ff5a13d",
            "spiderx": "/", "dest": "is1-ssl.mzstatic.com:443",
            # ML-DSA is optional; do not persist a synthetic keypair.
        }


def _xray_x25519_public_key(private_key_b64: str) -> str:
    """Derive the X25519 public key from a base64-encoded private key.

    This ensures the public key in config matches what Xray derives from the
    private key, so Reality handshake works."""
    try:
        from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
        import base64 as b64
        key = private_key_b64.strip()
        # Xray emits unpadded URL-safe base64 (e.g. "uMbq3TC3..."). Padding is
        # required by the decoder, and "-"/"_" are the URL-safe alphabet.
        priv_bytes = b64.urlsafe_b64decode(key + "=" * (-len(key) % 4))
        if len(priv_bytes) != 32:
            return ""
        p = X25519PrivateKey.from_private_bytes(priv_bytes)
        pub_bytes = p.public_key().public_bytes_raw()
        return b64.urlsafe_b64encode(pub_bytes).decode().rstrip("=")
    except Exception:
        return ""


def _xray_x25519_keypair() -> tuple:
    """Generate a fresh X25519 keypair as urlsafe base64 WITHOUT padding — the
    exact format Xray's `x25519` emits and the only format Xray-core accepts for
    Reality privateKey (standard padded base64 is rejected: 'invalid privateKey')."""
    try:
        from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey
        import base64 as b64
        priv = X25519PrivateKey.generate()
        priv_bytes = priv.private_bytes_raw()
        pub_bytes = priv.public_key().public_bytes_raw()
        return (
            b64.urlsafe_b64encode(priv_bytes).decode().rstrip("="),
            b64.urlsafe_b64encode(pub_bytes).decode().rstrip("="),
        )
    except ImportError:
        return "", ""


def _xray_x25519_privkey_norm(private_key: str) -> str:
    """Re-encode a private key as urlsafe base64 without padding (same raw bytes).
    Fixes keys that were stored as standard padded base64, which Xray rejects."""
    try:
        import base64 as b64
        key = (private_key or "").strip()
        if not key:
            return ""
        decoded = b64.urlsafe_b64decode(key + "=" * (-len(key) % 4))
        if len(decoded) != 32:
            return ""
        return b64.urlsafe_b64encode(decoded).decode().rstrip("=")
    except Exception:
        return ""


def _railway_tcp_info() -> dict:
    """Return Railway TCP Proxy routing metadata when TCP Proxy is enabled.

    Railway exposes the externally reachable hostname/port separately from the
    service's internal application port. Telegram MTProto must listen on the
    internal TCP application port, while user links must use the public TCP
    proxy domain/port.
    """
    domain = str(os.getenv("RAILWAY_TCP_PROXY_DOMAIN") or "").strip()
    try:
        public_port = int(str(os.getenv("RAILWAY_TCP_PROXY_PORT") or "0").strip() or 0)
    except Exception:
        public_port = 0
    try:
        app_port = int(str(os.getenv("RAILWAY_TCP_APPLICATION_PORT") or "0").strip() or 0)
    except Exception:
        app_port = 0
    return {"domain": domain, "public_port": public_port, "application_port": app_port,
            "enabled": bool(domain and public_port and app_port)}


def generate_telegram_proxy_link(user_id: str, user: dict, inbound: dict, remark_tag: str = None) -> str:
    """Generate a Telegram Proxy link for a user based on the inbound settings.

    The secret is deterministic per user (derived from config_uuid) and stored
    on the user record so it remains stable across config regenerations.
    """
    # telegram_proxy merged into main.py

    username = user.get("username", user_id)
    config_uuid = user.get("config_uuid", user_id)
    tg = inbound.get("telegram_settings") or {}

    # Telegram inbound settings are authoritative. Railway TCP variables are
    # advisory only and must not override what the user entered in the inbound.
    external_domain = str(tg.get("external_domain") or inbound.get("external_domain") or "").strip()
    try:
        external_port = int(tg.get("external_port") or inbound.get("external_port") or 0)
    except Exception:
        external_port = 0
    if not external_domain or not external_port:
        return ""

    # Use a stored, validated secret. Older users are migrated lazily here and
    # the value is written back to the in-memory record before the link is sent.
    secret = str(user.get("telegram_secret") or "").strip().lower()
    if not SECRET_RE.fullmatch(secret):
        secret = derive_secret_from_uuid(config_uuid)
        user["telegram_secret"] = secret
        global_user = USERS.get(user_id)
        if global_user is not None:
            global_user["telegram_secret"] = secret
        try:
            loop = asyncio.get_running_loop()
            loop.create_task(save_state())
        except RuntimeError:
            pass

    # Note: Telegram t.me/proxy links don't support #remark fragment like VLESS links
    # The name is set by the user in the Telegram app after adding the proxy
    link = f"https://t.me/proxy?server={external_domain}&port={external_port}&secret={secret}"
    return link


XRAY_URL = "https://github.com/XTLS/Xray-core/releases/download/v26.3.27/Xray-linux-64.zip"


# ══════════════════════════════════════════════════════════════════════════════
# ── Built-in Web Proxy inbound (telegram-webproxy) ──────────────────────────
# ══════════════════════════════════════════════════════════════════════════════
# A single system inbound, auto-created on first boot and migrated into
# existing installations. It owns no local TCP listener: it reuses the panel's
# own public TLS + WebSocket entry point (Railway terminates 443 and forwards
# HTTPS/WSS to this application on 8080).
WEB_PROXY_INBOUND_NAME = "Web Proxy"
WEB_PROXY_PROTOCOL = "telegram-webproxy"
WEB_PROXY_MANAGED_KIND = "webproxy"
WEB_PROXY_INBOUND_ID = "webproxy"
WEB_PROXY_PUBLIC_PORT = 443
WEB_PROXY_BRIDGE_PATH = "/"
WEB_PROXY_SESSION_PATH = "/api/v1/session"
WEB_PROXY_WS_PATH = "/api/v1/ws"

# Resolves SPIDER_TWP_SIGNING_KEY / the persisted fallback key exactly once.
TWP_SIGNING = _twp.SigningKeyStore(DATA_DIR)
# Bound through a callable so a swapped store (env override, restored state,
# tests) is picked up without rebuilding the registry.
TWP_SESSIONS = _twp.SessionRegistry(lambda: TWP_SIGNING.get())


def _twp_spawn(coro) -> None:
    """Persist state without ever raising when no event loop is running.

    The Web Proxy helpers are callable from sync contexts (config generation,
    tests) as well as async handlers, so a missing loop must not break them —
    the state is still in memory and the next regular save persists it.
    """
    try:
        loop = asyncio.get_running_loop()
    except RuntimeError:
        coro.close()
        return
    loop.create_task(coro)


def is_web_proxy_inbound(inbound: dict | None) -> bool:
    if not inbound:
        return False
    return (str(inbound.get("protocol") or "").lower() == WEB_PROXY_PROTOCOL
            or str(inbound.get("_managed_kind") or "") == WEB_PROXY_MANAGED_KIND
            or str(inbound.get("name") or "").strip() == WEB_PROXY_INBOUND_NAME)


def find_web_proxy_inbound_id() -> str | None:
    """Return the id of the built-in inbound, preferring the stable id."""
    matches = [iid for iid, ib in INBOUNDS.items() if is_web_proxy_inbound(ib)]
    if not matches:
        return None
    if WEB_PROXY_INBOUND_ID in matches:
        return WEB_PROXY_INBOUND_ID
    # A compatible inbound predates the stable id: adopt the first match.
    return matches[0]


def web_proxy_hostname() -> str:
    """Canonical public hostname — never an arbitrary incoming Host header.

    Precedence is the panel's existing rule: an explicitly trusted manual
    domain wins, then platform variables (including RAILWAY_PUBLIC_DOMAIN),
    then whatever the resolver has already learned.
    """
    return _safe_host(SETTINGS.get("domain"), get_host())


def web_proxy_status() -> tuple[str, str]:
    """Return ``(status, detail)`` where status is enabled|disabled|not_ready."""
    ib = INBOUNDS.get(find_web_proxy_inbound_id() or "")
    if not ib:
        return "not_ready", "The built-in Web Proxy inbound is missing."
    if not ib.get("enabled", True):
        return "disabled", "Web Proxy is disabled by the administrator."
    if not web_proxy_hostname():
        return "not_ready", (
            "No public hostname is known yet. Set the panel domain or "
            "RAILWAY_PUBLIC_DOMAIN so links can be generated."
        )
    if not TWP_SIGNING.get():
        detail = TWP_SIGNING.error or (
            f"Set the {_twp.SIGNING_KEY_ENV} environment variable, or give the "
            "panel a writable data directory so a signing key can be persisted."
        )
        return "not_ready", detail
    return "enabled", ""


def _web_proxy_secret_map(inbound_id: str) -> dict:
    return WEB_PROXY_SECRETS.setdefault(str(inbound_id), {})


def web_proxy_secret(user_id: str, inbound_id: str | None = None) -> str:
    """Return the stored secret for an assigned user, or ''."""
    iid = inbound_id or find_web_proxy_inbound_id()
    if not iid:
        return ""
    return str(_web_proxy_secret_map(iid).get(str(user_id)) or "")


def ensure_web_proxy_secret(user_id: str, inbound_id: str | None = None) -> str:
    """Create the per-user secret on assignment, reusing it across restarts.

    Never derived from `telegram_secret`: the native MTProxy secret and the Web
    Proxy secret are independent credentials.
    """
    iid = inbound_id or find_web_proxy_inbound_id()
    if not iid:
        return ""
    mapping = _web_proxy_secret_map(iid)
    uid = str(user_id)
    existing = str(mapping.get(uid) or "")
    if re.fullmatch(r"[0-9a-f]{32}", existing):
        return existing
    secret = secrets.token_hex(16)  # cryptographically random, 16 bytes
    mapping[uid] = secret
    user = USERS.get(uid)
    if user is not None:
        user["webproxy_secret"] = secret
    _twp_spawn(save_state())
    return secret


def revoke_web_proxy_secret(user_id: str, inbound_id: str | None = None) -> None:
    """Drop the secret so a later reassignment mints a fresh one."""
    iid = inbound_id or find_web_proxy_inbound_id()
    if not iid:
        return
    mapping = _web_proxy_secret_map(iid)
    if mapping.pop(str(user_id), None) is None:
        return
    user = USERS.get(str(user_id))
    if user is not None:
        user.pop("webproxy_secret", None)
    _twp_spawn(save_state())


def _user_selected_inbounds(user: dict) -> list[str]:
    """The user's inbound selection, preferring an explicit (possibly empty) list.

    An explicitly empty ``inbound_ids`` means "nothing selected" and must NOT
    fall back to the legacy single ``inbound_id`` — otherwise unassigning a
    user would keep their Web Proxy credential alive.
    """
    selected = user.get("inbound_ids")
    if selected is None:
        primary = user.get("inbound_id")
        return [str(primary)] if primary else []
    return [str(x) for x in selected]


def _user_assigned_to_web_proxy(user: dict) -> bool:
    """True when the user selected the built-in inbound (or a pre-migration twin)."""
    canonical = find_web_proxy_inbound_id()
    for raw in _user_selected_inbounds(user):
        if raw == canonical or is_web_proxy_inbound(INBOUNDS.get(raw)):
            return True
    return False


def reconcile_web_proxy_secret(user_id: str, user: dict) -> str:
    """Mint the secret on assignment, drop it on unassignment.

    Called whenever a user's inbound selection changes. Unassigning revokes the
    secret immediately, so a later reassignment mints a fresh one rather than
    resurrecting the revoked credential.
    """
    iid = find_web_proxy_inbound_id()
    if not iid:
        return ""
    if _user_assigned_to_web_proxy(user):
        return ensure_web_proxy_secret(user_id, iid)
    revoke_web_proxy_secret(user_id, iid)
    return ""


def web_proxy_user_authorized(user_id: str, user: dict | None = None) -> bool:
    """True only while this user may actually use the Web Proxy right now."""
    status, _ = web_proxy_status()
    if status != "enabled":
        return False
    record = user if user is not None else USERS.get(str(user_id))
    if record is None:
        return False
    if not _user_assigned_to_web_proxy(record):
        return False
    return is_user_allowed(record)


def generate_web_proxy_link(user_id: str, user: dict | None = None) -> str:
    """Build ``https://t.me/webproxy?server=<host>&secret=<user secret>``.

    The `server` parameter carries the bare hostname only — no scheme, no
    internal application port, no path. Port 443 is the HTTPS default and is
    deliberately never appended.

    Emission is gated on the *inbound* being enabled and ready plus a valid
    assignment — the same rule as every other protocol, so a disabled user's
    subscription still renders (marked inactive) instead of 404-ing. Whether
    the credential may actually be *used* is enforced separately by
    :func:`web_proxy_user_authorized` at the bridge, bootstrap and WebSocket.
    """
    status, _ = web_proxy_status()
    if status != "enabled":
        return ""
    if user is None:
        user = USERS.get(str(user_id))
    if not user or not _user_assigned_to_web_proxy(user):
        return ""
    host = web_proxy_hostname()
    if not host:
        return ""
    secret = web_proxy_secret(user_id)
    if not secret:
        return ""
    return f"https://t.me/webproxy?server={host}&secret={secret}"


async def invalidate_web_proxy_user(user_id: str, reason: str = "user_unauthorized") -> int:
    """Terminate every live relay session belonging to one user."""
    return await TWP_SESSIONS.drop_user(str(user_id), reason)


def web_proxy_inbound_view(inbound_id: str, inbound: dict) -> dict:
    """Inbound row for the admin table: public metadata plus live status."""
    status, detail = web_proxy_status()
    assigned = [
        {
            "user_id": uid,
            "username": USERS[uid].get("username", uid),
            "has_secret": bool(WEB_PROXY_SECRETS.get(inbound_id, {}).get(uid)),
        }
        for uid in USERS
        if _user_assigned_to_web_proxy(USERS[uid])
    ]
    return {
        "inbound_id": inbound_id,
        "name": WEB_PROXY_INBOUND_NAME,
        "protocol": WEB_PROXY_PROTOCOL,
        "inbound_type": "transport",
        "system": True,
        "enabled": bool(inbound.get("enabled", True)),
        "status": status,
        "status_detail": detail,
        "network": "ws",
        "security": "tls",
        "transport": "TLS + WebSocket",
        "display_protocol": "Telegram Web Proxy",
        "domain": web_proxy_hostname(),
        "external_port": WEB_PROXY_PUBLIC_PORT,
        "internal_port": int(inbound.get("internal_port") or CONFIG.get("port") or 8080),
        "bridge_endpoint": WEB_PROXY_BRIDGE_PATH,
        "ws_endpoint": WEB_PROXY_WS_PATH,
        "session_endpoint": WEB_PROXY_SESSION_PATH,
        "signing_key_source": "env" if os.environ.get(_twp.SIGNING_KEY_ENV) else (
            "persisted" if TWP_SIGNING.get() else "missing"),
        "assigned_users": assigned,
        "users_count": len(assigned),
        "created_at": inbound.get("created_at") or datetime.now().isoformat(),
    }


def _find_node_selector_inbound(inbounds: dict) -> tuple[str, dict] | None:
    """Find the dedicated Node selector without mistaking other system inbounds for it.

    Older startup code treated *any* ``system=True`` inbound as the Node
    selector. The built-in Web Proxy is also system-managed, so that predicate
    could rename it to ``Node`` and effectively delete the Web Proxy inbound.
    Identity must be based on the canonical id or Node-specific metadata; the
    legacy fallback only accepts a system inbound literally named ``Node``.
    """
    candidates: list[tuple[int, str, dict]] = []
    for inbound_id, inbound in inbounds.items():
        if not isinstance(inbound, dict):
            continue
        protocol = str(inbound.get("protocol") or "").strip().lower()
        inbound_type = str(inbound.get("inbound_type") or "").strip().lower()
        name = str(inbound.get("name") or "").strip().casefold()
        if inbound_id == "Node":
            priority = 0
        elif protocol == "node" or inbound_type == "node":
            priority = 1
        elif inbound.get("system") is True and name == "node":
            # Compatibility with legacy selector records lacking typed metadata.
            priority = 2
        else:
            continue
        candidates.append((priority, str(inbound_id), inbound))
    if not candidates:
        return None
    _, inbound_id, inbound = min(candidates, key=lambda item: (item[0], item[1]))
    return inbound_id, inbound


def _ensure_node_selector_inbound(inbounds: dict) -> tuple[bool, bool]:
    """Create or normalize the system Node selector in-place.

    Returns ``(changed, created)`` so startup can persist migrations exactly
    once. Crucially, system-managed inbounds without Node-specific identity are
    left untouched.
    """
    node_selector = _find_node_selector_inbound(inbounds)
    if node_selector is None:
        inbounds["Node"] = {
            "name": "Node",
            "protocol": "node",
            "inbound_type": "node",
            "node_ids": [],
            "enabled_node_ids": [],
            "system": True,
            "created_at": datetime.now().isoformat(),
        }
        return True, True

    old_id, old_record = node_selector
    changed = old_id != "Node"
    if old_id != "Node":
        inbounds["Node"] = dict(old_record)
        inbounds.pop(old_id, None)
    node = inbounds["Node"]
    before = dict(node)
    node["name"] = "Node"
    node["protocol"] = "node"
    node["inbound_type"] = "node"
    node["system"] = True
    current_ids = node.get("enabled_node_ids")
    if not isinstance(current_ids, list):
        current_ids = node.get("node_ids") if isinstance(node.get("node_ids"), list) else []
    current_ids = list(dict.fromkeys(str(value).strip() for value in current_ids if str(value).strip()))
    node["enabled_node_ids"] = current_ids
    node["node_ids"] = list(current_ids)
    for obsolete in ("port", "network", "security", "domain", "external_domain", "external_port", "sni", "reality_settings", "xhttp_settings"):
        node.pop(obsolete, None)
    return changed or before != node, False


# ── Startup / Shutdown ────────────────────────────────────────────────────────
@app.on_event("startup")
async def startup():
    global http_client
    limits = httpx.Limits(max_connections=500, max_keepalive_connections=100)
    timeout = httpx.Timeout(30.0, connect=10.0)
    http_client = httpx.AsyncClient(
        limits=limits, timeout=timeout, follow_redirects=True,
    )
    await load_state()
    # Learn the public endpoint from platform variables before generating any
    # default inbound/config. If the platform has not exposed a domain yet,
    # the background resolver keeps retrying until one becomes available.
    await _discover_public_endpoint()
    # Ensure the exact default TLS+WS inbound exists. It is the ONLY inbound
    # served by the FastAPI /ws/{uuid} relay.
    retired_http_ws = False
    async with INBOUNDS_LOCK:
        default_iid = find_default_tls_ws_inbound_id()
        if not default_iid:
            default_iid = "default" if "default" not in INBOUNDS else generate_short_id()
            INBOUNDS[default_iid] = {
                "name": DEFAULT_TLS_WS_INBOUND_NAME,
                "_managed_kind": "default_tls_ws",
                "protocol": "vless", "inbound_type": "transport", "port": 443, "network": "ws", "security": "tls",
                "domain": _safe_host(SETTINGS.get("domain"), get_host()),
                "external_domain": "", "sni": "", "external_port": "",
                "fingerprint": "chrome", "reality_settings": {}, "xhttp_settings": {},
                "ws_settings": {"path": "/ws/{uuid}"},
                "created_at": datetime.now().isoformat(),
            }
            asyncio.create_task(save_state())
            log_activity("inbound", f"اینباند {DEFAULT_TLS_WS_INBOUND_NAME} ساخته شد", "ok")
        else:
            ib = INBOUNDS[default_iid]
            ib.setdefault("_managed_kind", "default_tls_ws")
            if not ib.get("advanced_customized"):
                ib["name"] = DEFAULT_TLS_WS_INBOUND_NAME
                ib["protocol"] = "vless"
                ib["inbound_type"] = "transport"
                ib["network"] = "ws"
                ib["security"] = "tls"
                ib["domain"] = _safe_host(ib.get("domain"), SETTINGS.get("domain"), get_host())
                ib["external_domain"] = ""
                ib["external_port"] = ""
                ib.setdefault("ws_settings", {"path": "/ws/{uuid}"})
        # Retire the old managed cleartext HTTP+WS default. Users that selected
        # it are moved to the managed TLS+WS inbound so their links keep working.
        retired_http_ids = {
            iid for iid, ib in INBOUNDS.items()
            if str(ib.get("_managed_kind") or "") == "default_http_ws"
            or str(ib.get("name") or "").strip() == LEGACY_HTTP_WS_INBOUND_NAME
        }
        if retired_http_ids:
            for user in USERS.values():
                selected = list(user.get("inbound_ids") or [])
                if not selected and user.get("inbound_id"):
                    selected = [user.get("inbound_id")]
                if not any(iid in retired_http_ids for iid in selected):
                    continue
                selected = [iid for iid in selected if iid not in retired_http_ids]
                if default_iid and default_iid not in selected:
                    selected.append(default_iid)
                user["inbound_ids"] = selected
                if user.get("inbound_id") in retired_http_ids or user.get("inbound_id") not in selected:
                    user["inbound_id"] = selected[0] if selected else None
                if str(user.get("path") or "").startswith("/http-ws/"):
                    user["path"] = f"/ws/{user.get('config_uuid') or ''}"
            for iid in retired_http_ids:
                INBOUNDS.pop(iid, None)
            retired_http_ws = True
            log_activity("inbound", "اینباند پیش‌فرض HTTP + WS حذف شد", "info")
        # Auto-create a default Reality+xhttp inbound (needs real Xray to serve)
        has_reality = any(
            ib.get("network") == "xhttp" and ib.get("protocol") == "reality"
            for ib in INBOUNDS.values()
        )
        if not has_reality:
            rs = _gen_reality_settings()
            # Reality inbound: domain + ports are LEFT EMPTY — the admin fills
            # them in (external domain + external port + listen port). The pbk
            # keypair is auto-generated here so it's always ready.
            INBOUNDS["default-reality"] = {
                "name": "Reality+XHTTP پیش‌فرض",
                "protocol": "reality",
                "port": 8443,
                "network": "xhttp",
                "security": "reality",
                "domain": "",
                "external_domain": "",
                "sni": "is1-ssl.mzstatic.com",
                "external_port": "",
                "fingerprint": "chrome",
                "reality_settings": rs,
                "xhttp_settings": {
                    "path": "/",
                    "xPaddingBytes": "100-1000",
                    "mode": "stream-up",
                    "scMaxEachPostBytes": "1000000",
                },
                "created_at": datetime.now().isoformat(),
            }
            asyncio.create_task(save_state())
            log_activity("inbound", "اینباند پیش‌فرض Reality+XHTTP ساخته شد", "ok")
        # Auto-create / migrate the system Node selector inbound. It is NOT an
        # Xray listener: it only stores the Node relationship. The migration
        # uses Node identity, never the generic `system=True` flag shared by
        # Web Proxy and other system-managed inbounds.
        _node_changed, _node_created = _ensure_node_selector_inbound(INBOUNDS)
        if _node_created:
            log_activity("inbound", "اینباند سیستمی Node ساخته شد", "ok")
        elif _node_changed:
            logger.info("System Node selector inbound migrated/normalized")
        if _node_changed:
            asyncio.create_task(save_state())
        # Any deployed Cloudflare Worker domain (address/host/sni auto-filled),
        # with BPB snispoofing. Only created once a worker is actually connected.
        has_worker = any((ib.get("protocol") or "").lower() == "worker" for ib in INBOUNDS.values())
        _wdom_now = _worker_safe_domain(WORKER.get("worker_domain"))
        if not has_worker and _wdom_now:
            INBOUNDS["default-worker"] = {
                "name": "Worker (Multi-Location)",
                "protocol": "worker",
                "port": 443,
                "network": "ws",
                "security": "tls",
                "domain": _wdom_now,
                "external_domain": _wdom_now,
                "sni": "www.hcaptcha.com",
                "spoof_ip": "8.6.112.4",
                "external_port": 443,
                "fingerprint": "chrome",
                "reality_settings": {},
                "xhttp_settings": {},
                "ws_settings": {"path": "/ws/{uuid}"},
                "grpc_settings": {},
                "created_at": datetime.now().isoformat(),
            }
            asyncio.create_task(save_state())
            log_activity("inbound", "اینباند پیش‌فرض Worker ساخته شد", "ok")

    relay_links_changed = normalize_relay_links()
    if retired_http_ws or relay_links_changed:
        await save_state()

    # External proxies (PROXY tab): each active proxy must own its TLS+WS path
    # namespace, and every saved user binding must still have its config link —
    # otherwise proxy configs silently vanish after a restore.
    for _pid, _p in list(PROXIES.items()):
        if _p.get("active"):
            await _ensure_proxy_inbound(_p)
    if any(not p.get("protocol_detected") for p in PROXIES.values()):
        asyncio.create_task(_migrate_proxy_protocols(), name="spider-proxy-protocol-migration")
    _px_repaired = 0
    async with LINKS_LOCK:
        for _uid, _u in USERS.items():
            for _pid, _cfg in list((_u.get("proxy_bindings") or {}).items()):
                _p = PROXIES.get(_pid)
                if not _p or not _p.get("active"):
                    continue
                if _cfg in LINKS:
                    continue
                LINKS[_cfg] = _proxy_config_link(_u, _uid, _p, _cfg, proxy_inbound_id(_pid))
                PATH_INDEX[f"px/{_pid}/{_cfg}"] = _cfg
                _px_repaired += 1
    if _px_repaired:
        logger.info("proxy bindings repaired: %d", _px_repaired)
        await save_state()

    _changed = False

    # Normalize existing Telegram inbounds: only internal/external Telegram fields
    # are meaningful. Remove legacy SNI/Destination/Server Name state.
    for _tg_ib in INBOUNDS.values():
        if (_tg_ib.get("protocol") or "").lower() == "telegram":
            _tg = _tg_ib.setdefault("telegram_settings", {})
            try:
                _tg["internal_port"] = int(_tg.get("internal_port") or _tg_ib.get("port") or 44344)
            except Exception:
                _tg["internal_port"] = 44344
            try:
                _tg["external_port"] = int(_tg.get("external_port") or _tg_ib.get("external_port") or 443)
            except Exception:
                _tg["external_port"] = 443
            _tg["external_domain"] = str(_tg.get("external_domain") or _tg_ib.get("external_domain") or "").strip()
            _tg_ib["port"] = _tg["internal_port"]
            _tg_ib["external_port"] = _tg["external_port"]
            _tg_ib["external_domain"] = _tg["external_domain"]
            _tg_ib.pop("sni", None)
            _tg_ib.pop("destination", None)
            _tg_ib.pop("server_name", None)

    # Persist a real per-user 16-byte/32-hex MTProxy secret. This repairs users
    # created by older builds where the secret was only derived at link time.
    for _uid, _u in USERS.items():
        if not str(_u.get("config_uuid") or "").strip():
            _u["config_uuid"] = str(uuid.uuid4())
            _changed = True
        _iids = _u.get("inbound_ids") or ([_u.get("inbound_id")] if _u.get("inbound_id") else [])
        _has_tg = any((INBOUNDS.get(iid, {}).get("protocol") or "").lower() == "telegram" for iid in _iids)
        if _has_tg:
            _tg_secret = str(_u.get("telegram_secret") or "").strip().lower()
            if not SECRET_RE.fullmatch(_tg_secret):
                _u["telegram_secret"] = derive_secret_from_uuid(_u.get("config_uuid"))
                _changed = True

    # Backfill placeholder domains on any pre-existing inbounds so configs never
    # carry localhost/SERVER_IP when a real domain is available.
    _real = _safe_host(SETTINGS.get("domain"), get_host())
    _real_is_rlwy = ".rlwy.net" in _real or ".up.railway.app" in _real
    for _ib in INBOUNDS.values():
        if _ib.get("advanced_customized"):
            continue
        _proto = (_ib.get("protocol") or "").lower()
        _sec = (_ib.get("security") or "").lower()
        _is_reality = _proto == "reality" or _sec == "reality"
        _cur = str(_ib.get("domain") or "")
        _cext = str(_ib.get("external_domain") or "")
        # Railway rotates its public domain (sakura... → production-221d...).
        # If an inbound points at an OLD rlwy/railway domain, refresh it to the
        # current reachable domain. This applies to EVERY inbound (reality too),
        # but only when the domain is already filled — an empty reality inbound
        # (waiting for the admin) stays empty.
        if _real_is_rlwy and _cext and (".rlwy.net" in _cext or ".up.railway.app" in _cext) and _cext != _real:
            _ib["external_domain"] = _real
            if _is_reality or _cur in ("", "0.0.0.0", "127.0.0.1", "localhost", "SERVER_IP"):
                _ib["domain"] = _real
            _changed = True
            logger.info("Inbound «%s» external domain refreshed %s → %s", _ib.get("name"), _cext, _real)
        # Fill placeholder/empty domains (non-reality only; reality stays empty
        # until the admin configures it).
        elif not _is_reality:
            if _cur in ("", "0.0.0.0", "127.0.0.1", "localhost", "SERVER_IP"):
                _ib["domain"] = _real
                _changed = True
            # For TLS WS/XHTTP inbounds: external_domain should be empty (panel domain used via SETTINGS["domain"])
            # For Worker inbounds: external_domain should be the worker domain (set by _ensure_worker_inbound)
            if _proto != "worker" and _cext in ("", "0.0.0.0", "127.0.0.1", "localhost", "SERVER_IP"):
                _ib["external_domain"] = ""
                _changed = True
    if _changed:
        asyncio.create_task(save_state())
        logger.info("Backfilled placeholder inbound domains with %s", _real)

    # Deduplicate only real OS listeners. The FastAPI panel itself owns its
    # configured port, while the system Node selector is not a listener.
    _seen_ports: dict[int, str] = {}
    _panel_port = int(CONFIG.get("port") or 8080)
    _seen_ports[_panel_port] = "panel"
    for _iid, _ib in INBOUNDS.items():
        _proto = (_ib.get("protocol") or "").lower()
        if _ib.get("advanced_customized") or _proto == "node" or _ib.get("system") is True or _proto == "worker":
            continue
        if _proto not in {"reality", "telegram"} and (_ib.get("security") or "").lower() != "reality":
            continue
        try:
            _p = int(_ib.get("port") or 0)
        except Exception:
            _p = 0
        if not 1 <= _p <= 65535 or _p in _seen_ports:
            _np = max(10000, _p + 1 if _p else 10000)
            while _np in _seen_ports or _np == _panel_port:
                _np += 1
                if _np > 65535:
                    raise RuntimeError("No free internal listener port remains for inbound %s" % _iid)
            old_port = _p
            _ib["port"] = _np
            if _proto == "telegram":
                _ib.setdefault("telegram_settings", {})["internal_port"] = _np
            if not _ib.get("external_port"):
                _ib["external_port"] = _np
            _changed = True
            logger.info("Inbound «%s» moved to free internal port %s (was %s)", _ib.get("name"), _np, old_port or "unset")
            _p = _np
        _seen_ports[_p] = _iid

    # Reality migration: every reality inbound must carry a WORKING pbk/sid —
    # a pbk that is actually the public half of the private key Xray will use.
    # Old inbounds created before the key-gen fix have empty or mismatched keys;
    # backfill by deriving pbk from the private key, or generate a fresh pair.
    _gs_rs = SETTINGS.get("reality", {}) or {}
    if _sanitize_mldsa65_settings(_gs_rs):
        SETTINGS["reality"] = _gs_rs
        _changed = True
    # Normalize the global Reality keys too (they backfill into inbounds).
    for _fld in ("private_key", "public_key"):
        if _fld == "private_key":
            _nv = _xray_x25519_privkey_norm(str(_gs_rs.get("private_key") or ""))
            if _nv and _nv != _gs_rs.get("private_key"):
                _gs_rs["private_key"] = _nv
                _changed = True
    if _gs_rs.get("private_key"):
        _gp = _xray_x25519_public_key(str(_gs_rs.get("private_key")))
        if _gp and _gp != _gs_rs.get("public_key"):
            _gs_rs["public_key"] = _gp
            _changed = True
    for _ib in INBOUNDS.values():
        if (_ib.get("protocol") or "").lower() != "reality" and (_ib.get("security") or "").lower() != "reality":
            continue
        if _ib.get("advanced_customized"):
            continue
        _rs = _ib.setdefault("reality_settings", {})
        if _sanitize_mldsa65_settings(_rs):
            _changed = True
        _priv = str(_rs.get("private_key") or "")
        _pub = str(_rs.get("public_key") or "")
        # Keys must be urlsafe base64 without padding (what Xray emits and accepts).
        # Standard padded base64 makes Xray fail with 'invalid "privateKey"' — re-encode
        # the same raw bytes so existing clients keep working.
        _norm = _xray_x25519_privkey_norm(_priv) if _priv else ""
        if _norm and _norm != _priv:
            _rs["private_key"] = _norm
            _changed = True
            logger.info("Reality inbound «%s» private key re-encoded to urlsafe base64", _ib.get("name"))
            _priv = _norm
        # If we have a private key, derive its public key — that is the ONLY
        # pbk that works with Xray (which uses the same private key).
        _derived = _xray_x25519_public_key(_priv) if _priv else ""
        if _derived and _derived != _pub:
            _rs["public_key"] = _derived
            _changed = True
            logger.info("Reality inbound «%s» pbk re-derived from private key", _ib.get("name"))
        if not _rs.get("public_key") or not _rs.get("private_key"):
            if _gs_rs.get("public_key") and _gs_rs.get("private_key"):
                _rs.setdefault("public_key", _gs_rs.get("public_key"))
                _rs.setdefault("private_key", _gs_rs.get("private_key"))
            else:
                _fresh = _gen_reality_settings()
                _rs.setdefault("private_key", _fresh.get("private_key", ""))
                _rs.setdefault("public_key", _fresh.get("public_key", ""))
            _changed = True
            logger.info("Reality inbound «%s» backfilled with pbk", _ib.get("name"))
        _rs.setdefault("short_id", _gs_rs.get("short_id") or secrets.token_hex(5)[:10])
        _sid = str(_rs.get("short_id") or "").strip().lower()
        if not re.fullmatch(r"[0-9a-f]{2,16}", _sid or "") or len(_sid) % 2:
            _rs["short_id"] = secrets.token_hex(5)
            _changed = True
        else:
            _rs["short_id"] = _sid
        _rs.setdefault("spiderx", "/")
        _rs.setdefault("dest", "is1-ssl.mzstatic.com:443")
        _rs.setdefault("sni", "is1-ssl.mzstatic.com")
        # Internal and external ports are intentionally separate.
        # Xray MUST listen on internal `port`; the client connects to
        # external_domain:external_port (for example a Railway TCP proxy).
        # Never overwrite one with the other.

    # WS/XHTTP-TLS inbounds are served by the FastAPI relay on the panel's own
    # port (CONFIG["port"]); the client-facing port stays 443 (Railway TLS).
    # Syncing port→CONFIG["port"] ensures the relay and config agree.
    _relay_port = int(CONFIG.get("port") or 8080)
    for _ib in INBOUNDS.values():
        _proto = (_ib.get("protocol") or "").lower()
        _sec = (_ib.get("security") or "").lower()
        if _proto == "worker" or _proto == "reality" or _sec == "reality" or _sec != "tls":
            continue
        if _ib.get("advanced_customized") or _relays.is_relay_inbound(_ib):
            continue  # relay inbounds keep their fixed public port 443
        if int(_ib.get("port") or 0) != _relay_port:
            _ib["port"] = _relay_port
            _changed = True
            logger.info("TLS inbound «%s» relay port synced to %s", _ib.get("name"), _relay_port)
    if _changed:
        asyncio.create_task(save_state())

    # If a worker is connected, make sure the default Worker inbound exists and
    # points at the worker domain (address/host/sni auto-filled at boot too).
    # User path migration: each user's path must match their WS inbound. A user
    # who has a WS (or worker) inbound must have path /ws/{config_uuid} so the
    # FastAPI relay (/ws/{uuid}) can tunnel it. Old users created when reality
    # was the primary inbound may carry /xhttp-siz10/... paths that break WS.
    _up_changed = False
    for _uid, _u in USERS.items():
        _cuuid = _u.get("config_uuid") or _uid
        _iids = _u.get("inbound_ids") or ([_u.get("inbound_id")] if _u.get("inbound_id") else [])
        # A user path is /ws/{uuid} if any EXISTING inbound is a WS/TLS inbound.
        # Missing inbounds (deleted) don't force WS.
        _has_ws = any(
            (lambda _ib: bool(_ib) and _ib.get("protocol") == "vless" and _ib.get("network") == "ws")(INBOUNDS.get(i))
            for i in _iids
        )
        _cur = str(_u.get("path") or "").strip()
        if _has_ws and "/ws/" not in _cur:
            _u["path"] = f"/ws/{_cuuid}"
            _up_changed = True
            logger.info("User «%s» path fixed to /ws/%s", _u.get("username", _uid), _cuuid)

        # Native Reality+XHTTP uses the inbound's shared XHTTP base path.
        # Do not retain the old relay-style /xhttp-siz10/.../{uuid} path.
        for _iid in _iids:
            _rib = INBOUNDS.get(_iid)
            if not _rib:
                continue
            if str(_rib.get("protocol") or "").lower() == "reality" and str(_rib.get("network") or "").lower() == "xhttp":
                _wanted = str((_rib.get("xhttp_settings") or {}).get("path") or "/").strip()
                if not _wanted.startswith("/") or "?" in _wanted or "#" in _wanted:
                    _wanted = "/"
                if _u.get("path") != _wanted:
                    _u["path"] = _wanted
                    _up_changed = True
                    logger.info("User «%s» Reality+XHTTP path fixed to %s", _u.get("username", _uid), _wanted)
                break
    if _up_changed:
        asyncio.create_task(save_state())

    log_activity("system", "سرور راه‌اندازی شد", "ok")
    logger.info(f"Scorpion started on port {CONFIG['port']}")
    global PUBLIC_ENDPOINT_TASK
    if PUBLIC_ENDPOINT_TASK is None or PUBLIC_ENDPOINT_TASK.done():
        PUBLIC_ENDPOINT_TASK = asyncio.create_task(_public_endpoint_resolver_loop())


# ── Telegram Proxy Lifecycle ────────────────────────────────────────────────


async def _start_telegram_proxy(inbound_id: str, inbound: dict):
    """Start one MTProto listener on the inbound internal port.

    The built-in implementation is used because a single listener must accept
    all user secrets assigned to this inbound; spawning one Docker process per
    user would require different host ports. The listener therefore belongs to
    the Telegram inbound itself, while credentials remain per-user.
    """
    # telegram_proxy merged into main.py

    await _stop_telegram_proxy(inbound_id)
    tg = inbound.get("telegram_settings") or {}
    # The inbound values are the single source of truth. Railway environment
    # variables are informational only and must never silently rewrite them.
    try:
        int_port = int(tg.get("internal_port") or inbound.get("port") or 44344)
    except Exception:
        int_port = 44344
    try:
        ext_port = int(tg.get("external_port") or inbound.get("external_port") or 0)
    except Exception:
        ext_port = 0
    ext_domain = str(tg.get("external_domain") or inbound.get("external_domain") or "").strip()
    inbound["telegram_settings"] = {
        "internal_port": int_port,
        "external_port": ext_port,
        "external_domain": ext_domain,
    }
    inbound["port"] = int_port
    inbound["external_port"] = ext_port
    inbound["external_domain"] = ext_domain

    secrets_map = {}
    async with USERS_LOCK:
        for uid, u in USERS.items():
            iids = u.get("inbound_ids") or []
            if inbound_id in iids:
                config_uuid = u.get("config_uuid", uid)
                secret = str(u.get("telegram_secret") or "").strip().lower()
                if not SECRET_RE.fullmatch(secret):
                    secret = derive_secret_from_uuid(config_uuid)
                    u["telegram_secret"] = secret
                secrets_map[secret] = {"user_id": uid, "config_uuid": config_uuid, "label": u.get("username", uid)}

    await save_state()
    server = MTProtoProxyServer(inbound_id=inbound_id, port=int_port)
    server.update_secrets(secrets_map)
    if not secrets_map:
        logger.info(f"[TG Proxy {inbound_id}] no users yet; listener will start after a Telegram user is assigned")
        return

    def on_traffic(user_id: str, nbytes: int):
        asyncio.create_task(_sync_tg_traffic(user_id, nbytes))
    server.on_traffic = on_traffic

    try:
        await server.start()
        TG_PROXY_INSTANCES[inbound_id] = server
        log_activity("telegram-proxy", f"Telegram MTProto listening on internal port {int_port}", "ok")
    except Exception as e:
        logger.error(f"Failed to start Telegram MTProto for {inbound_id}: {e}")


async def _stop_telegram_proxy(inbound_id: str):
    """Stop the Telegram proxy server for a Telegram inbound (both Python and Docker)."""
    # Stop Python proxy if running
    server = TG_PROXY_INSTANCES.pop(inbound_id, None)
    if server:
        await server.stop()

    # Stop Docker containers if any
    # telegram_proxy merged into main.py
    if is_docker_available():
        # Stop all containers for this inbound_id
        for i in range(10):  # Try up to 10 possible container names (for different secrets)
            container_name = f"spider-tg-proxy-{inbound_id}-"
            # We can't know the exact secret suffix, so we'll stop any matching
            import subprocess
            try:
                result = subprocess.run(
                    ["docker", "ps", "-a", "--filter", f"name=spider-tg-proxy-{inbound_id}-", "--format", "{{.Names}}"],
                    capture_output=True, text=True, timeout=10
                )
                for name in result.stdout.strip().split('\n'):
                    if name:
                        subprocess.run(["docker", "stop", name], capture_output=True, timeout=10)
                        subprocess.run(["docker", "rm", name], capture_output=True, timeout=10)
                        logger.info(f"Stopped Docker Telegram proxy: {name}")
            except Exception as e:
                logger.error(f"Failed to stop Docker Telegram proxy: {e}")


async def _restart_telegram_proxy(inbound_id: str):
    """Restart the MTProto proxy for an inbound (e.g. after settings change)."""
    async with INBOUNDS_LOCK:
        ib = INBOUNDS.get(inbound_id)
    if ib and (ib.get("protocol") or "").lower() == "telegram":
        await _start_telegram_proxy(inbound_id, ib)


async def _sync_tg_traffic(user_id: str, nbytes: int):
    """Sync Telegram proxy traffic back to the user record."""
    try:
        async with USERS_LOCK:
            u = USERS.get(user_id)
            if u:
                u["traffic_used_bytes"] = u.get("traffic_used_bytes", 0) + nbytes
        asyncio.create_task(save_state())
    except Exception:
        pass


# Worker proxy source sync — hourly pull from the daily GitHub list and push to
# the deployed Cloudflare Worker (Railway is the control plane; the Worker gets
# a fresh country → proxy map without the user doing anything).
WORKER_SYNC_INTERVAL = int(os.environ.get("WORKER_SYNC_INTERVAL", 3600))  # seconds


WORKER_AUTO_SYNC_INTERVAL = int(os.environ.get("WORKER_AUTO_SYNC_INTERVAL", 300))  # seconds


@app.on_event("shutdown")
async def shutdown():
    global BOT_SCHEDULER_TASK, BOT_POLL_TASK
    for _task_name in ("BOT_SCHEDULER_TASK", "BOT_POLL_TASK"):
        _task = globals().get(_task_name)
        if _task and not _task.done():
            _task.cancel()
    for _task_name in ("BOT_SCHEDULER_TASK", "BOT_POLL_TASK"):
        _task = globals().get(_task_name)
        if _task:
            try:
                await _task
            except asyncio.CancelledError:
                pass
    global NODE_HEARTBEAT_TASK, PUBLIC_ENDPOINT_TASK, PUBLIC_ENDPOINT_WORKER_SYNC_TASK
    if PUBLIC_ENDPOINT_WORKER_SYNC_TASK is not None and not PUBLIC_ENDPOINT_WORKER_SYNC_TASK.done():
        PUBLIC_ENDPOINT_WORKER_SYNC_TASK.cancel()
        try:
            await PUBLIC_ENDPOINT_WORKER_SYNC_TASK
        except asyncio.CancelledError:
            pass
        PUBLIC_ENDPOINT_WORKER_SYNC_TASK = None
    if PUBLIC_ENDPOINT_TASK is not None and not PUBLIC_ENDPOINT_TASK.done():
        PUBLIC_ENDPOINT_TASK.cancel()
        try:
            await PUBLIC_ENDPOINT_TASK
        except asyncio.CancelledError:
            pass
        PUBLIC_ENDPOINT_TASK = None
    if NODE_HEARTBEAT_TASK is not None and not NODE_HEARTBEAT_TASK.done():
        NODE_HEARTBEAT_TASK.cancel()
        try:
            await NODE_HEARTBEAT_TASK
        except asyncio.CancelledError:
            pass
        NODE_HEARTBEAT_TASK = None
    # Stop all Telegram Proxy instances
    for iid in list(TG_PROXY_INSTANCES.keys()):
        await _stop_telegram_proxy(iid)
    await save_state()
    if http_client:
        await http_client.aclose()

# ── Helpers ───────────────────────────────────────────────────────────────────
# ── Public endpoint discovery ────────────────────────────────────────────────
# A container cannot query "the internet" to magically learn a hostname that a
# deployer has not assigned. The portable strategy is:
#   1) explicit SpiderPanel public URL/domain env vars,
#   2) deployer-provided public URL/domain env vars,
#   3) the real external Host/X-Forwarded-Host seen on an incoming request,
#   4) a persisted value from a previous successful discovery.
#
# The resolver keeps running until a valid public endpoint is available and then
# refreshes it periodically so provider-generated domains can rotate safely.
PUBLIC_ENDPOINT_LOCK = asyncio.Lock()
PUBLIC_ENDPOINT_TASK = None
PUBLIC_ENDPOINT_WORKER_SYNC_TASK = None
PUBLIC_ENDPOINT = {
    "host": "",
    "scheme": "https",
    "port": 443,
    "url": "",
    "source": "",
    "ready": False,
    "attempts": 0,
    "last_checked_at": "",
    "last_error": "",
}
try:
    PUBLIC_ENDPOINT_RETRY_SECONDS = max(
        3.0, float(os.environ.get("PUBLIC_ENDPOINT_RETRY_SECONDS", "5") or "5")
    )
except ValueError:
    PUBLIC_ENDPOINT_RETRY_SECONDS = 5.0
try:
    PUBLIC_ENDPOINT_REFRESH_SECONDS = max(
        15.0, float(os.environ.get("PUBLIC_ENDPOINT_REFRESH_SECONDS", "60") or "60")
    )
except ValueError:
    PUBLIC_ENDPOINT_REFRESH_SECONDS = 60.0

PUBLIC_ENDPOINT_ENV_VARS = (
    "SPIDER_PANEL_PUBLIC_URL",
    "SPIDER_PANEL_PUBLIC_DOMAIN",
    "PUBLIC_URL",
    "PUBLIC_DOMAIN",
    "PUBLIC_HOST",
    "APP_URL",
    "APP_DOMAIN",
    "EXTERNAL_URL",
    "EXTERNAL_DOMAIN",
    "SERVICE_URL",
    "SERVICE_DOMAIN",
    "RENDER_EXTERNAL_URL",
    "RENDER_EXTERNAL_HOSTNAME",
    "KOYEB_PUBLIC_DOMAIN",
    "RAILWAY_PUBLIC_DOMAIN",
    "RAILWAY_STATIC_URL",
    "VERCEL_URL",
    "VERCEL_BRANCH_URL",
    "NETLIFY_URL",
    "DEPLOY_PRIME_URL",
    "URL",
    "REPLIT_DEV_DOMAIN",
    "REPLIT_DOMAINS",
    "HEROKU_APP_NAME",
)


def _is_placeholder_host(host: str) -> bool:
    h = str(host or "").strip().lower().strip("[]").rstrip(".")
    return h in {
        "",
        "localhost",
        "localhost.localdomain",
        "0.0.0.0",
        "127.0.0.1",
        "::1",
        "server_ip",
        "server-ip",
    } or h.endswith((".localhost", ".local", ".internal", ".svc", ".cluster.local"))


def _is_public_host(host: str) -> bool:
    """Return True for a plausible public DNS name or globally routable IP."""
    import ipaddress

    h = str(host or "").strip().strip("[]").rstrip(".")
    if not h or _is_placeholder_host(h):
        return False

    try:
        ip = ipaddress.ip_address(h)
    except ValueError:
        return "." in h and " " not in h
    return not (
        ip.is_private
        or ip.is_loopback
        or ip.is_link_local
        or ip.is_reserved
        or ip.is_multicast
        or ip.is_unspecified
    )


def _normalize_public_endpoint(raw: str, default_scheme: str = "https") -> dict | None:
    """Normalize a URL/host[:port] into a safe public endpoint record."""
    from urllib.parse import urlsplit

    value = str(raw or "").strip().strip("`'\"")
    if not value:
        return None

    if "," in value and "://" not in value:
        value = next((x.strip() for x in value.split(",") if x.strip()), "")
    if not value:
        return None

    if "://" not in value:
        value = f"{default_scheme}://{value}"

    try:
        parsed = urlsplit(value)
        host = (parsed.hostname or "").strip().rstrip(".")
        scheme = (parsed.scheme or default_scheme).lower()
        port = parsed.port
    except (TypeError, ValueError):
        return None

    if not _is_public_host(host):
        return None
    if scheme not in ("http", "https"):
        scheme = default_scheme if default_scheme in ("http", "https") else "https"
    if port is None:
        port = 443 if scheme == "https" else 80

    default_port = 443 if scheme == "https" else 80
    url = f"{scheme}://{host}" + (f":{port}" if port != default_port else "")
    return {"host": host, "scheme": scheme, "port": int(port), "url": url}


def _deployer_env_candidates() -> list[tuple[str, str, str]]:
    """Return (raw_value, source, variable_name) candidates."""
    out = []

    # Explicit SpiderPanel configuration wins over provider defaults.
    for var in ("SPIDER_PANEL_PUBLIC_URL", "SPIDER_PANEL_PUBLIC_DOMAIN"):
        val = str(os.environ.get(var) or "").strip()
        if val:
            out.append((val, "spider-env", var))

    # Provider-native values. These are intentionally independent of Railway.
    provider_vars = (
        "RENDER_EXTERNAL_URL",
        "RENDER_EXTERNAL_HOSTNAME",
        "KOYEB_PUBLIC_DOMAIN",
        "RAILWAY_PUBLIC_DOMAIN",
        "RAILWAY_STATIC_URL",
        "VERCEL_URL",
        "VERCEL_BRANCH_URL",
        "NETLIFY_URL",
        "DEPLOY_PRIME_URL",
        "URL",
        "REPLIT_DEV_DOMAIN",
        "REPLIT_DOMAINS",
        "HEROKU_APP_NAME",
    )
    for var in provider_vars:
        val = str(os.environ.get(var) or "").strip()
        if val:
            if var == "HEROKU_APP_NAME":
                val = f"https://{val}.herokuapp.com"
            out.append((val, "platform-env", var))

    # Generic names cover platforms that do not expose a canonical variable.
    for var in (
        "PUBLIC_URL",
        "PUBLIC_DOMAIN",
        "PUBLIC_HOST",
        "APP_URL",
        "APP_DOMAIN",
        "EXTERNAL_URL",
        "EXTERNAL_DOMAIN",
        "SERVICE_URL",
        "SERVICE_DOMAIN",
    ):
        val = str(os.environ.get(var) or "").strip()
        if val:
            out.append((val, "platform-env", var))

    # Fly.io: the default public hostname is deterministic from FLY_APP_NAME.
    fly_name = str(os.environ.get("FLY_APP_NAME") or "").strip()
    if fly_name:
        out.append((f"https://{fly_name}.fly.dev", "platform-env", "FLY_APP_NAME"))

    # GitHub Codespaces: public forwarded-port hostname.
    cs_name = str(os.environ.get("CODESPACE_NAME") or "").strip()
    cs_suffix = str(os.environ.get("GITHUB_CODESPACES_PORT_FORWARDING_DOMAIN") or "").strip()
    if cs_name and cs_suffix:
        out.append((
            f"https://{cs_name}-{_env_port()}.{cs_suffix}",
            "platform-env",
            "GITHUB_CODESPACES_PORT_FORWARDING_DOMAIN",
        ))

    return out


def _request_endpoint_candidates(request: Request) -> list[tuple[str, str, str]]:
    """Read the external endpoint reflected by a reverse proxy/request."""
    candidates = []

    forwarded = str(request.headers.get("forwarded") or "").strip()
    if forwarded:
        first = forwarded.split(",", 1)[0]
        host_match = re.search(r"(?:^|;)\s*host=([^;]+)", first, re.I)
        proto_match = re.search(r"(?:^|;)\s*proto=([^;]+)", first, re.I)
        if host_match:
            raw_host = host_match.group(1).strip().strip("\"")
            proto = proto_match.group(1).strip().strip("\"") if proto_match else "https"
            candidates.append((f"{proto}://{raw_host}", "request", "Forwarded"))

    forwarded_proto = str(request.headers.get("x-forwarded-proto") or "").split(",", 1)[0].strip().lower()
    if forwarded_proto not in ("http", "https"):
        forwarded_proto = "https" if request.url.scheme == "https" else "http"

    for header in ("x-forwarded-host", "host"):
        raw = str(request.headers.get(header) or "").strip()
        if raw:
            candidates.append((f"{forwarded_proto}://{raw}", "request", header))

    try:
        if request.base_url:
            candidates.append((str(request.base_url), "request", "base_url"))
    except Exception:
        pass

    return candidates


def _saved_public_endpoint() -> dict | None:
    raw = str(SETTINGS.get("domain") or CONFIG.get("host") or "").strip()
    endpoint = _normalize_public_endpoint(raw)
    if endpoint:
        endpoint["source"] = "saved"
        return endpoint
    return None


def _apply_public_endpoint(endpoint: dict, source: str) -> bool:
    """Publish a newly discovered endpoint into runtime state."""
    global PUBLIC_ENDPOINT

    host = endpoint["host"]
    old_host = str(PUBLIC_ENDPOINT.get("host") or "")
    old_source = str(PUBLIC_ENDPOINT.get("source") or "")

    # A manually configured domain is authoritative.
    if str(SETTINGS.get("domain_source") or "") == "manual" and old_host and old_host != host:
        return False

    PUBLIC_ENDPOINT.update({
        **endpoint,
        "source": source,
        "ready": True,
        "last_error": "",
    })
    changed = old_host != host or old_source != source

    if str(SETTINGS.get("domain") or "") != host:
        SETTINGS["domain"] = host
        changed = True
    CONFIG["host"] = host
    SETTINGS["domain_source"] = source.split(":", 1)[0]

    # Keep derived panel-transport inbounds synchronized. Reality and Worker
    # have independent external endpoints and must never be overwritten here.
    for ib in INBOUNDS.values():
        proto = str(ib.get("protocol") or "").lower()
        sec = str(ib.get("security") or "").lower()
        if ib.get("advanced_customized") or proto == "worker" or proto == "reality" or sec == "reality":
            continue
        cur = str(ib.get("domain") or "").strip()
        if not cur or _is_placeholder_host(cur) or cur == old_host:
            if cur != host:
                ib["domain"] = host
                changed = True

    worker_domain_changed = False
    if WORKER.get("connected"):
        panel_domain = str(WORKER.get("panel_domain") or "").strip()
        if not panel_domain or _is_placeholder_host(panel_domain) or panel_domain == old_host:
            if panel_domain != host:
                WORKER["panel_domain"] = host
                worker_domain_changed = True
                changed = True

    # The Worker source contains PANEL_DOMAIN as an injected constant. If the
    # panel domain becomes known/changes after the Worker was already deployed,
    # schedule exactly one redeploy so the Worker stays in sync.
    if worker_domain_changed:
        try:
            global PUBLIC_ENDPOINT_WORKER_SYNC_TASK
            if PUBLIC_ENDPOINT_WORKER_SYNC_TASK is None or PUBLIC_ENDPOINT_WORKER_SYNC_TASK.done():
                PUBLIC_ENDPOINT_WORKER_SYNC_TASK = asyncio.create_task(_worker_deploy())
        except (NameError, RuntimeError):
            pass

    return changed


async def _discover_public_endpoint(request: Request | None = None) -> bool:
    """Try portable sources once; never fall back to localhost."""
    try:
        candidates = _deployer_env_candidates()
        if request is not None:
            # A real external request is the strongest portable signal for
            # custom domains, so put it ahead of generic provider fallbacks.
            candidates = _request_endpoint_candidates(request) + candidates

        saved = _saved_public_endpoint()
        if saved:
            candidates.append((saved["url"], "saved", "state"))

        endpoint = None
        source = ""
        current_host = str(PUBLIC_ENDPOINT.get("host") or "")
        current_source = str(PUBLIC_ENDPOINT.get("source") or "")

        for raw, src, label in candidates:
            ep = _normalize_public_endpoint(raw)
            if not ep:
                continue

            # Once a custom/request domain is known, do not flap back to a
            # provider hostname on every resolver tick.
            if current_host and current_source.startswith("request:") and src == "platform-env":
                if ep["host"] != current_host:
                    continue

            ep["source"] = f"{src}:{label}"
            endpoint, source = ep, ep["source"]
            break

        async with PUBLIC_ENDPOINT_LOCK:
            PUBLIC_ENDPOINT["attempts"] = int(PUBLIC_ENDPOINT.get("attempts") or 0) + 1
            PUBLIC_ENDPOINT["last_checked_at"] = datetime.now().isoformat(timespec="seconds")

        if endpoint:
            changed = _apply_public_endpoint(endpoint, source)
            if changed:
                logger.info("Public endpoint discovered: %s (source=%s)", endpoint["url"], source)
                try:
                    asyncio.create_task(save_state())
                except RuntimeError:
                    pass
            return True

        async with PUBLIC_ENDPOINT_LOCK:
            PUBLIC_ENDPOINT["ready"] = False
            PUBLIC_ENDPOINT["last_error"] = "No public domain has been exposed yet"
        return False
    except Exception as exc:
        async with PUBLIC_ENDPOINT_LOCK:
            PUBLIC_ENDPOINT["last_error"] = str(exc)
        logger.debug("Public endpoint discovery failed: %s", exc)
        return False


async def _public_endpoint_resolver_loop():
    """Keep checking until a public endpoint exists and refresh periodically."""
    while True:
        try:
            ready = await _discover_public_endpoint()
            await asyncio.sleep(
                PUBLIC_ENDPOINT_REFRESH_SECONDS if ready else PUBLIC_ENDPOINT_RETRY_SECONDS
            )
        except asyncio.CancelledError:
            raise
        except Exception as exc:
            logger.debug("Public endpoint resolver loop error: %s", exc)
            await asyncio.sleep(PUBLIC_ENDPOINT_RETRY_SECONDS)


def get_host() -> str:
    # Environment-based refresh is synchronous and cheap; request-based
    # discovery is performed by middleware below.
    endpoint, source = _choose_public_endpoint()
    if endpoint:
        current_source = str(PUBLIC_ENDPOINT.get("source") or "")
        current_host = str(PUBLIC_ENDPOINT.get("host") or "")
        if not (
            current_host
            and current_source.startswith("request:")
            and source.startswith("platform-env:")
            and endpoint["host"] != current_host
        ):
            _apply_public_endpoint(endpoint, source)
    return str(PUBLIC_ENDPOINT.get("host") or SETTINGS.get("domain") or CONFIG.get("host") or "").strip()


def _choose_public_endpoint(request: Request | None = None) -> tuple[dict | None, str]:
    # A domain explicitly entered by the operator must stay authoritative and
    # must not be replaced by a provider hostname discovered later.
    if str(SETTINGS.get("domain_source") or "") == "manual":
        manual = _saved_public_endpoint()
        if manual:
            manual["source"] = "manual:settings"
            return manual, "manual:settings"

    candidates = _deployer_env_candidates()
    if request is not None:
        candidates = _request_endpoint_candidates(request) + candidates

    saved = _saved_public_endpoint()
    if saved:
        candidates.append((saved["url"], "saved", "state"))

    for raw, src, label in candidates:
        endpoint = _normalize_public_endpoint(raw)
        if endpoint:
            return endpoint, f"{src}:{label}"
    return None, ""


def get_public_endpoint() -> dict:
    """Return the known public endpoint without inventing localhost."""
    endpoint = dict(PUBLIC_ENDPOINT)
    host = str(endpoint.get("host") or get_host() or "").strip()
    if host:
        endpoint["host"] = host
        if not endpoint.get("url"):
            endpoint["url"] = f"https://{host}"
        endpoint["ready"] = True
    return endpoint


def _safe_host(*candidates: str) -> str:
    """Return a normalized real public hostname; never return localhost."""
    for c in candidates:
        if c is None:
            continue
        endpoint = _normalize_public_endpoint(str(c))
        if endpoint:
            return endpoint["host"]
    return get_host()


DEFAULT_TLS_WS_INBOUND_NAME = "پیش‌فرض TLS + WS"
LEGACY_HTTP_WS_INBOUND_NAME = "پیش‌فرض HTTP + WS"
LEGACY_TLS_WS_NAMES = {"VLESS+WS پیش‌فرض", "VLESS + WS پیش‌فرض", "پیش‌فرض VLESS+WS", "پیش‌فرض VLESS + WS"}


def is_default_tls_ws_inbound(inbound: dict | None) -> bool:
    if not inbound:
        return False
    return (str(inbound.get("protocol") or "").lower() == "vless"
            and str(inbound.get("network") or "").lower() == "ws"
            and str(inbound.get("security") or "").lower() == "tls"
            and (str(inbound.get("_managed_kind") or "") == "default_tls_ws"
                 or str(inbound.get("name") or "").strip() == DEFAULT_TLS_WS_INBOUND_NAME))


def _is_panel_relay_inbound(iid: str, ib: dict | None) -> bool:
    """True when the FastAPI relay itself accepts traffic for this inbound.

    Covers the managed TLS/WS inbound, the Worker-tab Tunnel and Reverse
    inbounds and the TM inbound. Proxy-managed inbounds have their own
    per-proxy links. Reality/Xray and Telegram inbounds are NOT served by the
    relay.
    """
    if not ib:
        return False
    if is_default_tls_ws_inbound(ib):
        return True
    if _tm.is_tm_inbound(ib):
        return True
    if _relays.is_relay_inbound(ib):
        return True
    return str(ib.get("protocol") or "").lower() in ("tunnel", "reverse")

def find_default_tls_ws_inbound_id() -> str | None:
    for iid, ib in INBOUNDS.items():
        if str(ib.get("_managed_kind") or "") == "default_tls_ws":
            return iid
    for iid, ib in INBOUNDS.items():
        if is_default_tls_ws_inbound(ib):
            ib.setdefault("_managed_kind", "default_tls_ws")
            return iid
    for iid, ib in INBOUNDS.items():
        name = str(ib.get("name") or "").strip()
        if (name in LEGACY_TLS_WS_NAMES
                and str(ib.get("protocol") or "").lower() == "vless"
                and str(ib.get("network") or "").lower() == "ws"
                and str(ib.get("security") or "").lower() == "tls"):
            ib["name"] = DEFAULT_TLS_WS_INBOUND_NAME
            ib.setdefault("_managed_kind", "default_tls_ws")
            return iid
    return None


def _url_authority_host(host: str) -> str:
    """Wrap IPv6 addresses in brackets when building URI authorities."""
    value = str(host or "").strip()
    if value.startswith("[") and value.endswith("]"):
        value = value[1:-1]
    try:
        if ipaddress.ip_address(value).version == 6:
            return f"[{value}]"
    except ValueError:
        pass
    return value


def normalize_relay_links() -> int:
    default_iid = find_default_tls_ws_inbound_id()
    changed = 0
    for uid, user in USERS.items():
        cuuid = user.get("config_uuid") or uid
        inbound_ids = list(user.get("inbound_ids") or [])
        if not inbound_ids and user.get("inbound_id"):
            inbound_ids = [user.get("inbound_id")]
        primary = user.get("inbound_id") or (inbound_ids[0] if inbound_ids else None)
        # Relay is enabled for any selected inbound the FastAPI relay serves:
        # the managed TLS+WS inbound and the Worker tab's Tunnel and Reverse
        # inbounds (each with its own path namespace).
        relay_ids = [iid for iid in inbound_ids if _is_panel_relay_inbound(iid, INBOUNDS.get(iid))]
        relay_ids.sort(key=lambda i: 0 if i == default_iid else 1)
        relay = bool(relay_ids)
        link = LINKS.get(cuuid)
        if link is None:
            continue
        desired = {
            "user_id": uid,
            "inbound_id": primary,
            "relay_enabled": relay,
            "relay_inbound_id": (default_iid if default_iid in relay_ids else (relay_ids[0] if relay_ids else None)),
            "relay_inbound_ids": relay_ids,
        }
        if relay:
            desired["protocol"] = "vless-ws"
        for key, value in desired.items():
            if link.get(key) != value:
                link[key] = value
                changed += 1
        if relay and link.get("path") != f"/ws/{cuuid}":
            if default_iid and default_iid in relay_ids:
                link["path"] = f"/ws/{cuuid}"
                changed += 1
    return changed


def remote_node_config(node: dict, user: dict, remark_tag: str | None = None) -> str:
    """Build the client config from the remote panel's actual managed TLS+WS data."""
    from urllib.parse import urlsplit
    config_uuid = str(user.get("config_uuid") or "").strip()
    if not config_uuid:
        return ""
    raw = str(node.get("domain") or "").strip().rstrip("/")
    if not raw:
        return ""
    if not raw.startswith(("http://", "https://")):
        raw = "https://" + raw
    parsed = urlsplit(raw)
    remote_ib = dict(node.get("remote_tls_ws") or {})
    host = str(remote_ib.get("domain") or node.get("remote_host") or parsed.hostname or "").strip()
    if not host:
        return ""
    try:
        port = int(remote_ib.get("external_port") or remote_ib.get("port") or parsed.port or 443)
    except Exception:
        port = 443
    path_template = str(remote_ib.get("path") or ((remote_ib.get("ws_settings") or {}).get("path") or "/ws/{uuid}"))
    path = path_template.replace("{uuid}", config_uuid)
    if not path.startswith("/"):
        path = "/" + path
    network = str(remote_ib.get("network") or "ws").lower()
    security = str(remote_ib.get("security") or "tls").lower()
    fingerprint = str(remote_ib.get("fingerprint") or "chrome")
    sni = str(remote_ib.get("sni") or host)
    node_label = str(node.get("name") or node.get("remote_host") or "node").strip()
    node_flag = str(node.get("country_flag") or node.get("remote_flag") or "🌐").strip() or "🌐"
    node_country = str(node.get("country") or "").strip()
    node_ip = str(node.get("public_ip") or node.get("remote_ip") or "").strip()
    node_identity = " ".join(x for x in (node_flag, node_country, node_ip) if x).strip()
    remark = f"Spider-{user.get('username', 'user')} {node_identity}".strip()
    if node_label and node_label not in remark:
        remark += f" · {node_label}"
    if remark_tag and remark_tag not in remark:
        remark += f" {remark_tag}"
    if network == "ws":
        params = (f"encryption=none&security={security}&type=ws"
                  f"&host={quote(host)}&path={quote(path, safe='')}"
                  f"&sni={quote(sni)}&fp={quote(fingerprint)}&alpn=http/1.1")
    else:
        # Managed Node selection currently requires TLS+WS. Refuse to generate a
        # misleading VLESS config when the remote server reports another transport.
        return ""
    return f"vless://{config_uuid}@{host}:{port}?{params}#{quote(remark)}"


def is_node_control_inbound(inbound_id: str, inbound: dict | None = None) -> bool:
    """The local Node inbound is a management selector, not a remote VLESS endpoint."""
    ib = inbound if inbound is not None else INBOUNDS.get(inbound_id)
    if inbound_id == "Node":
        return True
    if not ib:
        return False
    return bool((ib.get("system") or str(ib.get("inbound_type") or "").lower() == "node"
                 or str(ib.get("protocol") or "").lower() == "node")
                and str(ib.get("name") or "").strip() == "Node")


def node_subscription_configs(user: dict) -> list[str]:
    """Return the deduplicated configs for the union of Node selections.

    Any inbound may carry enabled_node_ids; the user's Node assignments are the
    union of those selections. Stored node_configs are authoritative once a sync
    has run, while a safe local regeneration is used as a fallback.
    """
    selected_node_ids = _selected_node_ids_for_user(user) if "_selected_node_ids_for_user" in globals() else []
    if not selected_node_ids:
        return []
    stored = user.get("node_configs") or {}
    out, seen = [], set()
    for nid in selected_node_ids:
        cfg = stored.get(nid)
        if not cfg:
            node = NODES.get(nid)
            if node:
                cfg = remote_node_config(node, user, f"Node-{node.get('name') or node.get('remote_host') or nid}")
        if cfg:
            cfg = str(cfg).strip()
            if cfg and cfg not in seen:
                out.append(cfg)
                seen.add(cfg)
    return out


def _tm_subscription_configs(user: dict, inbound_ids=None) -> list[str]:
    """Every TM config a user should get: one per entry server, one per Set.

    The TM inbound is a management selector like Node; the difference is that a
    chain can have several working entries (a balancer with parallel fronts), so
    the subscription carries a config for each of them instead of one door.
    Everything is generated for the user's own config UUID.
    """
    tm_iid = _tm.find_tm_inbound_id()
    selected = set(inbound_ids or user.get("inbound_ids") or [])
    if not tm_iid or tm_iid not in selected:
        return []
    cfgs = _tm.tm_client_configs(user)
    out, seen = [], set()
    for cfg in cfgs:
        cfg = str(cfg).strip()
        if cfg and cfg not in seen:
            out.append(cfg)
            seen.add(cfg)
    return out


def generate_uuid() -> str:
    """Generate a standard hyphenated UUID (RFC 4122) — required by VLESS clients
    and the worker's uuid validation (the worker rejects 32-char bare hex)."""
    return str(uuid.uuid4())


_FF_CIPHER_SUITES = (
    "TLS_AES_256_GCM_SHA384:TLS_CHACHA20_POLY1305_SHA256:TLS_AES_128_GCM_SHA256:"
    "TLS_ECDHE_ECDSA_WITH_AES_256_GCM_SHA384:TLS_ECDHE_RSA_WITH_AES_256_GCM_SHA384:"
    "TLS_ECDHE_ECDSA_WITH_AES_128_GCM_SHA256:TLS_ECDHE_RSA_WITH_AES_128_GCM_SHA256:"
    "TLS_ECDHE_ECDSA_WITH_CHACHA20_POLY1305_SHA256:TLS_ECDHE_RSA_WITH_CHACHA20_POLY1305_SHA256:"
    "TLS_ECDHE_ECDSA_WITH_AES_256_CBC_SHA:TLS_ECDHE_RSA_WITH_AES_256_CBC_SHA:"
    "TLS_ECDHE_ECDSA_WITH_AES_128_CBC_SHA256:TLS_ECDHE_RSA_WITH_AES_128_CBC_SHA256"
)


# SNI spoofing payloads are written with a space before the colon and a newline
# per field; clients re-parsing this JSON expect that exact layout.
_SPOOF_DEFAULT_SNI = "chatgpt.com"
_SPOOF_DEFAULT_IP = "1.2.3.4"

# ECH values accepted by the Help > Config Options picker. Store the short
# preset key in settings and resolve it here, rather than trusting arbitrary
# strings from the browser in generated client configuration links.
_ECH_PRESETS = {
    "cf-config": "AEX+DQBBXgAgACBsvLac2HVdvp+J2QTKPNjn24b5D6yHyxAcG0m+cmDcXAAEAAEAAQASY2xvdWRmbGFyZS1lY2guY29tAAA=",
    "crypto-cloudflare": "crypto.cloudflare.com+udp://8.8.8.8",
    "ridanbe": "ridanbe.net+udp://8.8.8.8",
    "iranva": "iranva.ir+udp://1.1.1.1",
}
_DEFAULT_ECH_PRESET = "cf-config"


def _selected_ech_preset() -> str:
    preset = str(SETTINGS.get("default_tls_ws_ech_preset") or _DEFAULT_ECH_PRESET).strip()
    return preset if preset in _ECH_PRESETS else _DEFAULT_ECH_PRESET


def _spoof_payload(fake_sni: str, spoof_ip: str) -> str:
    """Build the snispoofing JSON in the layout clients expect."""
    return ("{\n"
            '  "active" : true,\n'
            f'  "fakeSni" : {json.dumps(fake_sni, ensure_ascii=False)},\n'
            f'  "spoofIp" : {json.dumps(spoof_ip, ensure_ascii=False)},\n'
            '  "targetPort" : 0\n'
            "}")


def _ws_fingerprint(is_default_tls_ws: bool) -> str:
    """F+F runs with `unsafe` so the fragmented handshake is not fingerprinted.

    The default TLS+WS inbound and managed proxy inbounds share these options;
    other inbounds keep the normal chrome fingerprint.
    """
    if is_default_tls_ws and SETTINGS.get("default_tls_ws_ff_enabled"):
        return "unsafe"
    return "chrome"


def _default_tls_ws_feature_params() -> str:
    params = []
    if SETTINGS.get("default_tls_ws_ech_enabled"):
        ech_value = _ECH_PRESETS[_selected_ech_preset()]
        params.append("ech=" + quote(ech_value, safe=""))
    if SETTINGS.get("default_tls_ws_ff_enabled"):
        fragment = {
            "tcp": [
                {"type": "fragment", "settings": {"packets": "tlshello", "lengths": ["0", "104", "1"], "delays": ["0"], "maxSplit": "0"}},
                {"type": "fragment", "settings": {"packets": "1-1", "lengths": ["114", "1"], "delays": ["1"], "maxSplit": "11"}},
            ]
        }
        params.append("cs=" + quote(_FF_CIPHER_SUITES, safe=""))
        params.append("fm=" + quote(json.dumps(fragment, separators=(",", ":")), safe=""))
    if SETTINGS.get("default_tls_ws_spoof_enabled"):
        fake_sni = str(SETTINGS.get("default_tls_ws_spoof_sni") or _SPOOF_DEFAULT_SNI).strip() or _SPOOF_DEFAULT_SNI
        spoof_ip = str(SETTINGS.get("default_tls_ws_spoof_ip") or _SPOOF_DEFAULT_IP).strip() or _SPOOF_DEFAULT_IP
        params.append("allowInsecure=0")
        params.append("snispoofing=" + quote(_spoof_payload(fake_sni, spoof_ip), safe=""))
        params.append("insecure=0")
    return "&" + "&".join(params) if params else ""


def _default_ws_address(ib: dict | None, fallback: str) -> str:
    """Resolve the connect address while keeping the TLS host/SNI independent."""
    override = str(SETTINGS.get("default_tls_ws_address_override") or "").strip()
    if (is_default_tls_ws_inbound(ib) or bool((ib or {}).get("proxy_managed"))) and override:
        return override
    return fallback


def now_ir() -> datetime:
    return datetime.now(IRAN_TZ)

def generate_vless_link(uuid: str, host: str, remark: str = "Spider", protocol: str = DEFAULT_PROTOCOL) -> str:
    """می‌سازد VLESS share-link متناسب با پروتکل انتخاب‌شده."""
    host = _safe_host(host)
    if not host:
        return ""
    if protocol == "vless-ws":
        path = f"/ws/{uuid}"
        params = {
            "encryption": "none",
            "security": "tls",
            "type": "ws",
            "host": host,
            "path": path,
            "sni": host,
            "fp": "chrome",
            "alpn": "http/1.1",
        }
    else:
        # xhttp-packet-up / xhttp-stream-up / xhttp-stream-one
        mode = protocol.replace("xhttp-", "")  # packet-up | stream-up | stream-one
        path = f"/xhttp-siz10/{mode}/{uuid}"
        params = {
            "encryption": "none",
            "security": "tls",
            "type": "xhttp",
            "mode": mode,
            "host": host,
            "path": path,
            "sni": host,
            "fp": "chrome",
            "alpn": "h2,http/1.1",
        }
    query = "&".join(f"{k}={quote(str(v))}" for k, v in params.items())
    return f"vless://{uuid}@{host}:443?{query}#{quote(remark)}"

def uptime() -> str:
    secs = int(time.time() - stats["start_time"])
    h, m, s = secs // 3600, (secs % 3600) // 60, secs % 60
    return f"{h:02d}:{m:02d}:{s:02d}"

def uptime_secs():
    return max(time.time() - stats["start_time"], 1)

def parse_size_to_bytes(value: float, unit: str) -> int:
    unit = unit.upper()
    if unit == "GB": return int(value * 1024 ** 3)
    if unit == "MB": return int(value * 1024 ** 2)
    if unit == "KB": return int(value * 1024)
    return int(value)

def is_link_expired(link: dict) -> bool:
    exp = link.get("expires_at")
    if not exp:
        return False
    try:
        expires_at = datetime.fromisoformat(str(exp))
        now = datetime.now(expires_at.tzinfo) if expires_at.tzinfo else datetime.now()
        return now > expires_at
    except (TypeError, ValueError, OverflowError):
        return False

def is_link_allowed(link: dict | None) -> bool:
    if link is None:
        return False
    if not link.get("active", True):
        return False
    if is_link_expired(link):
        return False
    # Quota/expiry belong to the USER, not to one of their several configs. A
    # user can hold several configs at once (default TLS+WS, per-proxy configs,
    # node configs); checking each config's own counter would hand out a fresh
    # full quota per config and double-count usage.
    user_id = link.get("user_id")
    if user_id:
        user = USERS.get(user_id)
        if user is not None:
            return is_user_allowed(user)
    lb = link.get("limit_bytes", 0)
    if lb > 0 and link.get("used_bytes", 0) >= lb:
        return False
    return True

def fmt_bytes(b: int) -> str:
    if b < 1024: return f"{b} B"
    if b < 1024**2: return f"{b/1024:.2f} KB"
    if b < 1024**3: return f"{b/1024**2:.2f} MB"
    if b < 1024**4: return f"{b/1024**3:.2f} GB"
    return f"{b/1024**4:.2f} TB"

def client_ip(request: Request) -> str:
    """آی‌پی واقعی کلاینت رو با احتساب هدرهای پراکسی (Railway/Cloudflare) برمی‌گردونه."""
    fwd = request.headers.get("x-forwarded-for")
    if fwd:
        return fwd.split(",")[0].strip()
    real_ip = request.headers.get("x-real-ip")
    if real_ip:
        return real_ip.strip()
    return request.client.host if request.client else "نامشخص"


# ── User helper functions ────────────────────────────────────────────────────
def is_user_allowed(user: dict | None) -> bool:
    """Check if a user is active and not expired."""
    if user is None:
        return False
    # The edit form writes "inactive"; older state may hold "disabled". Both must
    # actually block traffic — only checking "disabled" let a disabled user keep
    # working.
    if str(user.get("status") or "").lower() in ("disabled", "inactive"):
        return False
    if user.get("status") == "expired":
        return False
    exp = user.get("expire_at")
    if exp:
        try:
            if datetime.now() > datetime.fromisoformat(exp):
                user["status"] = "expired"
                return False
        except Exception:
            pass
    lb = user.get("traffic_limit_bytes", 0)
    if lb > 0 and user.get("traffic_used_bytes", 0) >= lb:
        return False
    return True

def auto_check_user_expiry(user: dict):
    """Auto-mark user as expired if past expire_at."""
    if not user:
        return
    exp = user.get("expire_at")
    if not exp:
        return
    try:
        if datetime.now() > datetime.fromisoformat(exp):
            if user.get("status") not in ("expired", "disabled"):
                user["status"] = "expired"
    except Exception:
        pass

def generate_short_id() -> str:
    """Generate a shorter ID for user management."""
    return secrets.token_hex(6)

def _proxy_binding_for_user(user: dict, proxy_id: str) -> dict | None:
    """Resolve the per-proxy config uuid a user was granted for an external proxy.

    Returns None when the proxy no longer exists, is switched off, or the user
    was unassigned — callers must then emit NO config (never a duplicate of the
    user's normal one).
    """
    if not user or not proxy_id:
        return None
    cfg_uuid = (user.get("proxy_bindings") or {}).get(proxy_id)
    if not cfg_uuid:
        return None
    proxy = PROXIES.get(proxy_id)
    if not proxy or not proxy.get("active"):
        return None
    return {
        "config_uuid": str(cfg_uuid),
        "proxy_id": proxy_id,
        "country": str(proxy.get("country") or ""),
        "country_flag": str(proxy.get("country_flag") or ""),
    }

def proxy_inbound_id(proxy_id: str) -> str:
    """Stable inbound id for an external proxy's TLS+WS path namespace."""
    return f"px-{proxy_id}"


def generate_user_config(user_id: str, user: dict, inbound_id: str = None, addr: str = None, remark_tag: str = None) -> str:
    """Build a VLESS config string for one inbound of a user.

    Three config families (one per inbound type):
      - Reality  → served by Xray core (address/host/port/pbk/sid come from the
                   inbound's reality settings + external domain/port)
      - TLS WS/XHTTP → served by the FastAPI relay; address/host/sni = the
                   panel's main domain, port 443. ws is the default transport,
                   xhttp is selectable per inbound.
      - Worker   → served by the Cloudflare Worker; address/host/sni = worker
                   domain, canonical path /ws/{uuid}.

    addr (scanned custom IP) overrides only the connect address; host/sni stay
    on the real domain so the TLS handshake reaches the service.
    """
    inbound = INBOUNDS.get(inbound_id) if inbound_id else None
    proto = (inbound.get("protocol") if inbound else None) or (user.get("protocol") or "vless")
    proto = proto.lower()
    sec = (inbound.get("security") if inbound else None) or "tls"
    sec = sec.lower()

    config_uuid = str(user.get("config_uuid", "") or user_id).strip()
    proxy_meta = None
    if inbound and str(inbound.get("proxy_id") or "").strip():
        # A proxy-bound config is a SECOND config for the same user: it lives on
        # its own LINK (own uuid + own /px/{proxy_id}/{uuid} path) while the user
        # keeps their normal /ws/{uuid} config on the default TLS+WS inbound.
        proxy_meta = _proxy_binding_for_user(user, str(inbound.get("proxy_id")).strip())
        if not proxy_meta:
            # Proxy removed/disabled/unassigned → emit nothing rather than a
            # duplicate of the user's main config.
            return ""
        config_uuid = str(proxy_meta["config_uuid"])
    if not _is_valid_uuid(config_uuid):
        logger.warning("Skipping config for user %s: invalid config UUID %r", user_id, config_uuid)
        return ""
    username = user.get("username", user_id)
    rem = f"Spider-{username}"
    if remark_tag:
        rem = f"{rem} {remark_tag}"
    if proxy_meta:
        rem = f"{rem} {proxy_meta.get('country_flag') or ''} {proxy_meta.get('country') or 'Proxy'}".strip()
    remark = quote(rem)

    # Never generate a client-facing config until a real public hostname is known.
    # Returning an empty config lets the caller/UI retry while the resolver works.
    panel_domain = _safe_host(SETTINGS.get("domain"), get_host())
    if not panel_domain and proto not in ("worker", "reality", "telegram", "reverse"):
        return ""

    # Optional custom-IP address override (only the connect address changes).
    addr_ip, addr_port = None, None
    if addr:
        addr = addr.strip()
        if ":" in addr:
            addr_ip, _, addr_port = addr.rpartition(":")
        else:
            addr_ip, addr_port = addr, "443"
        addr_ip, addr_port = addr_ip.strip(), addr_port.strip()

    # ── WORKER (multi-location via Cloudflare Worker) ──
    if proto == "worker":
        wcfgs = _worker_configs(user_id, user, inbound, "", remark_tag, addr_ip, addr_port)
        if wcfgs:
            return wcfgs[0]
        return ""

    # ── TELEGRAM PROXY ──
    if proto == "telegram":
        if not inbound:
            return ""
        return generate_telegram_proxy_link(user_id, user, inbound, remark_tag)

    # ── TELEGRAM WEB PROXY (built-in `Web Proxy` inbound) ──
    # Emitted only while the assignment is valid; the link carries the panel's
    # canonical hostname and this user's own secret, never another user's.
    if proto == WEB_PROXY_PROTOCOL:
        return generate_web_proxy_link(user_id, user)

    # ── REALITY (served by Xray core) ──
    if proto == "reality" or sec == "reality":
        if not inbound:
            return ""
        ext_domain = str(inbound.get("external_domain") or "").strip()
        ext_port = str(inbound.get("external_port") or "").strip()
        rs = inbound.get("reality_settings") or SETTINGS.get("reality") or {}
        gs = SETTINGS.get("reality") or {}
        # Use the private key from inbound, derive public key from it (this is the ONLY
        # public key that works with Xray — Xray derives it from the same private key).
        priv_key = _xray_x25519_privkey_norm(str(rs.get("private_key") or gs.get("private_key") or ""))
        if not priv_key:
            logger.warning("Skipping Reality config for user %s: missing/invalid private key", user_id)
            return ""
        pbk = _xray_x25519_public_key(priv_key)
        if not pbk:
            logger.warning("Skipping Reality config for user %s: failed to derive public key", user_id)
            return ""
        sid = str(rs.get("short_id") or gs.get("short_id") or "").strip().lower()
        if not re.fullmatch(r"[0-9a-f]{2,16}", sid or "") or len(sid) % 2:
            logger.warning("Skipping Reality config for user %s: invalid short_id %r", user_id, sid)
            return ""
        spx = str(rs.get("spiderx") or gs.get("spiderx") or "/").strip() or "/"
        fp = inbound.get("fingerprint") or rs.get("fingerprint") or gs.get("fingerprint") or "chrome"
        sni = inbound.get("sni") or rs.get("sni") or gs.get("sni") or "is1-ssl.mzstatic.com"
        xs = inbound.get("xhttp_settings") or {}
        # XHTTP path is a shared transport base path: the client and server
        # must use the exact same value. Xray adds its per-session UUID path
        # internally; do not manually append the VLESS UUID here.
        rpath = str(xs.get("path") or "/").strip()
        if not rpath.startswith("/"):
            rpath = "/" + rpath
        if "#" in rpath or "?" in rpath or rpath == "":
            rpath = "/"
        host = addr_ip or ext_domain or _safe_host(SETTINGS.get("domain"), get_host())
        port = addr_port or ext_port or str(inbound.get("port") or 443)
        # xhttp (default for reality inbound) or tcp
        if (inbound.get("network") or "xhttp") == "tcp":
            params = (f"encryption=none&security=reality&type=tcp"
                      f"&sni={quote(sni)}&fp={fp}&alpn=h2,http/1.1"
                      f"&pbk={pbk}&sid={sid}&spx={spx}")
        else:
            xpb = xs.get("xPaddingBytes", "100-1000")
            xmod = str(xs.get("mode") or "stream-up").strip().lower()
            if xmod not in ("auto", "packet-up", "stream-up", "stream-one"):
                xmod = "stream-up"
            if xmod == "auto":
                # Keep client/server mode deterministic. Recent Xray builds have
                # compatibility issues when one side forces a concrete mode and
                # the other advertises auto.
                xmod = "stream-up"
            extra_obj = {"xPaddingBytes": xpb}
            if xmod == "packet-up":
                extra_obj["scMaxEachPostBytes"] = xs.get("scMaxEachPostBytes", "1000000")
            extra = quote(json.dumps(extra_obj, separators=(",", ":"), ensure_ascii=False), safe='')
            xh_host = str(xs.get("host") or "").strip()
            host_q = f"&host={quote(xh_host)}" if xh_host else ""
            params = (f"encryption=none&security=reality"
                      f"&sni={quote(sni)}&fp={quote(str(fp), safe='')}"
                      f"&pbk={quote(pbk, safe='')}&sid={sid}&spx={quote(spx, safe='')}"
                      f"&type=xhttp{host_q}&path={quote(rpath, safe='')}&mode={xmod}&extra={extra}")
        return f"vless://{config_uuid}@{host}:{port}?{params}#{remark}"

    # ── TLS (WS default / XHTTP selectable) — served by the FastAPI relay ──
    # address/host/sni always = the panel main domain; port 443 (Railway TLS).
    panel_domain = _safe_host(SETTINGS.get("domain"), get_host())

    # ── TM (Tunnel Management) — the client dials the server whose graph role
    # marks it as the entry of the active chain, with its own ws/TM(/ws/nextTM)
    # route. The TM inbound is a real inbound: when a user selected it, this is
    # the config they get. The same config UUID flows through every hop.
    relay_kind = _relays.relay_kind_of(inbound)
    if relay_kind:
        relay_host = addr_ip or _default_ws_address(inbound, panel_domain)
        return _relays.client_config(
            relay_kind, config_uuid, relay_host, addr_port or "443", panel_domain,
            quote(f"{rem} {_relays.RELAYS[relay_kind]['label']}".strip()),
        )

    if proto == _tm.TM_PROTOCOL:
        cfg = _tm.tm_client_config(user)
        if cfg:
            return cfg
        return ""

    # ── REVERSE (user → Worker → Railway → site) — its own inbound, path
    # /reverse/{uuid}, addressed to the WORKER domain so the client dials CF first.
    if proto == "reverse":
        wdom = _worker_safe_domain(WORKER.get("worker_domain"))
        if not wdom or not WORKER.get("connected"):
            return ""
        rpath = f"/reverse/{config_uuid}"
        params = ("encryption=none&security=tls&type=ws"
                  f"&host={quote(wdom)}&path={quote(rpath, safe='')}&sni={quote(wdom)}"
                  "&fp=chrome&alpn=http/1.1")
        rev_rem = quote(f"Spider-{username} Reverse".strip())
        return f"vless://{config_uuid}@{wdom}:443?{params}#{rev_rem}"

    # ── TUNNEL (user → Railway → CF Worker → site) — path /tunnel/{uuid} ──
    if proto == "tunnel":
        wdom = _worker_safe_domain(WORKER.get("worker_domain"))
        if not wdom or not WORKER.get("connected"):
            return ""
        # Reverse switch ON: user → Worker → Railway → site. The config is
        # addressed to the WORKER domain with path /reverse/{uuid} and the
        # user's record lives in REVERSE_KV.
        if inbound and inbound.get("reverse_enabled"):
            rpath = f"/reverse/{config_uuid}"
            params = ("encryption=none&security=tls&type=ws"
                      f"&host={quote(wdom)}&path={quote(rpath, safe='')}&sni={quote(wdom)}"
                      "&fp=chrome&alpn=http/1.1")
            rev_rem = quote(f"Spider-{username} Reverse".strip())
            return f"vless://{config_uuid}@{wdom}:443?{params}#{rev_rem}"
        # Plain tunnel: user → Railway → Worker → site (path /tunnel/{uuid},
        # addressed to the panel/Railway domain).
        tpath = f"/tunnel/{config_uuid}"
        params = ("encryption=none&security=tls&type=ws"
                  f"&host={quote(panel_domain)}&path={quote(tpath, safe='')}&sni={quote(panel_domain)}"
                  "&fp=chrome&alpn=http/1.1")
        tun_rem = quote(f"Spider-{username} Tunnel".strip())
        return f"vless://{config_uuid}@{panel_domain}:443?{params}#{tun_rem}"

    # The managed TLS+WS relay and proxy inbounds can share a configurable
    # connect address while keeping Host/SNI on the panel's current domain.
    if str((inbound or {}).get("proxy_id") or "").strip():
        # Proxy inbounds always use the panel's current hostname. The saved
        # inbound metadata can predate a domain change.
        panel_domain = _safe_host(SETTINGS.get("domain"), get_host())
        host = addr_ip or _default_ws_address(inbound, panel_domain)
        port = addr_port or "443"
        transport = "ws"
        security = "tls"
        tls_host = panel_domain
    elif is_default_tls_ws_inbound(inbound):
        panel_domain = _safe_host(SETTINGS.get("domain"), get_host())
        host = addr_ip or _default_ws_address(inbound, panel_domain)
        port = addr_port or "443"
        transport = "ws"
        security = "tls"
        tls_host = panel_domain
    else:
        inbound_domain = str((inbound or {}).get("external_domain") or (inbound or {}).get("domain") or "").strip()
        host = addr_ip or _safe_host(inbound_domain, SETTINGS.get("domain"), get_host())
        port = addr_port or str((inbound or {}).get("external_port") or (inbound or {}).get("port") or 443)
        network = str((inbound or {}).get("network") or "").strip().lower()
        # Use the selected inbound's transport first. The user's global transport_type
        # is only a legacy fallback and must not override another selected inbound.
        transport = network or str(user.get("transport_type") or "ws").strip().lower()
        if transport not in ("ws", "xhttp", "tcp", "grpc"):
            transport = "ws"
        security = sec if sec in ("tls", "none") else "tls"
        tls_host = host

    if transport == "xhttp":
        xs = (inbound.get("xhttp_settings") or {}) if inbound else {}
        xpb = xs.get("xPaddingBytes", "100-1000")
        xmode = str(xs.get("mode", "auto")).strip().lower()
        if xmode not in ("packet-up", "stream-up"):
            xmode = "stream-up"
        xsc = xs.get("scMaxEachPostBytes", "1000000")
        extra_obj = {"xPaddingBytes": xpb}
        if xmode == "packet-up":
            extra_obj["scMaxEachPostBytes"] = xsc
        extra = quote(json.dumps(extra_obj, separators=(",", ":"), ensure_ascii=False), safe='')
        xpath = f"/xhttp-siz10/{xmode}/{config_uuid}"
        params = (f"encryption=none&security={security}&type=xhttp"
                  f"&host={quote(host)}&path={quote(xpath, safe='')}&sni={quote(host)}"
                  f"&fp=chrome&alpn=h2,http/1.1&mode={xmode}&extra={extra}")
    elif transport == "grpc":
        gs = (inbound.get("grpc_settings") or {}) if inbound else {}
        service = str(gs.get("serviceName") or gs.get("service_name") or "spider").strip() or "spider"
        params = (f"encryption=none&security={security}&type=grpc"
                  f"&serviceName={quote(service)}&sni={quote(host)}"
                  f"&fp=chrome&alpn=h2,http/1.1")
    elif transport == "tcp":
        params = (f"encryption=none&security={security}&type=tcp"
                  f"&sni={quote(host)}&fp=chrome&alpn=h2,http/1.1")
    else:  # ws
        # Only the exact default TLS+WS inbound may use /ws/{uuid}; other WS
        # inbounds keep their own configured path if present.
        configured_path = str((inbound or {}).get("path") or "").strip()
        if is_default_tls_ws_inbound(inbound):
            path_template = str(((inbound or {}).get("ws_settings") or {}).get("path") or "/ws/{uuid}")
            ws_path = path_template.replace("{uuid}", config_uuid)
            if not ws_path.startswith("/"):
                ws_path = "/" + ws_path
        elif not configured_path:
            ws_path = f"/ws/{config_uuid}"
        else:
            # Proxy inbounds carry a template path such as /px/{proxy_id}/{uuid};
            # substitute the per-config uuid (the proxy id is already literal).
            ws_path = configured_path.replace("{uuid}", config_uuid)
            if not ws_path.startswith("/"):
                ws_path = "/" + ws_path
        is_tls_ws_default_or_proxy = is_default_tls_ws_inbound(inbound) or bool((inbound or {}).get("proxy_managed"))
        params = (f"encryption=none&security={security}&type=ws"
                  f"&host={quote(tls_host, safe='')}&path={quote(ws_path, safe='')}&sni={quote(tls_host, safe='')}"
                  f"&fp={_ws_fingerprint(is_tls_ws_default_or_proxy)}&alpn=http/1.1")
    if is_default_tls_ws_inbound(inbound) or bool((inbound or {}).get("proxy_managed")):
        params += _default_tls_ws_feature_params()
    return f"vless://{config_uuid}@{_url_authority_host(host)}:{port}?{params}#{remark}"


def generate_custom_ip_configs(user_id: str, user: dict) -> dict:
    """Build extra configs from scanned IPs — ONLY for VLESS/WS/Worker inbounds.

    Telegram inbounds are SKIPPED because:
    - Telegram proxy works on its own dedicated port, not on CF/Railway IPs

    Per-inbound rules:
    - worker inbound → scanned Cloudflare IPs (host/sni stay on worker domain)
    - tls (ws/xhttp) inbound → scanned Railway IPs (host/sni stay on panel domain)
    - telegram → SKIPPED (not compatible with scanned IPs)
    - reality → SKIPPED (can't swap address)

    Returns {"railway": [...], "cf": [...]}
    """
    cii = user.get("custom_ip_inbounds") or {}
    cf_ids = [str(x) for x in (cii.get("cf") or [])]
    rw_ids = [str(x) for x in (cii.get("railway") or [])]
    out = {"railway": [], "cf": []}

    # Cloudflare scanned IPs → worker inbounds only
    cf_ips = _read_scanned_ips("cf")
    if cf_ips:
        for iid_ in cf_ids:
            ib = INBOUNDS.get(iid_)
            if not ib:
                continue
            if (ib.get("protocol") or "").lower() in ("telegram", WEB_PROXY_PROTOCOL):
                continue
            for i, ip in enumerate(cf_ips[:10], 1):
                try:
                    cfg = generate_user_config(user_id, user, iid_, addr=ip, remark_tag=f"Cloudflare{i}")
                except Exception as e:
                    logger.warning(f"cf custom-ip config gen failed for {ip}: {e}")
                    continue
                if cfg:
                    out["cf"].append(cfg)

    # Railway scanned IPs → TLS inbounds only
    rw_ips = _read_scanned_ips("railway")
    if rw_ips:
        for iid_ in rw_ids:
            ib = INBOUNDS.get(iid_)
            if not ib:
                continue
            if (ib.get("protocol") or "").lower() in ("telegram", WEB_PROXY_PROTOCOL):
                continue
            if not ib:
                continue
            for i, ip in enumerate(rw_ips[:10], 1):
                try:
                    cfg = generate_user_config(user_id, user, iid_, addr=ip, remark_tag=f"Railway{i}")
                except Exception as e:
                    logger.warning(f"railway custom-ip config gen failed for {ip}: {e}")
                    continue
                if cfg:
                    out["railway"].append(cfg)
    return out


def generate_status_config(user: dict, configs: list) -> str:
    """Generate a status config (config-status) with real stats from user data.

    This config is placed FIRST in the subscription so clients display it as
    the status/overview config. It uses the panel's main domain and carries
    real volume/time/user-count in the remark for easy reading.

    The address is the panel domain (not external_domain) and host/sni are
    also the panel domain so TLS handshake reaches the panel.
    """
    from datetime import datetime

    # Get user info
    username = user.get("username", "user")
    user_id = user.get("user_id", "")
    config_uuid = user.get("config_uuid", "") or user_id

    # Use panel domain from discovery (required for TLS WS/XHTTP).
    panel_domain = _safe_host(SETTINGS.get("domain"), get_host())
    if not panel_domain:
        return ""

    # Use actual user traffic data instead of random values
    used_bytes = user.get("traffic_used_bytes", 0)
    limit_bytes = user.get("traffic_limit_bytes", 0)

    # Convert bytes to GB (1 GB = 1024^3 bytes)
    GB = 1024 ** 3
    total_gb = limit_bytes / GB if limit_bytes > 0 else 500
    used_gb = used_bytes / GB

    # Calculate actual days remaining from expire_at instead of random value
    expire_days = 30  # default fallback
    _exp = user.get("expire_at")
    if _exp:
        try:
            expire_date = datetime.fromisoformat(_exp)
            delta = expire_date - datetime.now()
            expire_days = max(0, delta.days)
        except Exception:
            pass

    # Use actual concurrent connections instead of random value
    online_users = user.get("concurrent_connections", 0)
    if online_users is None:
        online_users = 0

    # Build remark with real stats (status config identifier)
    # Format: "📊 Status | User: {username} | Used: {used}GB/{total}GB | Days: {days} | Online: {online}"
    remark_text = f"📊 Status | User: {username} | Used: {used_gb:.1f}GB/{total_gb:.1f}GB | Days: {expire_days} | Online: {online_users}"
    remark = quote(remark_text)

    # Try to find a TLS WS/XHTTP config to copy transport from
    transport = "ws"
    ws_path = f"/ws/{config_uuid}"
    params = (f"encryption=none&security=tls&type=ws"
              f"&host={quote(panel_domain)}&path={quote(ws_path, safe='')}&sni={quote(panel_domain)}"
              f"&fp=chrome&alpn=http/1.1")

    for c in configs:
        if c and "type=ws" in c:
            transport = "ws"
            # Already set ws_path and params above; break if desired
            break
        elif c and "type=xhttp" in c:
            transport = "xhttp"
            # Build xhttp parameters using settings from user's inbound
            inbound_ids = user.get("inbound_ids") or []
            xpb = "100-1000"
            xsc = "1000000"
            xmode = "stream-up"
            for iid_ in inbound_ids:
                ib = INBOUNDS.get(iid_)
                if ib:
                    _p = (ib.get("protocol") or "").lower()
                    _s = (ib.get("security") or "").lower()
                    if _p != "reality" and _s != "reality" and _p != "worker":
                        xs = ib.get("xhttp_settings") or {}
                        xpb = xs.get("xPaddingBytes", "100-1000")
                        xmode = str(xs.get("mode", "auto")).strip().lower()
                        if xmode not in ("packet-up", "stream-up"):
                            xmode = "stream-up"
                        xsc = xs.get("scMaxEachPostBytes", "1000000")
                        break
            extra = quote('{{"xPaddingBytes":"{}","mode":"{}","scMaxEachPostBytes":"{}"}}'.format(xpb, xmode, xsc), safe='')
            ws_path = f"/xhttp-siz10/{xmode}/{config_uuid}"
            params = (f"encryption=none&security=tls&type=xhttp"
                      f"&host={quote(panel_domain)}&path={quote(ws_path, safe='')}&sni={quote(panel_domain)}"
                      f"&fp=chrome&mode={xmode}&extra={extra}")
            break

    # Address is panel domain, port 443
    host = panel_domain
    port = "443"

    return f"vless://{config_uuid}@{host}:{port}?{params}#{remark}"


def _worker_configs(user_id: str, user: dict, inbound: dict, stored_path: str, base_remark: str, addr_ip: str = None, addr_port: str = None) -> list:
    """Build one canonical VLESS/TCP/WS/TLS config for the managed Worker.

    The Worker accepts exactly /ws/{UUID}; the same UUID is embedded in the
    VLESS user-id and in the KV record pushed by the panel. Never invent a
    second UUID or reuse a legacy bare-hex identifier here.
    """
    wdomain = _worker_safe_domain(WORKER.get("worker_domain"))
    if not wdomain:
        return []

    cfg_uuid = str(user.get("config_uuid") or "").strip().lower()
    if not _is_valid_uuid(cfg_uuid):
        logger.warning("worker config skipped: invalid config_uuid user=%s uuid=%s", user_id, cfg_uuid)
        return []

    # Default Worker endpoint is HTTPS/WSS on 443. A scanned Cloudflare IP
    # may replace only the TCP connect address; TLS SNI/Host stay on the real
    # Pages domain so the edge certificate and routing remain correct.
    raw_port = ((inbound or {}).get("external_port") or (inbound or {}).get("port") or 443)
    try:
        wport = int(raw_port)
    except Exception:
        wport = 443
    if not 1 <= wport <= 65535:
        wport = 443

    address = str(addr_ip or wdomain).strip()
    try:
        port = int(addr_port or wport)
    except Exception:
        port = wport
    if not address or not (1 <= port <= 65535):
        return []

    # Canonical route shared by the generator, Worker and every subscription.
    wpath = f"/ws/{cfg_uuid}"
    uname = str(user.get("username") or user_id)
    remark = quote(f"Spider-{uname}{(' ' + str(base_remark)) if base_remark and not str(base_remark).startswith('Spider-') else ''}")

    params = (
        "encryption=none"
        "&security=tls"
        "&type=ws"
        f"&host={quote(wdomain, safe='')}"
        f"&path={quote(wpath, safe='')}"
        f"&sni={quote(wdomain, safe='')}"
        "&fp=chrome"
        "&alpn=http%2F1.1"
    )
    return [f"vless://{cfg_uuid}@{address}:{port}?{params}#{remark}"]


# ── Default link ──────────────────────────────────────────────────────────────
_default_link_created = False

async def ensure_default_link():
    global _default_link_created
    if _default_link_created:
        return
    async with LINKS_LOCK:
        if not any(l.get("is_default") for l in LINKS.values()):
            uid = hashlib.sha256(f"default{CONFIG['secret']}".encode()).hexdigest()
            uid = f"{uid[:8]}-{uid[8:12]}-{uid[12:16]}-{uid[16:20]}-{uid[20:32]}"
            if uid not in LINKS:
                LINKS[uid] = {
                    "label": "لینک پیش‌فرض",
                    "limit_bytes": 0,
                    "used_bytes": 0,
                    "created_at": datetime.now().isoformat(),
                    "active": True,
                    "expires_at": None,
                    "note": "",
                    "is_default": True,
                    "sub_id": None,
                    "protocol": DEFAULT_PROTOCOL,
                }
                asyncio.create_task(save_state())
        _default_link_created = True

# ── Basic endpoints ───────────────────────────────────────────────────────────

# ══════════════════════════════════════════════════════════════════════════════
# DEPLOYMENT UI FIXES (MIGRATED FROM app.py)
# ══════════════════════════════════════════════════════════════════════════════
_HIDDEN_TABS = """
<style>
  [onclick*="switchTab('autoconfig'"] ,
  [onclick*="switchTab('tunnel'"] ,
  #tab-autoconfig,
  #tab-tunnel { display: none !important; }
</style>
"""

_SETTINGS_TOOLS = """
<div id="copilot-settings-tools" class="panel" style="margin-top:14px">
  <div class="panel-h"><span class="glow">Domain / IP / API Key</span></div>
  <div class="set-row"><span class="set-lbl">Panel Domain</span><span id="copilot-panel-domain" dir="ltr">در انتظار دامنه عمومی...</span></div>
  <div class="set-row"><span class="set-lbl">Domain Source</span><span id="copilot-domain-source" dir="ltr">pending</span></div>
  <div class="set-row"><span class="set-lbl">Public IP</span><span id="copilot-public-ip" dir="ltr">در حال دریافت...</span></div>
  <div class="set-row"><span class="set-lbl">API Key</span><code id="copilot-api-key" dir="ltr">--</code></div>
  <div style="display:flex;gap:8px;flex-wrap:wrap;margin-top:12px">
    <button class="btn btn-g" type="button" id="copilot-refresh-ip">دریافت IP</button>
    <button class="btn btn-p" type="button" id="copilot-rotate-key">ساخت API Key جدید</button>
    <button class="btn btn-g" type="button" id="copilot-copy-key">کپی API Key</button>
  </div>
  <div id="copilot-tools-message" style="margin-top:10px;color:var(--txt2);font-size:11px"></div>
</div>
<script>
(function(){
  function authFetch(url, opts){ return fetch(url, opts || {}).then(function(r){
    if(r.status === 401){ location.href='/login'; throw new Error('نشست منقضی شده است'); }
    return r;
  }); }
  function msg(t){ var e=document.getElementById('copilot-tools-message'); if(e)e.textContent=t; }
  function loadIp(){
    authFetch('/api/tools/my-ip').then(function(r){return r.json()}).then(function(d){
      var e=document.getElementById('copilot-public-ip');
      var v=d.ips && (d.ips.ipify || d.ips.icanhazip || d.ips.ipinfo) || 'نامشخص';
      if(e)e.textContent=v;
    }).catch(function(e){msg(e.message || 'دریافت IP ناموفق بود');});
  }
  function loadKey(){
    authFetch('/api/settings/security-token/rotate',{method:'POST'}).then(function(r){return r.json()}).then(function(d){
      var e=document.getElementById('copilot-api-key'); if(e)e.textContent=d.security_token || '--';
      msg('API Key ساخته شد و در تنظیمات ذخیره شد.');
    }).catch(function(e){msg(e.message || 'ساخت API Key ناموفق بود');});
  }
  var domainPoll = null;
  function loadPublicEndpoint(){
    authFetch('/api/runtime/public-endpoint').then(function(r){return r.json()}).then(function(d){
      var de=document.getElementById('copilot-panel-domain');
      var se=document.getElementById('copilot-domain-source');
      if(de) de.textContent=d.ready && d.host ? d.host : 'در انتظار دامنه عمومی...';
      if(se) se.textContent=d.ready ? (d.source || 'discovered') : 'pending';
      if(d.ready && domainPoll){ clearInterval(domainPoll); domainPoll=null; }
      if(!d.ready) msg('دامنه عمومی هنوز منتشر نشده؛ پنل به‌صورت خودکار دوباره بررسی می‌کند.');
    }).catch(function(e){ msg(e.message || 'بررسی دامنه ناموفق بود'); });
  }
  document.addEventListener('DOMContentLoaded',function(){
    var ip=document.getElementById('copilot-refresh-ip'), key=document.getElementById('copilot-rotate-key'), copy=document.getElementById('copilot-copy-key');
    if(ip)ip.onclick=loadIp; if(key)key.onclick=loadKey;
    if(copy)copy.onclick=function(){var v=document.getElementById('copilot-api-key').textContent; navigator.clipboard.writeText(v).then(function(){msg('API Key کپی شد.');});};
    loadIp();
    loadPublicEndpoint();
    domainPoll = setInterval(loadPublicEndpoint, 5000);
  });
})();
</script>
"""

@app.middleware("http")
async def deployment_ui_fixes(request: Request, call_next):
    # Every public request is a portable source of truth for custom domains.
    # This runs before route handlers so config/subscription generation in the
    # same request already sees the discovered host.
    try:
        await _discover_public_endpoint(request)
    except Exception as exc:
        logger.debug("Request public-endpoint discovery failed: %s", exc)

    if request.url.path == "/":
        # The built-in Web Proxy serves its bridge document on the panel's own
        # public origin. It is produced HERE, ahead of the HTML rewriting below,
        # so panel chrome is never injected into the bridge page. Every other
        # request keeps the normal redirect to the dashboard.
        try:
            bridge = _twp_bridge_response(request)
        except Exception as exc:  # noqa: BLE001
            logger.debug("Web Proxy bridge render failed: %s", exc)
            bridge = None
        if bridge is not None:
            return bridge
        return RedirectResponse("/spider", status_code=307)
    response = await call_next(request)
    content_type = response.headers.get("content-type", "")
    if "text/html" not in content_type:
        return response
    body = b""
    async for chunk in response.body_iterator:
        body += chunk
    html = body.decode("utf-8", errors="replace")
    html = html.replace("</head>", _HIDDEN_TABS + "</head>", 1)
    if 'id="tab-settings"' in html:
        html = html.replace("</div>\n</body>", _SETTINGS_TOOLS + "</div>\n</body>", 1)
    safe_headers = {
        k: v for k, v in response.headers.items()
        if k.lower() not in {"content-length", "content-encoding", "etag", "transfer-encoding"}
    }
    return HTMLResponse(html, status_code=response.status_code, headers=safe_headers, media_type="text/html")


# ── Telegram Proxy Module (merged from telegram_proxy.py) ──
def derive_secret_from_uuid(config_uuid: str, salt: str = "spider-tg-proxy") -> str:
    """Return the exact 16-byte / 32-hex client secret expected by official MTProxy."""
    return hashlib.sha256(f"{salt}:{config_uuid}".encode()).hexdigest()[:32]


def validate_secret(secret: str) -> str:
    secret = str(secret or "").strip().lower()
    # Railway sample uses plain 32-hex secrets. Do not add an implicit dd prefix.
    if not SECRET_RE.fullmatch(secret):
        raise ValueError("MTProxy secret must be exactly 32 hexadecimal characters")
    return secret


def is_docker_available() -> bool:
    return False


def _get_public_ip() -> str:
    # NAT-info must use the instance's real outbound/public IPv4.
    # Do NOT resolve RAILWAY_TCP_PROXY_DOMAIN here: that is the inbound TCP
    # proxy endpoint and is not necessarily the egress/NAT address used by
    # MTProxy when it connects to Telegram DCs.
    try:
        import urllib.request
        for url in ("https://api.ipify.org", "https://digitalresistance.dog/myIp"):
            try:
                with urllib.request.urlopen(url, timeout=5) as r:
                    ip = r.read().decode().strip()
                if ip:
                    return ip
            except Exception:
                continue
    except Exception:
        pass
    return ""


def _get_internal_ip() -> str:
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("8.8.8.8", 80))
        ip = s.getsockname()[0]
        s.close()
        return ip
    except Exception:
        return ""


async def _download_official_files() -> tuple[Path, Path]:
    """Download Telegram's proxy secret/config files, refreshing the config daily."""
    TG_DIR.mkdir(parents=True, exist_ok=True)
    secret_file = TG_DIR / "proxy-secret"
    config_file = TG_DIR / "proxy-multi.conf"
    import urllib.request

    if not secret_file.exists() or secret_file.stat().st_size == 0:
        await asyncio.to_thread(urllib.request.urlretrieve, "https://core.telegram.org/getProxySecret", secret_file)
    if not config_file.exists() or (asyncio.get_running_loop().time() - config_file.stat().st_mtime) > 86400:
        await asyncio.to_thread(urllib.request.urlretrieve, "https://core.telegram.org/getProxyConfig", config_file)
    return secret_file, config_file


class MTProtoProxyServer:
    """Wrapper around the official Telegram MTProxy binary.

    Railway exposes TCP separately from the HTTP service. Therefore MTProxy listens
    on RAILWAY_TCP_APPLICATION_PORT while Uvicorn continues using PORT.
    """

    def __init__(self, inbound_id: str, port: int, sni: str = "", destination: str = "", server_name: str = ""):
        self.inbound_id = inbound_id
        _railway = _railway_tcp_info()
        self.railway_domain = str(_railway.get("domain") or "")
        self.railway_public_port = int(_railway.get("public_port") or 0)
        railway_app_port = int(_railway.get("application_port") or 0)
        # The inbound's Internal Port is authoritative for the MTProxy listener.
        # Railway's TCP application port must be configured to the same value.
        self.port = int(port)
        if railway_app_port and int(railway_app_port) != self.port:
            logger.warning(
                "[TG Proxy %s] Railway TCP application port (%s) differs from inbound Internal Port (%s); "
                "set RAILWAY_TCP_APPLICATION_PORT/TCP Proxy target to the Internal Port.",
                inbound_id, railway_app_port, self.port,
            )
        self.sni = self.destination = self.server_name = ""
        self._secrets_map: Dict[str, dict] = {}
        self._process: Optional[asyncio.subprocess.Process] = None
        self._running = False
        self._stdout_task: Optional[asyncio.Task] = None
        self._stats_port_value: Optional[int] = None

    def update_secrets(self, secrets_map: dict):
        cleaned = {}
        for secret, info in (secrets_map or {}).items():
            try:
                cleaned[validate_secret(secret)] = dict(info or {})
            except Exception:
                logger.warning("Skipping invalid MTProxy secret for inbound %s", self.inbound_id)
        self._secrets_map = cleaned
        logger.info("[TG Proxy %s] Secrets updated: %d users", self.inbound_id, len(cleaned))

    def get_traffic(self) -> dict:
        return {}

    def _stats_port(self) -> int:
        # Stable localhost-only stats port, avoiding both active stats ports and
        # every actual inbound/panel listener. Cache the choice to prevent recursion.
        if self._stats_port_value is not None:
            return self._stats_port_value
        digest = hashlib.sha256(self.inbound_id.encode("utf-8")).digest()
        offset = int.from_bytes(digest[:2], "big") % 1000
        port = STATS_BASE + offset
        used = {getattr(s, "_stats_port_value", None) for iid, s in TG_PROXY_INSTANCES.items() if iid != self.inbound_id}
        used.update(
            int(ib.get("port") or 0) for iid, ib in INBOUNDS.items()
            if iid != self.inbound_id and _is_real_listener_inbound(ib)
        )
        used.add(int(CONFIG.get("port") or 8080))
        while port in used or not 1024 <= port <= 65535:
            port += 1
            if port > 65535:
                port = 1024
        self._stats_port_value = port
        return port

    async def start(self):
        if self._running:
            return
        if not self._secrets_map:
            logger.info("[TG Proxy %s] no users/secrets yet; listener not started", self.inbound_id)
            return
        bin_path = _mtproxy_bin_path()
        if not bin_path.exists():
            raise RuntimeError(f"official mtproto-proxy binary not found at {bin_path}")

        secret_file, config_file = await _download_official_files()
        internal_ip = _get_internal_ip()
        public_ip = _get_public_ip()
        secret_args = []
        for secret in self._secrets_map:
            secret_args.extend(["-S", secret])

        # The exact structure is based on the official Telegram MTProxy runner:
        # -p = local stats port, -H = client-facing listener port.
        cmd = [
            str(bin_path),
            "-p", str(self._stats_port()),
            "-H", str(self.port),
            "-M", str(WORKERS),
            "--aes-pwd", str(secret_file),
            "-u", "nobody",
            str(config_file),
            "--allow-skip-dh",
        ]
        if internal_ip and public_ip:
            cmd += ["--nat-info", f"{internal_ip}:{public_ip}"]
        cmd += secret_args

        _railway = _railway_tcp_info()
        domain = str(_railway.get("domain") or "")
        public_port = int(_railway.get("public_port") or 0)
        logger.info("[TG Proxy %s] Starting official MTProxy", self.inbound_id)
        logger.info("[TG Proxy %s] client listener: 0.0.0.0:%s", self.inbound_id, self.port)
        if domain and public_port:
            logger.info("[TG Proxy %s] Railway public endpoint: %s:%s", self.inbound_id, domain, public_port)
        logger.info("[TG Proxy %s] command: %s", self.inbound_id, " ".join(cmd[:-2]) + " <secrets>")

        self._process = await asyncio.create_subprocess_exec(
            *cmd,
            stdout=asyncio.subprocess.PIPE,
            stderr=asyncio.subprocess.STDOUT,
        )
        self._running = True
        self._stdout_task = asyncio.create_task(self._watch_output())
        await asyncio.sleep(0.8)
        if self._process and self._process.returncode is not None:
            rc = self._process.returncode
            self._process = None
            self._running = False
            raise RuntimeError(f"mtproto-proxy exited immediately with code {rc}")
        logger.info("[TG Proxy %s] MTProxy is listening on internal port %s", self.inbound_id, self.port)

    async def _watch_output(self):
        proc = self._process
        if not proc or not proc.stdout:
            return
        try:
            while True:
                line = await proc.stdout.readline()
                if not line:
                    break
                logger.info("[TG Proxy %s] %s", self.inbound_id, line.decode(errors="replace").rstrip())
        except asyncio.CancelledError:
            pass
        except Exception as exc:
            logger.debug("MTProxy log watcher stopped: %s", exc)

    async def stop(self):
        self._running = False
        proc = self._process
        self._process = None
        if self._stdout_task:
            self._stdout_task.cancel()
            self._stdout_task = None
        if not proc:
            return
        if proc.returncode is None:
            try:
                proc.send_signal(signal.SIGTERM)
                await asyncio.wait_for(proc.wait(), timeout=5)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass
                try:
                    await proc.wait()
                except Exception:
                    pass
        logger.info("[TG Proxy %s] stopped", self.inbound_id)

    async def restart(self):
        await self.stop()
        await self.start()


TGProxy = MTProtoProxyServer


@app.get("/")
async def root():
    return {"service": "Scorpion", "version": "11.0", "status": "active"}


@app.get("/healthz")
async def healthz():
    """Provider-neutral health check endpoint; never blocks on public-domain discovery."""
    return {
        "ok": True,
        "service": "SpiderPanel",
        "port": CONFIG.get("port", 8080),
        "public_domain_ready": bool(get_host()),
    }


@app.get("/api/runtime/public-endpoint")
async def runtime_public_endpoint(request: Request):
    """Expose discovery state so the UI/deployer can poll until a domain exists."""
    await _discover_public_endpoint(request)
    return get_public_endpoint()


# ── Public subscription endpoint (link/uuid) ────────────────────────────────

# Subscription-client / HTTP-library markers. Any of these appearing in the
# User-Agent means the request is almost certainly a VPN client (or a script)
# updating its subscription, never a person reading the page in a browser —
# even though many of these clients' underlying HTTP stack puts the word
# "Mozilla" in the User-Agent for CDN/compatibility reasons. Checking for
# "mozilla" alone (as before) misidentified those clients as browsers and
# served them the HTML page instead of the base64 config list, so their
# "update subscription" silently failed. This list is checked first and
# always wins over any browser-looking signal.
_SUB_CLIENT_UA_MARKERS = (
    "v2ray", "v2box", "nekoray", "nekobox", "neko-box", "clash", "mihomo",
    "sing-box", "singbox", "hiddify", "shadowrocket", "quantumult", "surge",
    "stash", "loon", "streisand", "happ", "flclash", "karing", "napsternetv",
    "pharos", "matsuri", "kitsunebi", "passflow", "furious", "outline",
    "sub-store", "substore", "subconverter", "husi", "amnezia", "throne",
    "liberty", "foxray", "v2rayn", "v2rayng", "xray", "qv2ray", "invizible",
    "wings", "okhttp", "python-requests", "python-urllib", "go-http-client",
    "node-fetch", "axios", "curl", "wget", "libcurl", "aiohttp", "java/",
    "dart", "winhttp", "lua-resty", "httpclient",
)


def _subscription_wants_html(request: Request) -> bool:
    """True only when this request looks like a real browser navigating to
    the page, so it should receive the human-readable sub.html page instead
    of the raw base64 subscription payload. Defaults to "raw" whenever it's
    unsure, since the link's main job is being fetched by VPN apps, not
    viewed — and apps mis-detected as browsers is exactly what breaks
    "update subscription" in the client."""
    ua = (request.headers.get("user-agent") or "").lower()
    accept = (request.headers.get("accept") or "").lower()

    if any(marker in ua for marker in _SUB_CLIENT_UA_MARKERS):
        return False

    # Real browsers doing a top-level navigation (typing/pasting the URL,
    # clicking a link) send this Fetch-Metadata header; virtually no HTTP
    # library or VPN client does, so it is a much stronger signal than
    # "mozilla" showing up somewhere in the User-Agent string.
    if (request.headers.get("sec-fetch-mode") or "").lower() == "navigate":
        return True

    looks_like_browser_engine = any(
        tok in ua for tok in (
            "chrome/", "crios/", "firefox/", "fxios/", "edg/", "edga/",
            "edgios/", "opr/", "samsungbrowser/",
        )
    ) or ("safari/" in ua and "version/" in ua)

    if looks_like_browser_engine and "text/html" in accept:
        return True

    return False


async def _find_user_by_config_uuid(config_uuid: str):
    async with USERS_LOCK:
        for uid, u in USERS.items():
            if str(u.get("config_uuid") or "") == config_uuid:
                user = dict(u)
                user["user_id"] = uid
                return uid, user
    return None, None


async def _build_subscription_data_by_uuid(config_uuid: str):
    """Build the public subscription data for a config UUID only.

    Username-based public subscription addressing is intentionally not supported.
    The UUID is the only public identifier for an individual subscription.
    """
    uid, user = await _find_user_by_config_uuid(config_uuid)
    if not user:
        async with LINKS_LOCK:
            link = dict(LINKS.get(config_uuid) or {})
        if link and is_link_allowed(link):
            host = SETTINGS.get("domain") or get_host()
            proto = link.get("protocol", DEFAULT_PROTOCOL)
            vless = generate_vless_link(
                config_uuid,
                host,
                remark=f"Spider-{link['label']}",
                protocol=proto,
            )

            # Raw links use the link's own timestamps and the panel-wide IP
            # limit. Include them in the public page data too, otherwise the
            # daily average, expiry header and connection-limit tile would
            # fall back to misleading defaults for this account type.
            created_at_ts = None
            created_at = link.get("created_at")
            if created_at:
                try:
                    created_at_ts = int(datetime.fromisoformat(str(created_at)).timestamp())
                except (TypeError, ValueError, OverflowError):
                    pass

            expires_at = link.get("expires_at")
            expire_at_ts = None
            expire_days = None
            if expires_at:
                try:
                    exp = datetime.fromisoformat(str(expires_at))
                    now = datetime.now(exp.tzinfo) if exp.tzinfo else datetime.now()
                    expire_at_ts = int(exp.timestamp())
                    expire_days = max(0, (exp - now).days)
                except (TypeError, ValueError, OverflowError):
                    pass

            return {
                "username": link.get("label", config_uuid),
                "config_uuid": config_uuid,
                "configs": [vless],
                "config": vless,
                "status": "active",
                "is_active": True,
                "traffic_used_bytes": int(link.get("used_bytes", 0) or 0),
                "traffic_limit_bytes": int(link.get("limit_bytes", 0) or 0),
                "traffic_used_fmt": fmt_bytes(int(link.get("used_bytes", 0) or 0)),
                "traffic_limit_fmt": "∞" if not link.get("limit_bytes", 0) else fmt_bytes(int(link.get("limit_bytes", 0) or 0)),
                "created_at": created_at,
                "created_at_ts": created_at_ts,
                "expire_at": expires_at,
                "expire_at_ts": expire_at_ts,
                "expire_days": expire_days,
                "max_ip_per_user": int(SETTINGS.get("max_ip_per_user", 3) if SETTINGS.get("max_ip_per_user") is not None else 3),
                "used_ips": len(USER_IP_MAP.get(f"link:{config_uuid}", set())),
                "inbound_ids": [],
                "path": "",
                "sni": "",
                "protocol": proto,
            }
        raise HTTPException(status_code=404, detail="subscription not found")

    if _user_uses_worker_inbound(user):
        user = await _worker_pull_user(uid, user)
        async with USERS_LOCK:
            if uid in USERS:
                USERS[uid].update(user)

    auto_check_user_expiry(user)

    expire_days = None
    expire_at_ts = None
    if user.get("expire_at"):
        try:
            exp = datetime.fromisoformat(str(user["expire_at"]))
            now = datetime.now(exp.tzinfo) if exp.tzinfo else datetime.now()
            expire_at_ts = int(exp.timestamp())
            expire_days = max(0, (exp - now).days)
        except (TypeError, ValueError, OverflowError):
            pass

    created_at_ts = None
    if user.get("created_at"):
        try:
            created_at_ts = int(datetime.fromisoformat(user["created_at"]).timestamp())
        except Exception:
            pass

    status = str(user.get("status") or "active").lower()
    if status == "inactive":
        status = "disabled"
    if status not in ("active", "disabled", "expired"):
        status = "active"
    if status == "active":
        # Derive expiry/quota here instead of trusting the stored flag: a user
        # whose date has passed or whose volume is used up must never be shown
        # (or served) as active just because status still says "active".
        _exp = user.get("expire_at")
        if _exp:
            try:
                _exp_dt = datetime.fromisoformat(str(_exp))
                _now_dt = datetime.now(_exp_dt.tzinfo) if _exp_dt.tzinfo else datetime.now()
                if _now_dt > _exp_dt:
                    status = "expired"
                    user["status"] = "expired"
            except (TypeError, ValueError, OverflowError):
                pass
        if status == "active":
            _lb = user.get("traffic_limit_bytes", 0)
            if _lb > 0 and user.get("traffic_used_bytes", 0) >= _lb:
                status = "expired"
    is_active = status == "active"

    used = user.get("traffic_used_bytes", 0)
    limit = user.get("traffic_limit_bytes", 0)
    traffic_pct = round(used / max(limit, 1) * 100, 1) if limit > 0 else 0

    configs = []
    inbound_ids = user.get("inbound_ids") or []
    stored_path_user = (user.get("path") or "").strip()

    for iid_ in inbound_ids:
        ib = INBOUNDS.get(iid_)
        try:
            if is_node_control_inbound(iid_, ib):
                continue
            p_ = (ib.get("protocol") if ib else "").lower()
            sec_ = (ib.get("security") if ib else "").lower()
            if ib and (p_ == "reality" or sec_ == "reality"):
                if not str(ib.get("external_domain") or "").strip() or not str(ib.get("external_port") or "").strip():
                    continue
            if ib and p_ == "worker":
                configs.extend(_worker_configs(uid, user, ib, stored_path_user, f"Spider-{user.get('username', uid)}"))
            else:
                cfg = generate_user_config(uid, user, iid_)
                if cfg:
                    configs.append(cfg)
        except Exception as exc:
            logger.warning(
                "subscription config generation failed user=%s inbound=%s: %s",
                user.get("username", uid), iid_, exc,
            )

    # Node is a management selector; its public configs come from the exact
    # existing `پیش‌فرض TLS + WS` inbound on each selected remote panel.
    configs.extend(node_subscription_configs(user))

    # TM is a management selector too, but a chain can have more than one front
    # door: every entry server and every Set server gets its own config, all on
    # the same user UUID, so a dead entry does not take the subscription with it.
    try:
        configs.extend(_tm_subscription_configs(user, inbound_ids))
    except Exception as exc:
        logger.warning("TM subscription configs failed user=%s: %s", user.get("username", uid), exc)

    if not configs:
        fallback_iid = find_default_tls_ws_inbound_id()
        selected = set(inbound_ids)
        if not fallback_iid or fallback_iid not in selected:
            fallback_iid = next((iid for iid in inbound_ids if not is_node_control_inbound(iid)), None)
        if fallback_iid:
            fallback_config = generate_user_config(uid, user, fallback_iid)
            if fallback_config:
                configs = [fallback_config]

    custom_cfgs = generate_custom_ip_configs(uid, user)
    all_custom = custom_cfgs.get("railway", []) + custom_cfgs.get("cf", [])
    if all_custom:
        configs.extend(all_custom)

    if not configs:
        raise HTTPException(status_code=404, detail="no configs found")

    status_config = generate_status_config(user, configs)
    all_configs = [status_config] + configs if status_config else configs

    config = None
    for c in all_configs[1:]:
        if c and ("type=ws" in c or "type=xhttp" in c):
            config = c
            break
    if not config and len(all_configs) > 1:
        config = all_configs[1]
    elif not config and all_configs:
        config = all_configs[0]

    return {
        "username": user.get("username"),
        "config_uuid": user.get("config_uuid", config_uuid),
        "protocol": user.get("protocol", "vless"),
        "custom_ip_type": user.get("custom_ip_type", ""),
        "custom_ip_count": len(all_custom),
        "custom_configs": all_custom,
        "custom_railway_configs": custom_cfgs.get("railway", []),
        "custom_cf_configs": custom_cfgs.get("cf", []),
        "traffic_used_bytes": used,
        "traffic_used_fmt": fmt_bytes(used),
        "traffic_limit_bytes": limit,
        "traffic_limit_fmt": "∞" if limit == 0 else fmt_bytes(limit),
        "traffic_percent": traffic_pct,
        "expire_days": expire_days,
        "expire_at": user.get("expire_at"),
        "expire_at_ts": expire_at_ts,
        "created_at": user.get("created_at"),
        "created_at_ts": created_at_ts,
        "status": status,
        "is_active": is_active,
        "vless_link": config,
        "config": config,
        "configs": all_configs,
        "worker_configs": list(user.get("worker_configs") or []),
        "worker_countries": [],
        "inbound_ids": inbound_ids,
        "sni": user.get("sni", ""),
        "path": user.get("path", ""),
        "transport_type": user.get("transport_type", "ws"),
        "concurrent_connections": user.get("concurrent_connections", 0),
        "server": user.get("server", ""),
        "proxy_ips": user.get("proxy_ips", []),
        "proxy_country": "",
        "proxy_countries": [],
        "proxy_ip_enabled": user.get("proxy_ip_enabled", False),
        "max_ip_per_user": int(user.get("concurrent_connections") if user.get("concurrent_connections") is not None else 0),
        "used_ips": len(USER_IP_MAP.get(uid, set())),
    }


@app.get("/link/{uuid}")
async def link_page(uuid: str, request: Request):
    """Single public subscription URL.

    Browser requests receive the graphical subscription page. Non-browser
    subscription clients receive the base64-encoded subscription payload.
    The public identifier is UUID-only; username URLs are not supported.
    """
    data = await _build_subscription_data_by_uuid(uuid)

    if _subscription_wants_html(request):
        return FileResponse(_os.path.join(_STATIC_DIR, "sub.html"))

    content = base64.b64encode("\n".join(data["configs"]).encode()).decode()
    username = data.get("username") or uuid
    limit = int(data.get("traffic_limit_bytes") or 0)
    used = int(data.get("traffic_used_bytes") or 0)
    headers = {
        "profile-title": quote(username),
        "profile-update-interval": "12",
        # Standard subscription-userinfo header: lets clients (v2rayNG, Clash,
        # Hiddify, …) show the real used/total/expiry straight from the
        # panel's own numbers instead of guessing.
        "subscription-userinfo": (
            f"upload=0; download={used}; total={limit}"
            + (f"; expire={data['expire_at_ts']}" if data.get("expire_at_ts") else "")
        ),
        "content-disposition": f"attachment; filename={quote(username)}",
    }
    return Response(content=content, media_type="text/plain; charset=utf-8", headers=headers)


@app.get("/sub-all")
async def subscription_all(_=Depends(require_auth)):
    import base64
    host = SETTINGS.get("domain") or get_host()
    async with LINKS_LOCK:
        lines = [
            generate_vless_link(uid, host, remark=f"Spider-{d['label']}", protocol=d.get("protocol", DEFAULT_PROTOCOL))
            for uid, d in LINKS.items()
            if is_link_allowed(d)
        ]
    content = base64.b64encode("\n".join(lines).encode()).decode()
    return Response(content=content, media_type="text/plain")

# ══════════════════════════════════════════════════════════════════════════════
# SUB GROUP endpoints
# ══════════════════════════════════════════════════════════════════════════════

@app.post("/api/subs")
async def create_sub(request: Request, _=Depends(require_auth)):
    body = await request.json()
    name = (body.get("name") or "گروه جدید").strip()[:60]
    desc = (body.get("desc") or body.get("description") or "").strip()[:200]
    password = (body.get("password") or "").strip()
    sub_id = generate_uuid()
    uuid_key = secrets.token_urlsafe(16)
    async with SUBS_LOCK:
        SUBS[sub_id] = {
            "name": name,
            "desc": desc,
            "password_hash": hash_password(password) if password else None,
            "uuid_key": uuid_key,
            "created_at": datetime.now().isoformat(),
            "link_ids": [],
        }
    asyncio.create_task(save_state())
    log_activity("sub", f"گروه «{name}» ساخته شد", "ok")
    host = SETTINGS.get("domain") or get_host()
    return {
        "sub_id": sub_id,
        **SUBS[sub_id],
        "public_url": f"https://{host}/p/{uuid_key}",
        "sub_url": f"https://{host}/sub-group/{uuid_key}",
    }

@app.get("/api/subs")
async def list_subs(_=Depends(require_auth)):
    host = SETTINGS.get("domain") or get_host()
    async with SUBS_LOCK:
        snap_subs = dict(SUBS)
    async with LINKS_LOCK:
        snap_links = dict(LINKS)
    result = []
    for sid, s in snap_subs.items():
        link_ids = s.get("link_ids", [])
        active_count = sum(1 for lid in link_ids if is_link_allowed(snap_links.get(lid)))
        total_used = sum(snap_links[lid].get("used_bytes", 0) for lid in link_ids if lid in snap_links)
        result.append({
            "sub_id": sid,
            **s,
            "password_hash": None,
            "has_password": s.get("password_hash") is not None,
            "links_count": len(link_ids),
            "active_count": active_count,
            "total_used_bytes": total_used,
            "total_used_fmt": fmt_bytes(total_used),
            "public_url": f"https://{host}/p/{s['uuid_key']}",
            "sub_url": f"https://{host}/sub-group/{s['uuid_key']}",
        })
    result.sort(key=lambda x: x["created_at"], reverse=True)
    return {"subs": result}

@app.patch("/api/subs/{sub_id}")
async def update_sub(sub_id: str, request: Request, _=Depends(require_auth)):
    body = await request.json()
    async with SUBS_LOCK:
        if sub_id not in SUBS:
            raise HTTPException(status_code=404, detail="sub not found")
        s = SUBS[sub_id]
        if "name" in body:
            s["name"] = str(body["name"])[:60]
        if "desc" in body:
            s["desc"] = str(body["desc"])[:200]
        if "password" in body:
            pw = str(body["password"]).strip()
            s["password_hash"] = hash_password(pw) if pw else None
        if "link_ids" in body:
            s["link_ids"] = list(body["link_ids"])
    asyncio.create_task(save_state())
    return {"ok": True}

@app.delete("/api/subs/{sub_id}")
async def delete_sub(sub_id: str, _=Depends(require_auth)):
    async with SUBS_LOCK:
        if sub_id not in SUBS:
            raise HTTPException(status_code=404, detail="sub not found")
        name = SUBS[sub_id].get("name", sub_id)
        del SUBS[sub_id]
    async with LINKS_LOCK:
        for link in LINKS.values():
            if link.get("sub_id") == sub_id:
                link["sub_id"] = None
    asyncio.create_task(save_state())
    log_activity("sub", f"گروه «{name}» حذف شد", "warn")
    return {"ok": True, "deleted": sub_id}

@app.post("/api/subs/{sub_id}/links")
async def assign_link_to_sub(sub_id: str, request: Request, _=Depends(require_auth)):
    body = await request.json()
    link_id = str(body.get("link_id", ""))
    action = str(body.get("action", "add"))
    async with SUBS_LOCK:
        if sub_id not in SUBS:
            raise HTTPException(status_code=404, detail="sub not found")
        s = SUBS[sub_id]
        ids = s.setdefault("link_ids", [])
        if action == "add":
            if link_id not in ids:
                ids.append(link_id)
        else:
            if link_id in ids:
                ids.remove(link_id)
    async with LINKS_LOCK:
        if link_id in LINKS:
            LINKS[link_id]["sub_id"] = sub_id if action == "add" else None
    asyncio.create_task(save_state())
    return {"ok": True}

# ── Public sub-group subscription file ───────────────────────────────────────
@app.get("/sub-group/{uuid_key}")
async def sub_group_subscription(uuid_key: str, request: Request):
    import base64
    async with SUBS_LOCK:
        sub = next((s for s in SUBS.values() if s.get("uuid_key") == uuid_key), None)
    if not sub:
        raise HTTPException(status_code=404, detail="not found")

    if sub.get("password_hash"):
        pw = request.query_params.get("pw", "")
        if hash_password(pw) != sub["password_hash"]:
            raise HTTPException(status_code=403, detail="wrong password")

    host = SETTINGS.get("domain") or get_host()
    link_ids = sub.get("link_ids", [])
    async with LINKS_LOCK:
        lines = []
        for lid in link_ids:
            link = LINKS.get(lid)
            if link and is_link_allowed(link):
                lines.append(generate_vless_link(lid, host, remark=f"Spider-{link['label']}", protocol=link.get("protocol", DEFAULT_PROTOCOL)))

    content = base64.b64encode("\n".join(lines).encode()).decode()
    return Response(
        content=content,
        media_type="text/plain",
        headers={
            "profile-title": quote(sub["name"]),
            "profile-update-interval": "12",
        }
    )

# ── Auth endpoints ────────────────────────────────────────────────────────────
@app.post("/api/login")
async def api_login(request: Request):
    body = await request.json()
    ip = client_ip(request)
    if hash_password(str(body.get("password", ""))) != AUTH["password_hash"]:
        log_activity("auth", f"تلاش ورود ناموفق از {ip}", "err")
        raise HTTPException(status_code=401, detail="رمز عبور اشتباه است")
    token = await create_session()
    log_activity("auth", f"ورود موفق به پنل از {ip}", "ok")
    resp = JSONResponse({"ok": True})
    resp.set_cookie(SESSION_COOKIE, token, max_age=SESSION_TTL, httponly=True, samesite="lax", path="/")
    return resp

@app.post("/api/logout")
async def api_logout(request: Request):
    ip = client_ip(request)
    await destroy_session(request.cookies.get(SESSION_COOKIE))
    log_activity("auth", f"خروج از پنل از {ip}", "info")
    resp = JSONResponse({"ok": True})
    resp.delete_cookie(SESSION_COOKIE, path="/")
    return resp

async def _get_external_ip() -> str:
    """Fetch server's external/public IP address."""
    try:
        import urllib.request
        import socket
        # Try to get external IP from public service
        try:
            with urllib.request.urlopen("https://api.ipify.org", timeout=5) as r:
                return r.read().decode().strip()
        except:
            pass
        # Fallback to socket
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            s.connect(("8.8.8.8", 80))
            return s.getsockname()[0]
        finally:
            s.close()
    except:
        return ""

async def _build_server_info(refresh: bool = True) -> dict:
    """Return the canonical panel identity used by Settings and remote Nodes."""
    async with SETTINGS_LOCK:
        stored_ip = str(SETTINGS.get("server_ip") or "").strip()
        stored_country = str(SETTINGS.get("country") or "").strip()
        stored_code = str(SETTINGS.get("country_code") or "").strip().upper()
        stored_flag = str(SETTINGS.get("country_flag") or "").strip()
        detected_at = str(SETTINGS.get("server_info_detected_at") or "").strip()
        panel_key = _get_panel_api_key_sync()
    ip = stored_ip
    country = stored_country
    country_code = stored_code
    flag = stored_flag or ("🌐" if not stored_code else _code_to_flag(stored_code))
    if refresh or not ip or not country_code:
        try:
            detected_ip = await _get_external_ip()
            if detected_ip:
                ip = detected_ip
            ident = await _node_identity(ip or (SETTINGS.get("domain") or get_host()))
            if ident.get("ip"):
                ip = ident.get("ip")
            country_code = str(ident.get("country_code") or country_code or "").upper()
            country = str(ident.get("country_name") or country or "")
            flag = str(ident.get("flag") or flag or "🌐")
        except Exception:
            pass
    if not flag and country_code:
        flag = _code_to_flag(country_code)
    detected_at = datetime.now().isoformat()
    host = _safe_host(SETTINGS.get("domain"), get_host())
    default_iid = find_default_tls_ws_inbound_id()
    default_ib = dict(INBOUNDS.get(default_iid, {})) if default_iid else {}
    async with USERS_LOCK:
        users_count = len(USERS)
    async with SETTINGS_LOCK:
        SETTINGS["server_ip"] = ip
        SETTINGS["country"] = country
        SETTINGS["country_code"] = country_code
        SETTINGS["country_flag"] = flag or "🌐"
        SETTINGS["server_info_detected_at"] = detected_at
        SETTINGS["panel_api_key"] = panel_key
        SETTINGS["security_token"] = panel_key
    return {
        "public_ip": ip,
        "country": country,
        "country_code": country_code,
        "country_flag": flag or "🌐",
        "detected_at": detected_at,
        "host": host,
        "users": users_count,
        "default_tls_ws": {
            "id": default_iid or "",
            "name": default_ib.get("name", ""),
            "domain": default_ib.get("external_domain") or default_ib.get("domain") or host,
            "port": default_ib.get("port") or 443,
            "external_port": default_ib.get("external_port") or 443,
            "network": default_ib.get("network", "ws"),
            "security": default_ib.get("security", "tls"),
            "path": str((default_ib.get("ws_settings") or {}).get("path") or "/ws/{uuid}"),
            "fingerprint": default_ib.get("fingerprint") or "chrome",
            "sni": default_ib.get("sni") or default_ib.get("domain") or host,
        },
    }


@app.get("/api/server-info")
async def server_info(_=Depends(require_replication_auth)):
    info = await _build_server_info(refresh=True)
    return info


@app.get("/api/panel-api-key")
async def get_panel_api_key(_=Depends(require_auth)):
    async with SETTINGS_LOCK:
        key = _get_panel_api_key_sync()
    return {"ok": True, "api_key": key, "prefix": "spdr_"}


@app.post("/api/panel-api-key/regenerate")
async def regenerate_panel_api_key(_=Depends(require_auth)):
    new_key = "spdr_" + secrets.token_urlsafe(24)
    async with SETTINGS_LOCK:
        SETTINGS["panel_api_key"] = new_key
        SETTINGS["security_token"] = new_key
        SETTINGS["panel_api_key_rotated_at"] = datetime.now().isoformat()
    await save_state()
    log_activity("auth", "SpiderPanel API Key regenerated", "warn")
    return {"ok": True, "api_key": new_key, "prefix": "spdr_", "rotated_at": SETTINGS.get("panel_api_key_rotated_at")}


@app.post("/api/panel-api-key/verify")
async def verify_panel_api_key(request: Request, _=Depends(require_auth)):
    body = await request.json()
    candidate = str(body.get("api_key") or "").strip()
    async with SETTINGS_LOCK:
        expected = _get_panel_api_key_sync()
    return {"ok": bool(candidate and secrets.compare_digest(candidate, expected)), "valid": bool(candidate and secrets.compare_digest(candidate, expected))}


@app.get("/api/me")
async def api_me(request: Request):
    """Return browser authentication and non-secret server identity."""
    auth = await is_valid_session(request.cookies.get(SESSION_COOKIE))
    info = await _build_server_info(refresh=auth)
    async with SETTINGS_LOCK:
        key = _get_panel_api_key_sync()
    return {"authenticated": auth, **info, "api_key": key}


@app.patch("/api/me")
async def update_api_key(request: Request, token=Depends(require_auth)):
    body = await request.json()
    new_key = _normalize_node_key(body.get("api_key") or "")
    if not new_key or not new_key.startswith("spdr_") or len(new_key) < 12:
        raise HTTPException(status_code=400, detail="API key must use the spdr_ prefix")
    async with SETTINGS_LOCK:
        SETTINGS["panel_api_key"] = new_key
        SETTINGS["security_token"] = new_key
        SETTINGS["panel_api_key_rotated_at"] = datetime.now().isoformat()
    await save_state()
    log_activity("auth", "API key updated", "warn")
    return {"ok": True, "api_key": new_key}


@app.post("/api/me/generate-key")
async def generate_api_key(_=Depends(require_auth)):
    # Legacy alias used by older UI builds.
    return await regenerate_panel_api_key()

@app.post("/api/change-password")
async def api_change_password(request: Request, token=Depends(require_auth)):
    body = await request.json()
    if hash_password(str(body.get("current_password", ""))) != AUTH["password_hash"]:
        raise HTTPException(status_code=400, detail="رمز فعلی اشتباه است")
    new = str(body.get("new_password", ""))
    if len(new) < 4:
        raise HTTPException(status_code=400, detail="رمز جدید باید حداقل ۴ کاراکتر باشد")
    AUTH["password_hash"] = hash_password(new)
    async with SESSIONS_LOCK:
        SESSIONS.clear()
        SESSIONS[token] = time.time() + SESSION_TTL
    await save_state()
    log_activity("auth", "رمز عبور پنل تغییر کرد", "ok")
    return {"ok": True}

# ── Stats ─────────────────────────────────────────────────────────────────────
@app.get("/stats")
async def get_stats(_=Depends(require_auth)):
    async with LINKS_LOCK:
        snap = dict(LINKS)
    async with USERS_LOCK:
        snap_users = dict(USERS)
    async with SUBS_LOCK:
        snap_subs = dict(SUBS)

    # Auto-check user expiry
    for user in snap_users.values():
        auto_check_user_expiry(user)

    # Count active users
    active_users = sum(1 for u in snap_users.values() if u.get("status") == "active")
    total_users = len(snap_users)

    # Traffic across all links
    total_bytes = stats["total_bytes"]
    traffic_usage_gb = round(total_bytes / (1024 ** 3), 3)

    # Connection-based health simulation
    conn_count = len(connections)
    if conn_count > 400:
        server_status = "down"
    elif conn_count > 200:
        server_status = "degraded"
    else:
        server_status = "healthy"

    # Simulated system metrics
    cpu_percent = round(min(conn_count * 0.3 + 5, 95), 1)
    ram_percent = round(min(45 + (total_users * 0.5) + (conn_count * 0.1), 95), 1)
    disk_percent = round(min(25 + (len(snap) * 0.02) + (total_users * 0.1), 90), 1)
    uptime_secs = max(time.time() - stats["start_time"], 1)
    network_mbps = round(total_bytes / uptime_secs * 8 / 1000000, 2)

    return {
        "active_connections": len(connections),
        "traffic_usage_gb": traffic_usage_gb,
        "total_traffic_mb": round(stats["total_bytes"] / (1024 ** 2), 2),
        "total_requests": stats["total_requests"],
        "total_errors": stats["total_errors"],
        "uptime": uptime(),
        "timestamp": datetime.now().isoformat(),
        "hourly": dict(hourly_traffic),
        "recent_errors": list(error_logs)[-10:],
        "links_count": len(snap),
        "active_links": sum(1 for l in snap.values() if is_link_allowed(l)),
        "expired_links": sum(1 for l in snap.values() if is_link_expired(l)),
        "subs_count": len(SUBS),
        # Enhanced stats
        "active_users": active_users,
        "total_configs": len(snap),
        "total_users": total_users,
        "server_status": server_status,
        "cpu_percent": cpu_percent,
        "ram_percent": ram_percent,
        "disk_percent": disk_percent,
        "network_mbps": network_mbps,
        "recent_activity": list(activity_logs)[-10:],
    }

# ── Activity Logs ─────────────────────────────────────────────────────────────
@app.get("/api/activity")
async def get_activity(_=Depends(require_auth)):
    return {"logs": list(activity_logs)[-50:]}

@app.get("/api/logs")
async def get_panel_logs(request: Request, _=Depends(require_auth)):
    """Everything the panel logged: connections, logins/logouts, CRUD, errors.

    Supports ?kind= ?level= ?q= (text search) ?since= (ISO timestamp) ?limit=
    and returns newest-first entries so the Advanced tab can render a live log box.
    """
    qp = request.query_params
    kind = (qp.get("kind") or "").strip().lower()
    level = (qp.get("level") or "").strip().lower()
    q = (qp.get("q") or "").strip().lower()
    since = (qp.get("since") or "").strip()
    try:
        limit = int(qp.get("limit") or 50)
    except Exception:
        limit = 50
    limit = max(1, min(50, limit))

    merged: list[dict] = []
    for e in activity_logs:
        merged.append({
            "kind": str(e.get("kind") or "system"),
            "level": str(e.get("level") or "info"),
            "message": str(e.get("message") or ""),
            "time": str(e.get("time") or ""),
        })
    for e in error_logs:
        msg = str(e.get("error") or e.get("message") or "")
        if e.get("url"):
            msg = f"{msg} — {e.get('url')}"
        merged.append({
            "kind": "error", "level": "err", "message": msg,
            "time": str(e.get("time") or ""),
        })

    out = []
    for e in merged:
        if kind and e["kind"] != kind:
            continue
        if level and e["level"] != level:
            continue
        if since and e["time"] and e["time"] <= since:
            continue
        if q and q not in e["message"].lower() and q not in e["kind"].lower():
            continue
        out.append(e)
    # ISO timestamps sort correctly as strings; newest first.
    out.sort(key=lambda x: x["time"], reverse=True)
    total = len(out)
    out = out[:limit]

    kinds = sorted({str(e.get("kind") or "system") for e in merged})
    return {
        "ok": True,
        "logs": out,
        "total": total,
        "kinds": kinds,
        "counts": {
            "total": len(merged),
            "errors": sum(1 for e in merged if e["level"] in ("err", "error")),
            "connections": sum(1 for e in merged if e["kind"] == "connection"),
            "auth": sum(1 for e in merged if e["kind"] == "auth"),
        },
    }

# ── Notifications (GitHub notif/*.txt) ────────────────────────────────────────
# Announcements live as plain .txt files in a GitHub repository folder:
#
#     title: One line subject
#     text:  Body of the announcement. It may span several lines.
#     date:  2026-10-06 18:30            (optional)
#
# The subject and the body are picked up from those keys; the date/time shown at
# the end of the announcement comes from "date" when present, otherwise from the
# last commit that touched the file, so an announcement always carries a date.
NOTIF_REPO = os.environ.get("NOTIF_REPO", "")
NOTIF_PATH = (os.environ.get("NOTIF_PATH", "notif") or "notif").strip().strip("/")
NOTIF_REF = os.environ.get("NOTIF_REF", "main")
# Unauthenticated GitHub allows only 60 API calls/hour per IP, and one refresh
# costs 1 listing call plus one commit call per undated file. A short TTL burned
# that budget in minutes and surfaced "HTTP 403" in the tab, so the list is
# refreshed rarely and failures are backed off separately.
NOTIF_TTL = float(os.environ.get("NOTIF_TTL", "600"))
NOTIF_ERR_TTL = float(os.environ.get("NOTIF_ERR_TTL", "1800"))
NOTIF_MIN_REFRESH = float(os.environ.get("NOTIF_MIN_REFRESH", "20"))
# Cap the per-file commit lookups so a folder full of announcements can never
# eat the whole rate-limit budget on its own.
NOTIF_MAX_COMMIT_LOOKUPS = int(os.environ.get("NOTIF_MAX_COMMIT_LOOKUPS", "5"))

# Key names are matched case-insensitively; Persian aliases keep hand-written
# files readable for anyone editing them from Iran.
_NOTIF_TITLE_KEYS = {"title", "subject", "heading", "عنوان"}
_NOTIF_TEXT_KEYS = {"text", "body", "content", "message", "متن"}
_NOTIF_DATE_KEYS = {"date", "time", "datetime", "تاریخ", "زمان"}
_NOTIF_KEY_RE = re.compile(
    r"^\s*(title|subject|heading|text|body|content|message|date|time|datetime|"
    r"عنوان|متن|تاریخ|زمان)\s*[:：]\s*(.*)$",
    re.IGNORECASE,
)

_NOTIF_LOCK = asyncio.Lock()
_NOTIF_CACHE: dict = {"at": 0.0, "payload": None}
# blob sha -> (ISO commit date or None, when it was last tried)
_NOTIF_COMMIT_DATES: dict[str, tuple] = {}
_NOTIF_COMMIT_RETRY = 600.0


# ── Live connections (with IP) ────────────────────────────────────────────────
@app.get("/api/connections")
async def get_connections(_=Depends(require_auth)):
    """
    خروجی این endpoint حالا بر اساس IP گروه‌بندی شده:
    هر آی‌پی فقط یک آیتم نمایش داده می‌شود، با جمع بایت‌های تمام سشن‌های
    باز روی همان آی‌پی و تعداد سشن‌های فعال آن آی‌پی.
    raw_count همچنان تعداد واقعی اتصالات باز (سشن‌های خام، مثلاً ۴۰ تا
    اتصال هم‌زمان یک موبایل) را برمی‌گرداند.
    """
    async with LINKS_LOCK:
        snap = dict(LINKS)

    grouped: dict[str, dict] = {}
    for conn_id, c in connections.items():
        ip = c.get("ip", "نامشخص")
        link = snap.get(c.get("uuid"))
        label = link.get("label") if link else "نامشخص"
        g = grouped.get(ip)
        if g is None:
            g = {
                "ip": ip,
                "sessions": 0,
                "bytes": 0,
                "labels": set(),
                "transports": set(),
                "first_connected_at": c.get("connected_at"),
                "last_connected_at": c.get("connected_at"),
            }
            grouped[ip] = g
        g["sessions"] += 1
        g["bytes"] += c.get("bytes", 0)
        g["labels"].add(label)
        g["transports"].add(c.get("transport", "vless-ws"))
        ca = c.get("connected_at")
        if ca:
            if not g["first_connected_at"] or ca < g["first_connected_at"]:
                g["first_connected_at"] = ca
            if not g["last_connected_at"] or ca > g["last_connected_at"]:
                g["last_connected_at"] = ca

    result = []
    for ip, g in grouped.items():
        result.append({
            "ip": ip,
            "sessions": g["sessions"],
            "labels": sorted(g["labels"]),
            "label": " · ".join(sorted(g["labels"])) if g["labels"] else "نامشخص",
            "transports": sorted(g["transports"]),
            "bytes": g["bytes"],
            "bytes_fmt": fmt_bytes(g["bytes"]),
            "connected_at": g["first_connected_at"],
            "last_connected_at": g["last_connected_at"],
        })
    result.sort(key=lambda x: x.get("last_connected_at") or "", reverse=True)

    return {
        "connections": result,
        "count": len(result),          # تعداد آی‌پی‌های یکتا
        "raw_count": len(connections), # تعداد کل اتصالات باز (بدون گروه‌بندی)
    }

# ── Link Management ───────────────────────────────────────────────────────────
@app.post("/api/links")
async def create_link(request: Request, _=Depends(require_auth)):
    body = await request.json()
    label = (body.get("label") or "لینک جدید").strip()[:60]
    lv = float(body.get("limit_value") or 0)
    lu = body.get("limit_unit") or "GB"
    limit_bytes = 0 if lv <= 0 else parse_size_to_bytes(lv, lu)
    exp_days = int(body.get("expires_days") or 0)
    expires_at = (datetime.now() + timedelta(days=exp_days)).isoformat() if exp_days > 0 else None
    note = (body.get("note") or "").strip()[:200]
    sub_id = body.get("sub_id") or None
    protocol = body.get("protocol") or DEFAULT_PROTOCOL
    if protocol not in PROTOCOLS:
        protocol = DEFAULT_PROTOCOL

    uid = generate_uuid()
    async with LINKS_LOCK:
        LINKS[uid] = {
            "label": label,
            "limit_bytes": limit_bytes,
            "used_bytes": 0,
            "created_at": datetime.now().isoformat(),
            "active": True,
            "expires_at": expires_at,
            "note": note,
            "is_default": False,
            "sub_id": sub_id,
            "protocol": protocol,
        }

    if sub_id:
        async with SUBS_LOCK:
            if sub_id in SUBS:
                ids = SUBS[sub_id].setdefault("link_ids", [])
                if uid not in ids:
                    ids.append(uid)

    asyncio.create_task(save_state())
    log_activity("link", f"کانفیگ «{label}» ساخته شد", "ok")
    host = SETTINGS.get("domain") or get_host()
    return {
        "uuid": uid,
        **LINKS[uid],
        "expired": False,
        "vless_link": generate_vless_link(uid, host, remark=f"Spider-{label}", protocol=protocol),
        "sub_url": f"https://{host}/link/{uid}",
    }

@app.get("/api/links")
async def list_links(_=Depends(require_auth)):
    host = SETTINGS.get("domain") or get_host()
    async with LINKS_LOCK:
        snap = dict(LINKS)
    result = []
    for uid, d in snap.items():
        proto = d.get("protocol", DEFAULT_PROTOCOL)
        result.append({
            "uuid": uid,
            **d,
            "protocol": proto,
            "expired": is_link_expired(d),
            "vless_link": generate_vless_link(uid, host, remark=f"Spider-{d['label']}", protocol=proto),
            "sub_url": f"https://{host}/link/{uid}",
        })
    result.sort(key=lambda x: x["created_at"], reverse=True)
    return {"links": result}

@app.patch("/api/links/{uid}")
async def update_link(uid: str, request: Request, _=Depends(require_auth)):
    body = await request.json()
    async with LINKS_LOCK:
        if uid not in LINKS:
            raise HTTPException(status_code=404, detail="link not found")
        link = LINKS[uid]
        old_sub = link.get("sub_id")
        label = link.get("label")
        if "active" in body:
            link["active"] = bool(body["active"])
            log_activity("link", f"کانفیگ «{label}» {'فعال' if link['active'] else 'غیرفعال'} شد", "ok" if link["active"] else "warn")
        if "label" in body:
            link["label"] = str(body["label"])[:60]
        if "note" in body:
            link["note"] = str(body["note"])[:200]
        if "reset_usage" in body and body["reset_usage"]:
            link["used_bytes"] = 0
            log_activity("link", f"مصرف کانفیگ «{label}» ریست شد", "info")
        if "limit_value" in body:
            lv = float(body.get("limit_value") or 0)
            lu = body.get("limit_unit") or "GB"
            link["limit_bytes"] = 0 if lv <= 0 else parse_size_to_bytes(lv, lu)
        if "expires_days" in body:
            ed = int(body["expires_days"] or 0)
            link["expires_at"] = (datetime.now() + timedelta(days=ed)).isoformat() if ed > 0 else None
        if any(k in body for k in ("label", "note", "limit_value", "expires_days")):
            log_activity("link", f"کانفیگ «{link['label']}» ویرایش شد", "info")
        new_sub = body.get("sub_id", "UNCHANGED")
        if new_sub != "UNCHANGED":
            link["sub_id"] = new_sub or None

    if new_sub != "UNCHANGED":
        async with SUBS_LOCK:
            if old_sub and old_sub in SUBS:
                ids = SUBS[old_sub].get("link_ids", [])
                if uid in ids:
                    ids.remove(uid)
            if new_sub and new_sub in SUBS:
                ids = SUBS[new_sub].setdefault("link_ids", [])
                if uid not in ids:
                    ids.append(uid)

    asyncio.create_task(save_state())
    return {"ok": True}

@app.delete("/api/links/{uid}")
async def delete_link(uid: str, _=Depends(require_auth)):
    async with LINKS_LOCK:
        if uid not in LINKS:
            raise HTTPException(status_code=404, detail="link not found")
        label = LINKS[uid].get("label", uid)
        sub_id = LINKS[uid].get("sub_id")
        del LINKS[uid]
    if sub_id:
        async with SUBS_LOCK:
            if sub_id in SUBS:
                ids = SUBS[sub_id].get("link_ids", [])
                if uid in ids:
                    ids.remove(uid)
    asyncio.create_task(save_state())
    log_activity("link", f"کانفیگ «{label}» حذف شد", "err")
    return {"ok": True, "deleted": uid}


# WebSocket relay path used by Vercel TLS+WS configs. The UUID is still the
# managed link ID; validation/accounting happens in the shared tunnel handler.
@app.websocket("/ws/vl/{uuid}")
async def ws_vl_uuid_handler(ws: WebSocket, uuid: str):
    # Vercel's deploy-time health probe verifies a real WS upgrade to Railway.
    # It uses a reserved non-UUID path and never opens a target TCP connection.
    if uuid == "__health":
        await ws.accept()
        await ws.send_text("SpiderPanel WS health ok")
        await ws.close(code=1000, reason="health check")
        return
    await websocket_tunnel(ws, uuid, expected_relay_inbound_id=find_default_tls_ws_inbound_id())


# WebSocket route: /ws/{uuid} — config_uuid IS the path.
# Registered directly (like the RVG reference) so it is never swallowed by a
# try/except — this is the normal WS TLS path; /ws/vl/{uuid} is the Vercel alias.
@app.websocket("/ws/{uuid}")
async def ws_uuid_handler(ws: WebSocket, uuid: str):
    # /ws/live is registered later — handle it here since param route matches first
    if uuid == "live":
        await websocket_live_stats(ws)
        return
    # The TM route templates /ws/TM/{uuid} and /ws/nextTM/{uuid} must never be
    # served as the plain managed relay (a TM client would exit on the wrong
    # server). A bare /ws/TM or /ws/nextTM is a truncated TM path; reject it
    # rather than treating "TM" as a config_uuid.
    if uuid in ("TM", "nextTM"):
        await ws.close(code=1008, reason="invalid TM path")
        return
    await websocket_tunnel(ws, uuid, expected_relay_inbound_id=find_default_tls_ws_inbound_id())


# Built-in Trojan / VMess / Shadowsocks relays (TLS+WS on 443). Fixed paths,
# not editable: /ws/vmess/{uuid}, /ws/trojan/{uuid}, /ws/shadowsocks/{uuid}.


# Tunnel Management: /ws/TM/{uuid} — the user enters THIS server as a TM hop.
# TM is routed BEFORE the plain /ws/{uuid} template handler so the dedicated
# paths cannot be mistaken for the managed relay.


# Tunnel path: /tunnel/{uuid} — user → Railway (here) → Cloudflare Worker → site.
# Railway accepts the client's TLS+WS, then relays raw VLESS bytes to the Worker
# over an outbound WSS connection to /{uuid} on the worker domain. The Worker
# authenticates the user from its TUNNEL_KV and connects out to the target.


# Reverse chain leg on Railway: user → Worker → HERE (Railway) → site.
# The client connects to the Worker domain with /reverse/{uuid}; the Worker
# relays the raw VLESS stream over WSS to this endpoint, which forwards it to
# the real destination through the normal proxy_connect pipeline.


# ══════════════════════════════════════════════════════════════════════════════
# ── Telegram Web Proxy (built-in `Web Proxy` inbound) ───────────────────────
# ══════════════════════════════════════════════════════════════════════════════
# Registered BEFORE the catch-all /{path:path} WebSocket route so the TWP
# endpoint is never swallowed by the VLESS path matcher. All three endpoints
# ride the panel's existing public HTTPS/WSS entry point — no extra listener,
# no second TLS terminator, no Railway TCP Proxy.

def _web_proxy_resolve_capability(candidate: str, host: str) -> str:
    """Map a ``?bridge=`` capability to the user whose secret produced it."""
    iid = find_web_proxy_inbound_id()
    if not iid:
        return ""
    for uid, secret_hex in list(_web_proxy_secret_map(iid).items()):
        user = USERS.get(uid)
        if user is None or not web_proxy_user_authorized(uid, user):
            continue
        try:
            secret = bytes.fromhex(secret_hex)
        except ValueError:
            continue
        if _twp.capability_matches(candidate, secret, host):
            return uid
    return ""


def _twp_bridge_response(request: Request) -> Response | None:
    """Serve the bridge page for ``GET /?bridge=<capability>``.

    Returns ``None`` for every other request so the panel's normal ``/`` →
    ``/spider`` redirect is untouched. The response is produced here, ahead of
    the HTML rewriting in this middleware, so the panel chrome is never
    injected into the bridge document.
    """
    if request.method != "GET":
        return None
    pairs = parse_qsl(request.url.query, keep_blank_values=True)
    # Exactly one `bridge` parameter — mirrors the reference `exactBridgeQuery`.
    if len(pairs) != 1 or pairs[0][0] != "bridge":
        return None
    candidate = pairs[0][1]
    if not _twp.CAPABILITY_RE.fullmatch(candidate):
        return None
    host = web_proxy_hostname()
    if not host or web_proxy_status()[0] != "enabled":
        return None
    key = TWP_SIGNING.get()
    if not key:
        return None
    user_id = _web_proxy_resolve_capability(candidate, host)
    if not user_id:
        return None
    bootstrap = _twp.create_bootstrap_token(key, user_id, host)
    html = _twp.render_bridge_page(host, bootstrap)
    nonce_match = re.search(r'nonce="([^"]+)"', html)
    nonce = nonce_match.group(1) if nonce_match else ""
    return HTMLResponse(html, headers={
        "Cache-Control": "no-store",
        "Content-Security-Policy": _twp.bridge_csp(host, nonce),
        "Referrer-Policy": "no-referrer",
        "X-Content-Type-Options": "nosniff",
        "Permissions-Policy": "camera=(), microphone=(), geolocation=()",
    })


_TWP_SAVE_PENDING = False


logger.info(
    "Web Proxy module loaded (bridge: /, session: %s, ws: %s)",
    WEB_PROXY_SESSION_PATH, WEB_PROXY_WS_PATH,
)


@app.websocket("/{path:path}")
async def managed_ws_template_handler(ws: WebSocket, path: str):
    """Route edited managed-inbound paths that retain a {uuid} placeholder."""
    requested_path = "/" + str(path or "").lstrip("/")
    # External-proxy namespace first: /px/{proxy_id}/{uuid} → relay forced
    # through that proxy, so per-proxy configs stay on their proxy forever.
    px_match = re.fullmatch(r"/px/([A-Za-z0-9_-]{1,64})/([A-Za-z0-9_-]{8,100})", requested_path)
    if px_match:
        await websocket_tunnel(ws, px_match.group(2), expected_relay_inbound_id=proxy_inbound_id(px_match.group(1)))
        return
    for inbound_id, inbound in INBOUNDS.items():
        if not is_default_tls_ws_inbound(inbound):
            continue
        template = str(((inbound.get("ws_settings") or {}).get("path") or "")).strip()
        if "{uuid}" not in template:
            continue
        pattern = re.escape(template if template.startswith("/") else "/" + template)
        pattern = pattern.replace(re.escape("{uuid}"), r"([A-Za-z0-9_-]{8,100})")
        match = re.fullmatch(pattern, requested_path)
        if match:
            await websocket_tunnel(ws, match.group(1), expected_relay_inbound_id=inbound_id)
            return
    await ws.close(code=1008, reason="unknown WebSocket path")


logger.info("VLESS Relay module loaded (WS: /ws/{uuid}, tunnel: /tunnel/{uuid})")

# ══════════════════════════════════════════════════════════════════════════════
# ── HTTP Proxy ────────────────────────────────────────────────────────────────
_HOP = {"connection","keep-alive","proxy-authenticate","proxy-authorization",
        "te","trailers","transfer-encoding","upgrade","content-encoding","content-length"}


# ══════════════════════════════════════════════════════════════════════════════
# INBOUNDS MANAGEMENT endpoints
# ══════════════════════════════════════════════════════════════════════════════

@app.get("/api/inbounds")
async def list_inbounds(auth=Depends(require_replication_auth)):
    """List local inbounds for admins; remote API-key calls only need the
    managed TLS+WS transport metadata required for replication."""
    async with INBOUNDS_LOCK:
        snap = dict(INBOUNDS)
    if auth.get("kind") == "api_key":
        iid = find_default_tls_ws_inbound_id()
        ib = dict(snap.get(iid, {})) if iid else {}
        return {"inbounds": ([{
            "inbound_id": iid,
            "name": ib.get("name", DEFAULT_TLS_WS_INBOUND_NAME),
            "protocol": "vless",
            "inbound_type": "transport",
            "network": ib.get("network", "ws"),
            "security": ib.get("security", "tls"),
            "domain": ib.get("domain") or _safe_host(SETTINGS.get("domain"), get_host()),
            "external_port": ib.get("external_port") or 443,
            "port": ib.get("port") or 443,
            "ws_settings": ib.get("ws_settings") or {"path": "/ws/{uuid}"},
            "fingerprint": ib.get("fingerprint") or "chrome",
        }] if iid else [])}
    result = []
    for iid, ib in snap.items():
        item = dict(ib)
        if is_web_proxy_inbound(ib):
            # Built-in Web Proxy: derived hostname, public port 443 and live
            # status. Per-user secrets are deliberately NOT exposed here.
            result.append(web_proxy_inbound_view(iid, ib))
            continue
        if str(item.get("proxy_id") or "").strip():
            panel_domain = _safe_host(SETTINGS.get("domain"), get_host())
            item["domain"] = panel_domain
            item["external_domain"] = panel_domain
        result.append({
            "inbound_id": iid,
            **item,
            "enabled_node_ids": list(ib.get("enabled_node_ids") or ib.get("node_ids") or []),
            "users_count": sum(1 for u in USERS.values() if str(iid) in [str(x) for x in (u.get("inbound_ids") or [])]),
        })
    result.sort(key=lambda x: x.get("created_at") or "", reverse=True)
    return {"inbounds": result}


@app.post("/api/inbounds")
async def create_inbound(request: Request, auth=Depends(require_replication_auth)):
    """Create an inbound locally, or ensure the managed default inbound for a remote Node."""
    body = await request.json()
    if auth.get("kind") == "api_key":
        # Remote SpiderPanels only need the managed TLS+WS transport. Never let
        # an API key create arbitrary admin inbounds on the target panel.
        async with INBOUNDS_LOCK:
            iid = find_default_tls_ws_inbound_id()
            if not iid:
                iid = "default" if "default" not in INBOUNDS else generate_short_id()
                INBOUNDS[iid] = {
                    "name": DEFAULT_TLS_WS_INBOUND_NAME,
                    "protocol": "vless", "inbound_type": "transport",
                    "port": 443, "network": "ws", "security": "tls",
                    "domain": _safe_host(SETTINGS.get("domain"), get_host()),
                    "external_domain": "", "sni": "", "external_port": "",
                    "fingerprint": "chrome", "ws_settings": {"path": "/ws/{uuid}"},
                    "reality_settings": {}, "xhttp_settings": {},
                    "created_at": datetime.now().isoformat(),
                }
            ib = INBOUNDS[iid]
        await save_state()
        return {"ok": True, "inbound_id": iid, **ib}
    _raw_ib = (body.get("name") or "").strip()[:60]
    name = _raw_ib or f"inbound-{secrets.token_hex(3)}"
    protocol = str(body.get("protocol") or "vless").lower()
    if protocol != "vless":
        raise HTTPException(status_code=400, detail="Only VLESS is supported")
    if protocol not in ("vless", "vmess", "trojan", "reality", "worker", "telegram", "node"):
        raise HTTPException(status_code=400, detail="Invalid protocol")
    if protocol == "node":
        selected = [str(x).strip() for x in (body.get("enabled_node_ids") or body.get("node_ids") or []) if str(x).strip()]
        selected = list(dict.fromkeys(selected))
        async with INBOUNDS_LOCK:
            ib = INBOUNDS.get("Node")
            if ib is None:
                ib = {"name": "Node", "system": True, "created_at": datetime.now().isoformat()}
                INBOUNDS["Node"] = ib
            ib.update({"name": "Node", "protocol": "node", "inbound_type": "node", "system": True,
                       "enabled_node_ids": selected, "node_ids": selected})
        await save_state()
        asyncio.create_task(refresh_node_inbound_configs("Node"))
        return {"ok": True, "inbound_id": "Node", **ib}

    network = str(body.get("network") or "ws").lower()
    security = str(body.get("security") or "tls").lower()
    domain = str(body.get("domain") or "").strip()
    external_domain = str(body.get("external_domain") or "").strip()
    sni = str(body.get("sni") or "").strip()
    destination = str(body.get("destination") or "").strip()
    server_name = str(body.get("server_name") or "").strip()
    # A "worker" inbound is a special type: it is addressed to the deployed
    # Cloudflare Worker domain; Railway only controls it and is not in the
    # client traffic path.
    if protocol == "worker":
        wdom = _worker_safe_domain(WORKER.get("worker_domain"))
        if not wdom:
            raise HTTPException(status_code=400, detail="Worker هنوز متصل نیست — ابتدا Worker را در تب Worker متصل کنید")
        network = "ws"
        security = "tls"
        domain = wdom
        external_domain = wdom
        sni = wdom

    # Telegram uses the explicit internal listener from telegram_settings.
    if protocol == "telegram":
        port = int(body.get("port") or 0)
        external_port = int(body.get("external_port") or 443)
    else:
        port = int(body.get("port") or 443)
        _external_port = str(body.get("external_port") or "").strip()
        external_port = int(_external_port) if _external_port else ""

    fingerprint = str(body.get("fingerprint") or "chrome").strip()
    spoof_ip = str(body.get("spoof_ip") or "").strip()
    reality_settings = body.get("reality_settings", {}) if isinstance(body.get("reality_settings"), dict) else {}
    xhttp_settings = body.get("xhttp_settings", {}) if isinstance(body.get("xhttp_settings"), dict) else {}
    ws_settings = body.get("ws_settings", {}) if isinstance(body.get("ws_settings"), dict) else {}
    grpc_settings = body.get("grpc_settings", {}) if isinstance(body.get("grpc_settings"), dict) else {}
    telegram_settings = body.get("telegram_settings", {}) if isinstance(body.get("telegram_settings"), dict) else {}
    if protocol == "telegram":
        # Telegram Proxy does not use Xray Reality fields.
        sni = ""
        destination = ""
        server_name = ""
        telegram_settings = {
            "internal_port": int(telegram_settings.get("internal_port") or port or 44344),
            "external_port": int(telegram_settings.get("external_port") or external_port or 443),
            "external_domain": str(telegram_settings.get("external_domain") or external_domain or "").strip(),
        }
        port = telegram_settings["internal_port"]
        external_port = telegram_settings["external_port"]
        external_domain = telegram_settings["external_domain"]
        _validate_listener_port(port)
        if not 1 <= external_port <= 65535:
            raise HTTPException(status_code=400, detail="Telegram External Port must be between 1 and 65535")
    elif protocol == "reality" or security == "reality":
        _validate_listener_port(port)
        if external_port and not 1 <= external_port <= 65535:
            raise HTTPException(status_code=400, detail="External Port must be between 1 and 65535")

    # Auto-generate Reality keys (x25519 pbk/priv + short_id + mldsa65 seed)
    # fresh for every reality inbound. SNI target is fixed.
    if protocol == "reality" or security == "reality":
        fresh = _gen_reality_settings()
        if not reality_settings.get("private_key"):
            reality_settings["private_key"] = fresh["private_key"]
        if not reality_settings.get("public_key"):
            reality_settings["public_key"] = fresh["public_key"]
        if not reality_settings.get("short_id") and reality_settings.get("short_ids"):
            reality_settings["short_id"] = reality_settings.get("short_ids")
        _sid = str(reality_settings.get("short_id") or "").strip().lower()
        if not re.fullmatch(r"[0-9a-f]{2,16}", _sid or "") or len(_sid) % 2:
            reality_settings["short_id"] = fresh["short_id"]
        else:
            reality_settings["short_id"] = _sid
        _pub = _xray_x25519_public_key(str(reality_settings.get("private_key") or ""))
        if _pub:
            reality_settings["public_key"] = _pub
        reality_settings.setdefault("spiderx", "/")
        reality_settings.setdefault("mldsa65_seed", fresh["mldsa65_seed"])
        reality_settings.setdefault("mldsa65_verify", fresh["mldsa65_verify"])
        # Keep the client SNI independent from the Reality destination.
        if not reality_settings.get("dest"):
            reality_settings["dest"] = (destination or sni or "is1-ssl.mzstatic.com") + ":443"
        if not reality_settings.get("server_names"):
            reality_settings["server_names"] = [sni or "is1-ssl.mzstatic.com"]
        if not reality_settings.get("sni"):
            reality_settings["sni"] = sni or "is1-ssl.mzstatic.com"
        security = "reality"
        if network not in ("tcp", "xhttp", "grpc"):
            network = "tcp"
    else:
        # For TLS WS/XHTTP (non-reality, non-worker): external_domain and external_port should be empty
        # The panel domain is used via SETTINGS["domain"] in generate_user_config
        external_domain = ""
        external_port = ""

    inbound_id = generate_short_id()
    async with INBOUNDS_LOCK:
        if any(ib.get("name") == name for ib in INBOUNDS.values()):
            if not _raw_ib:
                for _ in range(5):
                    name = f"inbound-{secrets.token_hex(3)}"
                    if not any(ib.get("name") == name for ib in INBOUNDS.values()):
                        break
                else:
                    raise HTTPException(status_code=409, detail="Inbound name already exists")
            else:
                raise HTTPException(status_code=409, detail="Inbound name already exists")
        INBOUNDS[inbound_id] = {
            "name": name,
            "protocol": protocol,
            "inbound_type": "transport",
            "port": port,
            "network": network,
            "security": security,
            "domain": domain,
            "external_domain": external_domain,
            "sni": sni,
            "destination": destination,
            "server_name": server_name,
            "spoof_ip": spoof_ip,
            "external_port": external_port,
            "fingerprint": fingerprint,
            "reality_settings": reality_settings,
            "xhttp_settings": xhttp_settings,
            "ws_settings": ws_settings,
            "grpc_settings": grpc_settings,
            "telegram_settings": telegram_settings,
            "node_ids": [str(x).strip() for x in (body.get("node_ids") or []) if str(x).strip()],
            "enabled_node_ids": [str(x).strip() for x in (body.get("enabled_node_ids") or body.get("node_ids") or []) if str(x).strip()],
            "created_at": datetime.now().isoformat(),
        }
    if protocol == "reality" and network == "xhttp":
        _xp = str(xhttp_settings.get("path") or "/").strip()
        if not _xp.startswith("/") or "?" in _xp or "#" in _xp:
            _xp = "/"
        xhttp_settings["path"] = _xp
        _xm = str(xhttp_settings.get("mode") or "stream-up").strip().lower()
        if _xm not in ("packet-up", "stream-up", "stream-one"):
            _xm = "stream-up"
        xhttp_settings["mode"] = _xm
        xhttp_settings.setdefault("xPaddingBytes", "100-1000")
        xhttp_settings.setdefault("scMaxEachPostBytes", "1000000")
    await save_state()
    log_activity("inbound", f"اینباند «{name}» با پروتکل {protocol.upper()} ساخته شد", "ok")
    asyncio.create_task(_xray_apply())  # (re)start Xray with the new inbound
    # Start Telegram Proxy if this is a telegram inbound
    if protocol == "telegram":
        asyncio.create_task(_start_telegram_proxy(inbound_id, INBOUNDS[inbound_id]))
    return {"ok": True, "inbound_id": inbound_id, **INBOUNDS[inbound_id]}


@app.patch("/api/inbounds/{inbound_id}")
async def update_inbound(inbound_id: str, request: Request, _=Depends(require_auth)):
    """Update an existing inbound."""
    body = await request.json()
    old_protocol = ""
    async with INBOUNDS_LOCK:
        ib = INBOUNDS.get(inbound_id)
        if not ib:
            raise HTTPException(status_code=404, detail="inbound not found")
        old_protocol = str(ib.get("protocol") or "").lower()
        if "name" in body:
            _nn = str(body["name"]).strip()[:60]
            if _nn:
                ib["name"] = _nn
        if "protocol" in body:
            p = str(body["protocol"]).lower()
            if p in ("vless", "vmess", "trojan", "reality", "worker", "telegram", "node"): 
                ib["protocol"] = p
        if ib.get("protocol") == "node":
            if inbound_id != "Node" and not ib.get("system"):
                raise HTTPException(status_code=400, detail="Node selector فقط روی inbound سیستمی Node مجاز است")
            ib["name"] = "Node"
            ib["inbound_type"] = "node"
            ib["system"] = True
            selected = body.get("enabled_node_ids") if "enabled_node_ids" in body else body.get("node_ids")
            if selected is not None:
                ids = [str(x).strip() for x in (selected or []) if str(x).strip()]
                ids = list(dict.fromkeys(ids))
                ib["enabled_node_ids"] = ids
                ib["node_ids"] = ids
            await save_state()
            asyncio.create_task(refresh_node_inbound_configs(inbound_id))
            return {"ok": True, "inbound_id": inbound_id, "enabled_node_ids": list(ib.get("enabled_node_ids") or [])}
        # A worker inbound always targets the connected worker domain; if the
        # inbound's domain is stale/empty, refresh it automatically.
        if ib.get("protocol") == "worker":
            wdom = _worker_safe_domain(WORKER.get("worker_domain"))
            if wdom:
                ib["domain"] = wdom
                ib["external_domain"] = wdom
                ib["sni"] = ib.get("sni") or "www.hcaptcha.com"
        if "port" in body:
            _pv = str(body["port"] or "").strip()
            ib["port"] = int(_pv) if _pv else ""  # "" = unconfigured (reality)
        if "network" in body:
            ib["network"] = str(body["network"]).lower()
        if "security" in body:
            ib["security"] = str(body["security"]).lower()
        # Reality security must always be "reality" + have fresh keys
        if ib.get("protocol") == "reality" or ib.get("security") == "reality":
            ib["security"] = "reality"
            # Auto-generate the full reality key set if missing (x25519 pbk/priv,
            # short_id, mldsa65) so the config always carries a working pbk/sid.
            rs = ib.setdefault("reality_settings", {})
            if not rs.get("public_key") or not rs.get("private_key"):
                fresh = _gen_reality_settings()
                rs.setdefault("private_key", fresh["private_key"])
                rs.setdefault("public_key", fresh["public_key"])
                rs.setdefault("mldsa65_seed", fresh["mldsa65_seed"])
                rs.setdefault("mldsa65_verify", fresh["mldsa65_verify"])
            if not rs.get("short_id"):
                rs["short_id"] = secrets.token_hex(5)[:10]
            rs.setdefault("spiderx", "/")
            rs.setdefault("dest", "is1-ssl.mzstatic.com:443")
            rs.setdefault("sni", "is1-ssl.mzstatic.com")
            ib["sni"] = "is1-ssl.mzstatic.com"
            if ib.get("network") not in ("tcp", "xhttp", "grpc"):
                ib["network"] = "tcp"
        if "domain" in body:
            ib["domain"] = str(body["domain"]).strip()
        if "external_domain" in body:
            ib["external_domain"] = str(body["external_domain"]).strip()
        if "sni" in body:
            ib["sni"] = str(body["sni"]).strip()
        if "destination" in body:
            ib["destination"] = str(body["destination"]).strip()
        if "server_name" in body:
            ib["server_name"] = str(body["server_name"]).strip()
        if "spoof_ip" in body:
            ib["spoof_ip"] = str(body["spoof_ip"]).strip()
        if "external_port" in body:
            _ev = str(body["external_port"] or "").strip()
            ib["external_port"] = int(_ev) if _ev else ""
        if "fingerprint" in body:
            ib["fingerprint"] = str(body["fingerprint"]).strip()
        if "reality_settings" in body and isinstance(body["reality_settings"], dict):
            incoming_rs = dict(body["reality_settings"])
            if incoming_rs.get("short_id") in (None, "") and incoming_rs.get("short_ids") not in (None, ""):
                incoming_rs["short_id"] = incoming_rs.get("short_ids")
            current_rs = dict(ib.get("reality_settings") or {})
            current_rs.update(incoming_rs)
            _priv = _xray_x25519_privkey_norm(str(current_rs.get("private_key") or ""))
            if _priv:
                current_rs["private_key"] = _priv
                _pub = _xray_x25519_public_key(_priv)
                if _pub:
                    current_rs["public_key"] = _pub
            _sid = str(current_rs.get("short_id") or "").strip().lower()
            if not re.fullmatch(r"[0-9a-f]{2,16}", _sid or "") or len(_sid) % 2:
                current_rs["short_id"] = secrets.token_hex(5)
            else:
                current_rs["short_id"] = _sid
            ib["reality_settings"] = current_rs
        if "xhttp_settings" in body and isinstance(body["xhttp_settings"], dict):
            ib["xhttp_settings"] = body["xhttp_settings"]
        if "ws_settings" in body and isinstance(body["ws_settings"], dict):
            ib["ws_settings"] = body["ws_settings"]
        if "grpc_settings" in body and isinstance(body["grpc_settings"], dict):
            ib["grpc_settings"] = body["grpc_settings"]
        if "telegram_settings" in body and isinstance(body["telegram_settings"], dict):
            ib["telegram_settings"] = body["telegram_settings"]

        if (ib.get("protocol") or "").lower() == "reality" or (ib.get("security") or "").lower() == "reality":
            rs = ib.setdefault("reality_settings", {})
            _priv = _xray_x25519_privkey_norm(str(rs.get("private_key") or ""))
            if not _priv:
                fresh = _gen_reality_settings()
                _priv = _xray_x25519_privkey_norm(str(fresh.get("private_key") or ""))
                if _priv:
                    rs["private_key"] = _priv
                    rs["public_key"] = _xray_x25519_public_key(_priv) or str(fresh.get("public_key") or "")
            else:
                rs["private_key"] = _priv
                rs["public_key"] = _xray_x25519_public_key(_priv) or rs.get("public_key", "")
            _sid = str(rs.get("short_id") or rs.get("short_ids") or "").strip().lower()
            if not re.fullmatch(r"[0-9a-f]{2,16}", _sid or "") or len(_sid) % 2:
                rs["short_id"] = secrets.token_hex(5)
            else:
                rs["short_id"] = _sid
            rs.setdefault("spiderx", "/")
            _sni_final = str(ib.get("sni") or rs.get("sni") or "is1-ssl.mzstatic.com").strip() or "is1-ssl.mzstatic.com"
            rs["sni"] = _sni_final
            _destination_final = str(ib.get("destination") or "").strip()
            if not str(rs.get("dest") or "").strip() or "sni" in body or "destination" in body:
                rs["dest"] = (_destination_final or _sni_final) + ":443"
            if not rs.get("server_names") or "sni" in body:
                rs["server_names"] = [_sni_final]
            if (ib.get("network") or "").lower() == "xhttp":
                xs = ib.setdefault("xhttp_settings", {})
                _xp = str(xs.get("path") or "/").strip()
                if not _xp.startswith("/") or "?" in _xp or "#" in _xp:
                    _xp = "/"
                _xm = str(xs.get("mode") or "stream-up").strip().lower()
                if _xm not in ("packet-up", "stream-up", "stream-one"):
                    _xm = "stream-up"
                xs["path"] = _xp
                xs["mode"] = _xm
                xs.setdefault("xPaddingBytes", "100-1000")
                xs.setdefault("scMaxEachPostBytes", "1000000")

        if ("node_ids" in body or "enabled_node_ids" in body) and ib.get("system"):
            selected = body.get("enabled_node_ids") if "enabled_node_ids" in body else body.get("node_ids")
            ids = [str(x).strip() for x in (selected or []) if str(x).strip()]
            ids = list(dict.fromkeys(ids))
            ib["enabled_node_ids"] = ids
            ib["node_ids"] = ids

        if (ib.get("protocol") or "").lower() == "telegram":
            # Telegram Proxy: inbound settings are authoritative. Railway TCP
            # variables are advisory and must never overwrite user-entered
            # External Domain / External Port / Internal Port.
            ib["sni"] = ""
            ib["destination"] = ""
            ib["server_name"] = ""
            tg = ib.setdefault("telegram_settings", {})
            incoming_tg = body.get("telegram_settings") or {}
            tg["internal_port"] = int(incoming_tg.get("internal_port") or body.get("port") or tg.get("internal_port") or ib.get("port") or 44344)
            tg["external_port"] = int(incoming_tg.get("external_port") or body.get("external_port") or tg.get("external_port") or ib.get("external_port") or 443)
            tg["external_domain"] = str(incoming_tg.get("external_domain") or body.get("external_domain") or tg.get("external_domain") or ib.get("external_domain") or "").strip()
            if not 1 <= tg["external_port"] <= 65535:
                raise HTTPException(status_code=400, detail="Telegram External Port must be between 1 and 65535")
            ib.pop("sni", None)
            ib.pop("destination", None)
            ib.pop("server_name", None)
            ib["port"] = tg["internal_port"]
            ib["external_port"] = tg["external_port"]
            ib["external_domain"] = tg["external_domain"]
        if (ib.get("protocol") or "").lower() == "telegram":
            ib.pop("sni", None)
            ib.pop("destination", None)
            ib.pop("server_name", None)
    if (ib.get("protocol") or "").lower() not in ("telegram", "worker", "reality") and (ib.get("security") or "").lower() != "reality":
        ib["external_domain"] = ""
        ib["external_port"] = ""

    if (ib.get("protocol") or "").lower() == "telegram":
        _validate_listener_port(int(ib.get("port") or 0), exclude_id=inbound_id)
    elif (ib.get("protocol") or "").lower() == "reality" or (ib.get("security") or "").lower() == "reality":
        _validate_listener_port(int(ib.get("port") or 0), exclude_id=inbound_id)
        _external_port = str(ib.get("external_port") or "").strip()
        if _external_port and not 1 <= int(_external_port) <= 65535:
            raise HTTPException(status_code=400, detail="External Port must be between 1 and 65535")

    await save_state()
    log_activity("inbound", f"اینباند «{ib.get('name', inbound_id)}» ویرایش شد", "info")
    # The Node inbound is a selector, never an Xray listener. Selection changes
    # are authoritative and immediately reconcile all dependent users.
    if inbound_id == "Node" and ib.get("system"):
        asyncio.create_task(refresh_node_inbound_configs(inbound_id))
    if (ib.get("protocol") or "").lower() != "node":
        asyncio.create_task(_xray_apply())
    # Telegram process lifecycle follows the final protocol, while also
    # shutting down a listener when an existing Telegram inbound is converted
    # into another protocol.
    _new_protocol = (ib.get("protocol") or "").lower()
    if _new_protocol == "telegram":
        asyncio.create_task(_restart_telegram_proxy(inbound_id))
    elif old_protocol == "telegram":
        asyncio.create_task(_stop_telegram_proxy(inbound_id))
    return {"ok": True}


@app.put("/api/inbounds/{inbound_id}/raw")
async def update_inbound_raw(inbound_id: str, request: Request, _=Depends(require_auth)):
    """Replace editable inbound JSON while protecting Node and Telegram entries."""
    body = await request.json()
    incoming = body.get("inbound") if isinstance(body, dict) else None
    if not isinstance(incoming, dict):
        raise HTTPException(status_code=400, detail="Inbound must be a JSON object")
    incoming = dict(incoming)
    incoming.pop("inbound_id", None)
    incoming.pop("users_count", None)
    async with INBOUNDS_LOCK:
        existing = INBOUNDS.get(inbound_id)
        if not existing:
            raise HTTPException(status_code=404, detail="inbound not found")
        old_protocol = str(existing.get("protocol") or "").lower()
        new_protocol = str(incoming.get("protocol") or old_protocol).lower()
        if inbound_id == "Node" or old_protocol in ("node", "telegram"):
            raise HTTPException(status_code=400, detail="Node and Telegram inbounds cannot be edited here")
        if new_protocol in ("node", "telegram"):
            raise HTTPException(status_code=400, detail="Node and Telegram inbounds cannot be edited here")
        if _relays.is_relay_inbound(existing):
            raise HTTPException(
                status_code=400,
                detail="اینباندهای Trojan / VMess / Shadowsocks سیستمی هستند و قابل ویرایش یا حذف نیستند",
            )
        if is_web_proxy_inbound(existing) or new_protocol == WEB_PROXY_PROTOCOL:
            raise HTTPException(
                status_code=400,
                detail="The built-in Web Proxy inbound is system-managed; "
                       "only enable/disable is allowed",
            )
        if new_protocol not in ("vless", "vmess", "trojan", "reality", "worker"):
            raise HTTPException(status_code=400, detail="Unsupported inbound protocol")
        if "port" in incoming:
            try:
                port = int(incoming["port"])
            except (TypeError, ValueError):
                raise HTTPException(status_code=400, detail="Port must be an integer")
            if not 1 <= port <= 65535:
                raise HTTPException(status_code=400, detail="Port must be between 1 and 65535")
            incoming["port"] = port
        for key in ("name", "network", "security"):
            if key in incoming and not isinstance(incoming[key], str):
                raise HTTPException(status_code=400, detail=f"{key} must be a string")
        incoming.setdefault("created_at", existing.get("created_at") or datetime.now().isoformat())
        if existing.get("_managed_kind"):
            incoming["_managed_kind"] = existing["_managed_kind"]
        incoming["advanced_customized"] = True
        INBOUNDS[inbound_id] = incoming
        updated = dict(incoming)
    await save_state()
    log_activity("inbound", f"اینباند «{updated.get('name') or inbound_id}» از Advanced ویرایش شد", "info")
    asyncio.create_task(_xray_apply())
    return {"ok": True, "inbound": updated}


@app.post("/api/inbounds/{inbound_id}/enabled")
async def set_inbound_enabled(inbound_id: str, request: Request, _=Depends(require_auth)):
    """Enable/disable the built-in Web Proxy inbound (it cannot be deleted).

    Disabling stops new sessions immediately and tears down live relays, and
    `generate_web_proxy_link` stops advertising working links while disabled.
    """
    body = await request.json() if (request.headers.get("content-length") or "0") != "0" else {}
    if not isinstance(body, dict) or "enabled" not in body:
        raise HTTPException(status_code=400, detail="enabled must be provided")
    enabled = bool(body["enabled"])
    async with INBOUNDS_LOCK:
        ib = INBOUNDS.get(inbound_id)
        if not ib:
            raise HTTPException(status_code=404, detail="inbound not found")
        if not is_web_proxy_inbound(ib):
            raise HTTPException(status_code=400, detail="Only the built-in Web Proxy inbound supports this")
        ib["enabled"] = enabled
        name = ib.get("name", inbound_id)
    await save_state()
    if not enabled:
        # Stop new sessions and drop anything already in flight.
        await TWP_SESSIONS.shutdown_all("inbound_disabled")
    log_activity("inbound", f"اینباند «{name}» {'فعال' if enabled else 'غیرفعال'} شد",
                 "ok" if enabled else "info")
    status, detail = web_proxy_status()
    return {"ok": True, "inbound_id": inbound_id, "enabled": enabled,
            "status": status, "status_detail": detail}


@app.delete("/api/inbounds/{inbound_id}")
async def delete_inbound(inbound_id: str, _=Depends(require_auth)):
    """Delete an inbound."""
    async with INBOUNDS_LOCK:
        ib = INBOUNDS.get(inbound_id)
        if not ib:
            raise HTTPException(status_code=404, detail="inbound not found")
        if ib.get("proxy_managed"):
            raise HTTPException(status_code=400, detail="Proxy inbounds are managed from the Proxy tab")
        if _relays.is_relay_inbound(ib):
            raise HTTPException(
                status_code=400,
                detail="اینباندهای Trojan / VMess / Shadowsocks سیستمی هستند و قابل حذف نیستند",
            )
        if is_web_proxy_inbound(ib):
            # Built-in inbound: deletable only by disabling it, never removed.
            raise HTTPException(
                status_code=400,
                detail="اینباند Web Proxy سیستمی است و قابل حذف نیست — برای غیرفعال‌سازی از کلید Disable استفاده کنید",
            )
        ib = INBOUNDS.pop(inbound_id, None)
        # Protect system Inbound "Node" from deletion
        if inbound_id == "Node" or ib.get("system") is True:
            INBOUNDS[inbound_id] = ib
            raise HTTPException(status_code=400, detail="سیستمی قابل حذف نیست")
        name = ib.get("name", inbound_id)
    # Stop Telegram Proxy if this was a telegram inbound
    if (ib.get("protocol") or "").lower() == "telegram":
        await _stop_telegram_proxy(inbound_id)
    asyncio.create_task(save_state())
    log_activity("inbound", f"اینباند «{name}» حذف شد", "err")
    return {"ok": True, "deleted": inbound_id}


# ══════════════════════════════════════════════════════════════════════════════
# USER MANAGEMENT endpoints
# ══════════════════════════════════════════════════════════════════════════════

@app.get("/api/users")
async def list_users(_=Depends(require_auth)):
    """List all users with traffic stats and status."""
    host = SETTINGS.get("domain") or get_host()
    async with USERS_LOCK:
        snap = dict(USERS)

    result = []
    for uid, u in snap.items():
        auto_check_user_expiry(u)
        protocol = u.get("protocol", "vless")
        result.append({
            "user_id": uid,
            "username": u.get("username"),
            "protocol": protocol,
            "transport_type": u.get("transport_type", "ws"),
            "path": u.get("path", ""),
            "proxy_ip": u.get("proxy_ip", ""),
            "proxy_country": "",
            "proxy_ips": u.get("proxy_ips", []),
            "proxy_countries": [],
            "proxy_ip_enabled": u.get("proxy_ip_enabled", False),
            "custom_ip_type": u.get("custom_ip_type", ""),
            "traffic_limit_bytes": u.get("traffic_limit_bytes", 0),
            "traffic_limit_fmt": "∞" if u.get("traffic_limit_bytes", 0) == 0 else fmt_bytes(u["traffic_limit_bytes"]),
            "traffic_used_bytes": u.get("traffic_used_bytes", 0),
            "traffic_used_fmt": fmt_bytes(u.get("traffic_used_bytes", 0)),
            "traffic_percent": round(u.get("traffic_used_bytes", 0) / max(u.get("traffic_limit_bytes", 1), 1) * 100, 1) if u.get("traffic_limit_bytes", 0) > 0 else 0,
            "expire_at": u.get("expire_at"),
            "concurrent_connections": u.get("concurrent_connections", 0),
            "speed_limit_mbps": u.get("speed_limit_mbps", 0),
            "created_at": u.get("created_at"),
            "status": u.get("status", "active"),
            "server": u.get("server", ""),
            "config_uuid": u.get("config_uuid"),
            "subscription_uuid": u.get("subscription_uuid"),
            "inbound_id": u.get("inbound_id"),
            "inbound_ids": u.get("inbound_ids") or (([u.get("inbound_id")] if u.get("inbound_id") else [])),
            "proxy_bindings": sorted((u.get("proxy_bindings") or {}).keys()),
            "inbound_name": INBOUNDS.get(u.get("inbound_id", ""), {}).get("name", "") if u.get("inbound_id") else "",
            "config_url": f"https://{host}/api/users/{uid}/config",
            "qr_url": f"https://{host}/api/users/{uid}/qr",
            "subscription_url": f"https://{host}/link/{u.get('config_uuid')}",
            "connections": sum(1 for c in connections.values() if c.get("uuid") == u.get("config_uuid")),
            "node_configs": dict(u.get("node_configs") or {}),
            "node_sync_state": dict(u.get("node_sync_state") or {}),
            "node_traffic": dict(u.get("node_traffic") or {}),
            "node_traffic_used_bytes": int(u.get("node_traffic_used_bytes") or 0),
            "node_assignments": [
                {
                    "node_id": str(nid),
                    "name": (NODES.get(str(nid), {}) or {}).get("name") or str(nid),
                    "country": (NODES.get(str(nid), {}) or {}).get("country") or "",
                    "country_code": (NODES.get(str(nid), {}) or {}).get("country_code") or "",
                    "country_flag": _node_country_flag(NODES.get(str(nid), {}) or {}),
                    "public_ip": (NODES.get(str(nid), {}) or {}).get("public_ip") or (NODES.get(str(nid), {}) or {}).get("remote_ip") or "",
                    "status": _node_status(NODES.get(str(nid), {}) or {}),
                    "config": cfg,
                }
                for nid, cfg in (u.get("node_configs") or {}).items()
            ],
        })
    result.sort(key=lambda x: x.get("created_at") or "", reverse=True)
    return {"users": result}

async def _upsert_remote_user(body: dict) -> dict:
    """Create/update a replica user from a trusted SpiderPanel API-key call."""
    username = str(body.get("username") or "").strip()[:40]
    config_uuid = str(body.get("config_uuid") or "").strip()
    if not username or not config_uuid or not _is_valid_uuid(config_uuid):
        raise HTTPException(status_code=400, detail="username و valid config_uuid الزامی است")
    default_iid = find_default_tls_ws_inbound_id()
    if not default_iid:
        async with INBOUNDS_LOCK:
            default_iid = find_default_tls_ws_inbound_id()
            if not default_iid:
                default_iid = "default" if "default" not in INBOUNDS else generate_short_id()
                INBOUNDS[default_iid] = {
                    "name": DEFAULT_TLS_WS_INBOUND_NAME,
                    "protocol": "vless", "inbound_type": "transport",
                    "port": 443, "network": "ws", "security": "tls",
                    "domain": _safe_host(SETTINGS.get("domain"), get_host()),
                    "external_domain": "", "sni": "", "external_port": "",
                    "fingerprint": "chrome", "ws_settings": {"path": "/ws/{uuid}"},
                    "reality_settings": {}, "xhttp_settings": {},
                    "created_at": datetime.now().isoformat(),
                }
                asyncio.create_task(_xray_apply())
    traffic_limit_gb = float(body.get("traffic_limit_gb") or 0)
    traffic_limit_bytes = int(traffic_limit_gb * 1024 ** 3) if traffic_limit_gb > 0 else 0
    expire_at = body.get("expire_at")
    if expire_at is None:
        expire_days = int(body.get("expire_days") or 0)
        expire_at = (datetime.now() + timedelta(days=expire_days)).isoformat() if expire_days > 0 else None
    concurrent = max(0, int(body.get("concurrent_connections") or 0))
    speed_limit_mbps = _parse_speed_limit_mbps(body.get("speed_limit_mbps"))
    status = str(body.get("status") or "active").lower()
    if status == "inactive":
        status = "disabled"
    if status not in ("active", "disabled", "expired"):
        status = "active"
    path = f"/ws/{config_uuid}"
    subscription_uuid = str(body.get("subscription_uuid") or secrets.token_urlsafe(16))
    password = str(body.get("password") or secrets.token_urlsafe(18))
    reset_traffic = bool(body.get("reset_traffic"))
    from_node = str(body.get("from_node") or "").strip()

    async with USERS_LOCK:
        target_uid = next((uid for uid, u in USERS.items() if u.get("config_uuid") == config_uuid), None)
        if target_uid is None:
            target_uid = generate_short_id()
        existing = dict(USERS.get(target_uid) or {})
        traffic_used = 0 if reset_traffic else int(existing.get("traffic_used_bytes") or 0)
        USERS[target_uid] = {
            **existing,
            "username": username,
            "password_hash": hash_password(password),
            "protocol": "vless",
            "traffic_limit_bytes": traffic_limit_bytes,
            "traffic_used_bytes": traffic_used,
            "expire_at": expire_at,
            "concurrent_connections": concurrent,
            "speed_limit_mbps": speed_limit_mbps,
            "created_at": existing.get("created_at") or datetime.now().isoformat(),
            "status": status,
            "server": existing.get("server") or "remote-node",
            "config_uuid": config_uuid,
            "subscription_uuid": subscription_uuid,
            "sni": "",
            "path": path,
            "transport_type": "ws",
            "inbound_id": default_iid,
            "inbound_ids": [default_iid],
            "node_sync_password": existing.get("node_sync_password") or secrets.token_urlsafe(18),
            "from_node": from_node,
            "synced_at": datetime.now().isoformat(),
            "node_configs": {},
            "node_sync_state": {},
            "node_traffic": {},
            "node_traffic_used_bytes": 0,
        }
    async with LINKS_LOCK:
        LINKS.setdefault(config_uuid, {})
        LINKS[config_uuid].update({
            "label": username,
            "limit_bytes": traffic_limit_bytes,
            "used_bytes": traffic_used,
            "created_at": USERS[target_uid]["created_at"],
            "active": status == "active",
            "expires_at": expire_at,
            "note": f"Remote Node: {from_node or 'unknown'}",
            "is_default": False,
            "sub_id": None,
            "protocol": "vless-ws",
            "path": path,
            "user_id": target_uid,
            "inbound_id": default_iid,
            "relay_enabled": True,
            "relay_inbound_id": default_iid,
            "relay_inbound_ids": [default_iid],
        })
        PATH_INDEX[config_uuid] = config_uuid
        PATH_INDEX[path.lstrip("/")] = config_uuid
    await save_state()
    asyncio.create_task(_xray_apply())
    node_user = dict(USERS[target_uid])
    cfg = generate_user_config(target_uid, node_user, default_iid)
    host = SETTINGS.get("domain") or get_host()
    return {
        "ok": True,
        "user_id": target_uid,
        "username": username,
        "config_uuid": config_uuid,
        "subscription_uuid": subscription_uuid,
        "inbound_id": default_iid,
        "inbound_name": DEFAULT_TLS_WS_INBOUND_NAME,
        "traffic_used_bytes": traffic_used,
        "traffic_limit_bytes": traffic_limit_bytes,
        "status": status,
        "config": cfg,
        "config_url": f"https://{host}/api/users/{target_uid}/config",
    }


@app.post("/api/users")
async def create_user(request: Request, auth=Depends(require_replication_auth)):

    """Create a local user, or upsert a replica user for a trusted Node."""
    body = await request.json()
    if auth.get("kind") == "api_key":
        return await _upsert_remote_user(body)
    _raw_name = (body.get("username") or "").strip()[:40]
    _auto_name = not _raw_name
    username = _raw_name or f"user-{secrets.token_hex(3)}"
    password = str(body.get("password") or secrets.token_urlsafe(12))
    traffic_limit_gb = float(body.get("traffic_limit_gb") or 0)
    expire_days = int(body.get("expire_days") or 0)
    protocol = str(body.get("protocol") or "vless").lower()
    _cc_raw = body.get("concurrent_connections")
    concurrent_connections = int(_cc_raw) if _cc_raw is not None else 0
    server = (body.get("server") or "IR-Tehran-01").strip()[:40]
    sni = str(body.get("sni") or "").strip()
    path_custom = str(body.get("path") or "").strip()
    transport_type = str(body.get("transport_type") or "").strip().lower()
    inbound_id = str(body.get("inbound_id") or "").strip() or None
    # Multi-inbound support: accept an array of inbound ids; keep the first as
    # the "primary" inbound_id for backward compatibility.
    raw_ids = body.get("inbound_ids") or []
    if isinstance(raw_ids, str):
        raw_ids = [x.strip() for x in raw_ids.split(",") if x.strip()]
    inbound_ids = [str(x).strip() for x in raw_ids if str(x).strip()]
    if inbound_id and inbound_id not in inbound_ids:
        inbound_ids.insert(0, inbound_id)
    if inbound_ids:
        inbound_id = inbound_ids[0]
    proxy_ip = str(body.get("proxy_ip") or "").strip()
    proxy_ips = [str(x).strip() for x in (body.get("proxy_ips") or []) if str(x).strip()][:3]
    # Cloudflare Worker routing: when enabled + worker connected, the user's
    # configs are addressed to the worker domain with a /ws/{uuid} path.
    proxy_ip_enabled = bool(body.get("proxy_ip_enabled"))
    if proxy_ip_enabled and not WORKER.get("connected"):
        proxy_ip_enabled = False
    # Scanned custom-IP source: cf | railway ("" = off). Adds up to 10 extra
    # configs in the sub, addressed by scanned IPs on non-Reality inbounds.
    custom_ip_type = str(body.get("custom_ip_type") or "").strip().lower()
    if custom_ip_type not in _SCANNED_TYPES:
        custom_ip_type = ""
    # Per-inbound scanned-IP switches: {cf: [inboundIds], railway: [inboundIds]}
    # chosen in the create-user modal. Only these inbounds get scanned-IP configs.
    cii = body.get("custom_ip_inbounds") or {}
    if isinstance(cii, dict):
        custom_ip_inbounds = {
            "cf": [str(x) for x in (cii.get("cf") or [])],
            "railway": [str(x) for x in (cii.get("railway") or [])],
        }
    else:
        custom_ip_inbounds = {"cf": [], "railway": []}
    # Sni spoof for v2box: when enabled, TLS WS and Worker configs include
    # snispoofing JSON parameter. Does not apply to Reality/XHTTP Reality.
    sni_spoof_v2box = bool(body.get("sni_spoof_v2box"))

    # If transport_type not given explicitly, derive it from the primary inbound
    # (so an xhttp inbound produces an xhttp user).
    if not transport_type and inbound_id:
        async with INBOUNDS_LOCK:
            ib = INBOUNDS.get(inbound_id) or {}
        # For Reality inbounds, transport_type should be "reality" regardless of network
        if (ib.get("protocol") or "").lower() == "reality" or (ib.get("security") or "").lower() == "reality":
            transport_type = "reality"
        else:
            transport_type = str(ib.get("network") or "").strip().lower()
    if not transport_type:
        transport_type = "ws"

    if transport_type not in ("ws", "grpc", "tcp", "xhttp", "reality"):
        transport_type = "ws"

    if protocol not in USER_PROTOCOLS:
        raise HTTPException(status_code=400, detail=f"Invalid protocol. Must be one of: {', '.join(USER_PROTOCOLS)}")
    if len(username) < 1:
        raise HTTPException(status_code=400, detail="Username is required")
    if len(password) < 4:
        raise HTTPException(status_code=400, detail="Password must be at least 4 characters")
    if concurrent_connections < 0:
        concurrent_connections = 0

    user_id = generate_short_id()
    config_uuid = generate_uuid()
    subscription_uuid = secrets.token_urlsafe(16)
    traffic_limit_bytes = int(traffic_limit_gb * 1024 ** 3) if traffic_limit_gb > 0 else 0
    expire_at = (datetime.now() + timedelta(days=expire_days)).isoformat() if expire_days > 0 else None

    # Auto-generate Reality key pair if protocol is reality and no key exists
    if protocol == "reality":
        async with SETTINGS_LOCK:
            reality = SETTINGS.get("reality", {})
            if not reality.get("public_key"):
                try:
                    reality["private_key"], reality["public_key"] = _xray_x25519_keypair()
                    reality.setdefault("short_id", secrets.token_hex(4)[:10])
                    reality.setdefault("dest", "is1-ssl.mzstatic.com:443")
                    reality.setdefault("sni", "is1-ssl.mzstatic.com")
                    reality.setdefault("spiderx", "/")
                    reality.setdefault("fingerprint", "chrome")
                    reality.setdefault("external_port", 443)
                    SETTINGS["reality"] = reality
                    asyncio.create_task(save_state())
                    log_activity("settings", "کلیدهای Reality خودکار ساخته شد", "ok")
                except ImportError:
                    pass

    async with USERS_LOCK:
        # Check for duplicate username (retry auto-generated names on collision)
        for existing in USERS.values():
            if existing.get("username") == username:
                if _auto_name:
                    for _ in range(5):
                        username = f"user-{secrets.token_hex(3)}"
                        if not any(u.get("username") == username for u in USERS.values()):
                            break
                    else:
                        raise HTTPException(status_code=409, detail="Username already exists")
                    break
                raise HTTPException(status_code=409, detail="Username already exists")

        # Determine the path based on the inbound type, not just transport_type
        # WS/Worker inbound -> /ws/{config_uuid}; XHTTP/Reality use their own path.
        primary_inbound = INBOUNDS.get(inbound_id) if inbound_id else None
        # The system "Node" selector is a management-only pick (which remote
        # Nodes replicate this user to), not a real listener — it carries no
        # "protocol"/"network" values in the usual sense, and "network" is
        # entirely absent from its record. .get(...) then returns None, so it
        # must be coerced with `or ""` before .lower(); calling .lower() on
        # None directly (as before) raised an AttributeError and crashed the
        # request with a non-JSON HTTP 500 whenever Node was selected.
        primary_inbound_proto = str((primary_inbound or {}).get("protocol") or "").lower()
        primary_inbound_network = str((primary_inbound or {}).get("network") or "").lower()
        worker_selected = any(((INBOUNDS.get(iid) or {}).get("protocol") or "").lower() == "worker" for iid in inbound_ids)
        relay_default_id = find_default_tls_ws_inbound_id()
        relay_inbound_ids = [iid for iid in inbound_ids if _is_panel_relay_inbound(iid, INBOUNDS.get(iid))]
        relay_inbound_ids.sort(key=lambda i: 0 if i == relay_default_id else 1)
        relay_enabled = bool(relay_inbound_ids)

        if primary_inbound_proto == "worker" or worker_selected:
            # Managed Worker owns this exact route; never let a custom/legacy path diverge.
            path = f"/ws/{config_uuid}"
        elif primary_inbound_proto == "reality" and primary_inbound_network == "xhttp":
            # Native Xray XHTTP has one shared base path on the inbound. Xray
            # handles the per-session UUID suffix internally; never synthesize
            # /uuid here because it would diverge from xhttpSettings.path.
            path = str((primary_inbound.get("xhttp_settings") or {}).get("path") or "/").strip()
            if not path.startswith("/") or "?" in path or "#" in path:
                path = "/"
        elif primary_inbound_network == "xhttp":
            # FastAPI XHTTP relay uses a UUID-bearing route.
            path = f"/xhttp-siz10/stream-up/{config_uuid}"
        else:
            # Default WS TLS inbound uses /ws/{config_uuid}
            path = f"/ws/{config_uuid}"

        path = path_custom if path_custom else path
        if relay_default_id and relay_default_id in relay_inbound_ids:
            # Preserve the legacy TLS route when a user selected both managed WS defaults.
            path = f"/ws/{config_uuid}"
        proxy_bindings = {}
        for _iid in inbound_ids:
            _ib = INBOUNDS.get(_iid) or {}
            _pid = str(_ib.get("proxy_id") or "").strip()
            if _pid and _pid in PROXIES:
                proxy_bindings[_pid] = str(uuid.uuid4())

        USERS[user_id] = {
            "username": username,
            "password_hash": hash_password(password),
            "protocol": protocol,
            "traffic_limit_bytes": traffic_limit_bytes,
            "traffic_used_bytes": 0,
            "expire_at": expire_at,
            "concurrent_connections": concurrent_connections,
            "speed_limit_mbps": _parse_speed_limit_mbps(body.get("speed_limit_mbps")),
            "created_at": datetime.now().isoformat(),
            "status": "active",
            "server": server,
            "config_uuid": config_uuid,
            "subscription_uuid": subscription_uuid,
            "sni": sni,
            "proxy_ip": proxy_ip,
            "proxy_ips": proxy_ips,
            "proxy_ip_enabled": proxy_ip_enabled,
            "custom_ip_type": custom_ip_type,
            "custom_ip_inbounds": custom_ip_inbounds,
            "sni_spoof_v2box": sni_spoof_v2box,
            "inbound_id": inbound_id,
            "inbound_ids": inbound_ids,
            "proxy_bindings": proxy_bindings,
            "path": path,
            "transport_type": transport_type,
            "telegram_secret": (
                derive_secret_from_uuid(config_uuid)
                if any((INBOUNDS.get(_iid, {}).get("protocol") or "").lower() == "telegram" for _iid in inbound_ids)
                else ""
            ),
            "node_sync_password": secrets.token_urlsafe(18),
            "node_configs": {},
            "node_sync_state": {},
            "node_traffic": {},
            "node_traffic_used_bytes": 0,
        }
        _path = USERS[user_id].get("path", "").strip().lstrip("/")

    # Auto-create matching link so relay can find it
    async with LINKS_LOCK:
        link_xhttp = {}
        # Determine the link protocol based on transport_type for correct config generation
        # vless-ws for WS, xhttp-{mode} for XHTTP
        link_protocol = protocol
        if transport_type == "ws" or transport_type == "vless-ws":
            link_protocol = "vless-ws"
        elif transport_type == "xhttp":
            link_protocol = "xhttp-stream-up"  # default mode
        elif transport_type == "reality":
            link_protocol = "reality"
        elif transport_type == "worker":
            link_protocol = "worker"

        if transport_type == "xhttp":
            link_xhttp = {
                "xPaddingBytes": "100-1000",
                "mode": "auto",
                "scMaxEachPostBytes": "1000000",
            }
        LINKS[config_uuid] = {
            "label": username, "limit_bytes": traffic_limit_bytes, "used_bytes": 0,
            "created_at": datetime.now().isoformat(), "active": True, "expires_at": expire_at,
            "note": f"لینک کاربر {username}", "is_default": False, "sub_id": None,
            "protocol": "vless-ws" if relay_enabled else link_protocol,
            "transport_type": transport_type, "xhttp_settings": link_xhttp, "path": _path,
            "user_id": user_id, "inbound_id": inbound_id, "relay_enabled": relay_enabled,
            "relay_inbound_id": (relay_default_id if relay_default_id in relay_inbound_ids else (relay_inbound_ids[0] if relay_inbound_ids else None)),
            "relay_inbound_ids": relay_inbound_ids,
        }
        # Register uuid in PATH_INDEX for backward compat (old random-path clients)
        # config_uuid IS the path under /ws/{config_uuid}
        PATH_INDEX[config_uuid] = config_uuid
        if _path:
            PATH_INDEX[_path.lstrip("/")] = config_uuid
        for _pid, _proxy_cfg_uuid in proxy_bindings.items():
            _proxy = PROXIES.get(_pid)
            _proxy_iid = proxy_inbound_id(_pid)
            if not _proxy:
                continue
            _proxy_link = _proxy_config_link(USERS[user_id], user_id, _proxy, _proxy_cfg_uuid, _proxy_iid)
            LINKS[_proxy_cfg_uuid] = _proxy_link
            PATH_INDEX[str(_proxy_link.get("path") or "").lstrip("/")] = _proxy_cfg_uuid

    asyncio.create_task(save_state())
    log_activity("user", f"کاربر «{username}» با پروتکل {protocol} ساخته شد", "ok")
    # If the user picked the worker inbound, sync them to the worker so VLESS
    # auth + quotas work on the Cloudflare side too.
    if WORKER.get("connected") and inbound_ids:
        wid = next((i for i, ib in INBOUNDS.items() if (ib.get("protocol") or "").lower() == "worker"), None)
        if wid and wid in inbound_ids:
            asyncio.create_task(_worker_sync_users())
    # Generate and persist telegram_secret if user has a Telegram inbound
    if inbound_ids:
        has_tg = any(
            (INBOUNDS.get(i, {}).get("protocol") or "").lower() == "telegram"
            for i in inbound_ids
        )
        if has_tg:
            # telegram_proxy merged into main.py
            async with USERS_LOCK:
                u = USERS.get(user_id)
                if u:
                    current = str(u.get("telegram_secret") or "").strip().lower()
                    # mtprotoproxy 1.0.6 expects exactly 32 hex characters.
                    if not re.fullmatch(r"[0-9a-f]{32}", current):
                        u["telegram_secret"] = derive_secret_from_uuid(config_uuid)
            asyncio.create_task(save_state())
            # The inbound may have been created before this user existed.
            # Rebuild its secret list and restart the listener now.
            for _tg_iid in [i for i in inbound_ids if (INBOUNDS.get(i, {}).get("protocol") or "").lower() == "telegram"]:
                asyncio.create_task(_restart_telegram_proxy(_tg_iid))
    # Built-in Web Proxy inbound: assigning it mints this user's own secret.
    reconcile_web_proxy_secret(user_id, USERS.get(user_id) or {})
    # Reconcile the authoritative union of Node selections across all user inbounds.
    if _selected_node_ids_for_user(USERS[user_id]):
        asyncio.create_task(_sync_user_to_selected_nodes(user_id, dict(USERS[user_id])))
    host = SETTINGS.get("domain") or get_host()
    asyncio.create_task(_xray_apply())  # refresh Xray clients after user change
    return {
        "user_id": user_id,
        **USERS[user_id],
        "password_hash": None,
        "config_url": f"https://{host}/api/users/{user_id}/config",
        "qr_url": f"https://{host}/api/users/{user_id}/qr",
        "subscription_url": f"https://{host}/link/{USERS[user_id].get('config_uuid')}",
        "config": generate_user_config(user_id, USERS[user_id], inbound_id),
    }

@app.patch("/api/users/{user_id}/toggle")
async def toggle_user(user_id: str, _=Depends(require_auth)):
    """Enable or disable a user."""
    async with USERS_LOCK:
        u = USERS.get(user_id)
        if not u:
            raise HTTPException(status_code=404, detail="user not found")
        old = u.get("status", "active")
        if old == "disabled":
            u["status"] = "active"
        else:
            u["status"] = "disabled"
        new_status = u["status"]

    # Sync link active state
    config_uuid = u.get("config_uuid")
    async with LINKS_LOCK:
        if config_uuid and config_uuid in LINKS:
            LINKS[config_uuid]["active"] = (new_status == "active")
        for proxy_cfg_uuid in (u.get("proxy_bindings") or {}).values():
            if proxy_cfg_uuid in LINKS:
                LINKS[proxy_cfg_uuid]["active"] = (new_status == "active")

    asyncio.create_task(save_state())
    log_activity("user", f"کاربر «{u['username']}» {'غیرفعال' if new_status == 'disabled' else 'فعال'} شد", "ok" if new_status == "active" else "warn")
    # Reflect enable/disable on the worker side too.
    if WORKER.get("connected") and _user_uses_worker_inbound(u):
        asyncio.create_task(_worker_sync_users())
    if _selected_node_ids_for_user(u):
        asyncio.create_task(_sync_user_to_selected_nodes(user_id, dict(u)))
    return {"ok": True, "user_id": user_id, "status": new_status}

@app.patch("/api/users/{user_id}/reset")
async def reset_user_traffic(user_id: str, _=Depends(require_auth)):
    """Reset a user's traffic usage to zero."""
    async with USERS_LOCK:
        u = USERS.get(user_id)
        if not u:
            raise HTTPException(status_code=404, detail="user not found")
        u["traffic_used_bytes"] = 0
        username = u.get("username", user_id)
    # Reset the worker-side usage too, so the quota reflects the reset immediately.
    if WORKER.get("connected") and _user_uses_worker_inbound(u):
        asyncio.create_task(_worker_sync_users())
    for _tg_iid in [i for i in (u.get("inbound_ids") or []) if (INBOUNDS.get(i, {}).get("protocol") or "").lower() == "telegram"]:
        asyncio.create_task(_restart_telegram_proxy(_tg_iid))
    asyncio.create_task(save_state())
    if _selected_node_ids_for_user(u):
        asyncio.create_task(_sync_user_to_selected_nodes(user_id, dict(u), force_reset=True))
    log_activity("user", f"مصرف کاربر «{username}» ریست شد", "info")
    return {"ok": True, "user_id": user_id, "traffic_used_bytes": 0}

@app.patch("/api/users/{user_id}")
async def edit_user(user_id: str, request: Request, _=Depends(require_auth)):
    """Edit an existing user."""
    body = await request.json()
    new_proxy_links = {}
    stale_proxy_config_uuids = []
    stale_proxy_paths = []
    async with USERS_LOCK:
        if user_id not in USERS:
            raise HTTPException(status_code=404, detail="user not found")
        u = USERS[user_id]
        old_proxy_bindings = dict(u.get("proxy_bindings") or {})
        old_telegram_inbound_ids = {
            str(i) for i in (u.get("inbound_ids") or [])
            if (INBOUNDS.get(i, {}).get("protocol") or "").lower() == "telegram"
        }
        if "username" in body:
            _new_name = str(body["username"]).strip()[:40]
            if not _new_name:
                raise HTTPException(status_code=400, detail="Username cannot be empty")
            if any(oid != user_id and ou.get("username") == _new_name for oid, ou in USERS.items()):
                raise HTTPException(status_code=409, detail="Username already exists")
            u["username"] = _new_name
        if "traffic_limit_gb" in body:
            gb = float(body["traffic_limit_gb"])
            u["traffic_limit_bytes"] = int(gb * 1024**3) if gb > 0 else 0
        if "expire_days" in body:
            # Clamp: the edit form shows REMAINING days, so an already-expired
            # user can produce a negative number. Treating that as "unlimited"
            # would resurrect them with no expiry at all.
            days = max(0, int(body["expire_days"] or 0))
            u["expire_at"] = (datetime.now() + timedelta(days=days)).isoformat() if days > 0 else None
            if days > 0 and str(u.get("status") or "").lower() == "expired":
                # Admin deliberately extended a past-due account.
                u["status"] = "active"
        if "protocol" in body:
            p = str(body["protocol"]).lower()
            if p in USER_PROTOCOLS:
                u["protocol"] = p
        if "status" in body:
            _st = str(body["status"]).strip().lower()
            if _st == "inactive":
                _st = "disabled"
            if _st not in ("active", "disabled", "expired"):
                _st = "active"
            u["status"] = _st
        if "sni" in body:
            u["sni"] = str(body["sni"]).strip()
        if "path" in body:
            # Update PATH_INDEX when path changes. The exact default TLS+WS relay
            # always uses /ws/{config_uuid}, regardless of a custom legacy path.
            old_path = (u.get("path") or "").strip().lstrip("/")
            new_path = str(body["path"]).strip().lstrip("/")
            u["path"] = new_path
            if old_path:
                PATH_INDEX.pop(old_path, None)
            if new_path:
                PATH_INDEX[new_path] = u.get("config_uuid", user_id)
        if "transport_type" in body:
            u["transport_type"] = str(body["transport_type"]).strip().lower()
        if "concurrent_connections" in body:
            u["concurrent_connections"] = max(0, int(body["concurrent_connections"]))
        if "speed_limit_mbps" in body:
            u["speed_limit_mbps"] = _parse_speed_limit_mbps(body["speed_limit_mbps"])
            current_limiter = _USER_SPEED_LIMITERS.get(user_id)
            if current_limiter:
                current_limiter.rate_bytes_sec = (u["speed_limit_mbps"] * 1_000_000) / 8.0
        if "reset_traffic" in body and body["reset_traffic"]:
            u["traffic_used_bytes"] = 0
        if "custom_ip_type" in body:
            ct = str(body["custom_ip_type"] or "").strip().lower()
            u["custom_ip_type"] = ct if ct in _SCANNED_TYPES else ""
        if "sni_spoof_v2box" in body:
            u["sni_spoof_v2box"] = bool(body["sni_spoof_v2box"])
        if "fake_sni" in body:
            u["fake_sni"] = str(body["fake_sni"] or "").strip()
        if "spoof_ip" in body:
            u["spoof_ip"] = str(body["spoof_ip"] or "").strip()
        if "proxy_ip_enabled" in body:
            en = bool(body["proxy_ip_enabled"])
            u["proxy_ip_enabled"] = en and WORKER.get("connected")
        # proxy_country/proxy_countries removed - no longer used
        if "inbound_ids" in body:
            raw_ids = [str(x).strip() for x in (body["inbound_ids"] or []) if str(x).strip()]
            valid = [i for i in raw_ids if i in INBOUNDS]
            u["inbound_ids"] = valid
            if valid:
                u["inbound_id"] = valid[0]
            else:
                u.pop("inbound_id", None)
        # The inbound picker is the source of truth for proxy assignment.
        selected_proxy_ids = set()
        for _iid in (u.get("inbound_ids") or []):
            _pid = str((INBOUNDS.get(_iid) or {}).get("proxy_id") or "").strip()
            if _pid and _pid in PROXIES:
                selected_proxy_ids.add(_pid)
        new_proxy_bindings = {
            _pid: str(old_proxy_bindings.get(_pid) or uuid.uuid4())
            for _pid in selected_proxy_ids
        }
        u["proxy_bindings"] = new_proxy_bindings
        for _pid, _cfg in old_proxy_bindings.items():
            if _pid not in new_proxy_bindings or new_proxy_bindings[_pid] != _cfg:
                stale_proxy_config_uuids.append(str(_cfg))
        for _pid, _cfg in new_proxy_bindings.items():
            _proxy = PROXIES.get(_pid)
            if _proxy:
                new_proxy_links[_cfg] = _proxy_config_link(u, user_id, _proxy, _cfg, proxy_inbound_id(_pid))
        if u.get("inbound_id") and u["inbound_id"] not in (u.get("inbound_ids") or []):
            u["inbound_id"] = (u.get("inbound_ids") or [None])[0]
        # Ensure a Telegram secret exists whenever the edited user has a Telegram inbound.
        if any((INBOUNDS.get(i, {}).get("protocol") or "").lower() == "telegram" for i in (u.get("inbound_ids") or [])):
            # telegram_proxy merged into main.py
            cur_secret = str(u.get("telegram_secret") or "").strip().lower()
            if not re.fullmatch(r"[0-9a-f]{32}", cur_secret):
                u["telegram_secret"] = derive_secret_from_uuid(u.get("config_uuid", user_id))

        # Mint the Web Proxy secret on assignment, revoke it on unassignment.
        # Idempotent: it reads the stored assignment, so an unrelated edit can
        # neither mint a duplicate nor resurrect a revoked secret.
        reconcile_web_proxy_secret(user_id, u)

        # Keep the relay link exactly in sync with the selected inbound list.
        _relay_iid = find_default_tls_ws_inbound_id()
        _selected_iids = list(u.get("inbound_ids") or [])
        _relay_ids = [iid for iid in _selected_iids if _is_panel_relay_inbound(iid, INBOUNDS.get(iid))]
        _relay_ids.sort(key=lambda i: 0 if i == _relay_iid else 1)
        _relay_on = bool(_relay_ids)
        _link = LINKS.get(u.get("config_uuid"))
        if _link is not None:
            _link["user_id"] = user_id
            _link["inbound_id"] = (u.get("inbound_id") or (_selected_iids[0] if _selected_iids else None))
            _link["relay_enabled"] = _relay_on
            _link["relay_inbound_id"] = (_relay_iid if _relay_iid in _relay_ids else (_relay_ids[0] if _relay_ids else None))
            _link["relay_inbound_ids"] = _relay_ids
            if _relay_on:
                _link["protocol"] = "vless-ws"
                if _relay_iid and _relay_iid in _relay_ids:
                    _link["path"] = f"/ws/{u.get('config_uuid')}"
                    u["path"] = f"/ws/{u.get('config_uuid')}"
    if new_proxy_links or stale_proxy_config_uuids:
        async with LINKS_LOCK:
            for _cfg in stale_proxy_config_uuids:
                _old_link = LINKS.pop(_cfg, None)
                if _old_link and _old_link.get("path"):
                    stale_proxy_paths.append(str(_old_link["path"]).lstrip("/"))
            LINKS.update(new_proxy_links)
        for _path in stale_proxy_paths:
            PATH_INDEX.pop(_path, None)
        for _cfg, _link in new_proxy_links.items():
            PATH_INDEX[str(_link.get("path") or "").lstrip("/")] = _cfg
    # If the user uses the worker inbound, push updated volume/expiry to the worker.
    if WORKER.get("connected") and _user_uses_worker_inbound(u):
        asyncio.create_task(_worker_sync_users())
    if _selected_node_ids_for_user(u) or u.get("node_configs"):
        asyncio.create_task(_sync_user_to_selected_nodes(user_id, dict(u)))
    asyncio.create_task(save_state())
    new_telegram_inbound_ids = {
        str(i) for i in (u.get("inbound_ids") or [])
        if (INBOUNDS.get(i, {}).get("protocol") or "").lower() == "telegram"
    }
    # Restart all affected listeners, including a Telegram inbound the user
    # was removed from; otherwise the old secret remains live until reboot.
    for _tg_iid in sorted(old_telegram_inbound_ids | new_telegram_inbound_ids):
        asyncio.create_task(_restart_telegram_proxy(_tg_iid))
    asyncio.create_task(_xray_apply())
    return {"ok": True, "user_id": user_id}

@app.get("/api/users/config/{config_uuid}")
async def get_user_config_metadata(config_uuid: str, _=Depends(require_auth)):
    """Return non-secret config metadata, including per-Node generated configs."""
    async with USERS_LOCK:
        user = next((dict(u) for u in USERS.values() if str(u.get("config_uuid") or "") == str(config_uuid)), None)
    if user is None:
        raise HTTPException(status_code=404, detail="user not found")
    node_configs = dict(user.get("node_configs") or {})
    node_details = []
    for nid, cfg in node_configs.items():
        node = NODES.get(str(nid)) or {}
        node_details.append({
            "node_id": str(nid),
            "name": node.get("name") or str(nid),
            "country": node.get("country") or "",
            "country_code": node.get("country_code") or "",
            "country_flag": _node_country_flag(node),
            "public_ip": node.get("public_ip") or node.get("remote_ip") or "",
            "status": _node_status(node),
            "config": cfg,
            "sync": (user.get("node_sync_state") or {}).get(str(nid)) or {},
        })
    return {"ok": True, "config_uuid": config_uuid, "node_configs": node_configs, "nodes": node_details}


@app.get("/api/users/{user_id}")
async def get_user(user_id: str, auth=Depends(require_replication_auth)):
    """Get user details locally or a minimal traffic/config snapshot for a Node."""
    async with USERS_LOCK:
        target_id = user_id if user_id in USERS else next((uid for uid, u in USERS.items() if str(u.get("config_uuid") or "") == str(user_id)), None)
        if target_id is None:
            raise HTTPException(status_code=404, detail="user not found")
        u = dict(USERS[target_id])
    if auth.get("kind") == "api_key":
        return {
            "ok": True, "user_id": target_id, "username": u.get("username"),
            "config_uuid": u.get("config_uuid"), "status": u.get("status", "active"),
            "traffic_used_bytes": int(u.get("traffic_used_bytes") or 0),
            "traffic_limit_bytes": int(u.get("traffic_limit_bytes") or 0),
            "expire_at": u.get("expire_at"), "concurrent_connections": int(u.get("concurrent_connections") or 0),
        }
    u["user_id"] = target_id
    u["password_hash"] = None
    host = SETTINGS.get("domain") or get_host()
    u["config"] = generate_user_config(target_id, u, u.get("inbound_id"))
    u["config_url"] = f"https://{host}/api/users/{target_id}/config"
    u["qr_url"] = f"https://{host}/api/users/{target_id}/qr"
    u["subscription_url"] = f"https://{host}/link/{u.get('config_uuid')}"
    u["traffic_used_fmt"] = fmt_bytes(u.get("traffic_used_bytes", 0))
    u["traffic_limit_fmt"] = "∞" if u.get("traffic_limit_bytes", 0) == 0 else fmt_bytes(u.get("traffic_limit_bytes", 0))
    return u


async def _delete_user_from_nodes_after_local_delete(user: dict, node_ids: list[str]) -> dict:
    cuuid = str(user.get("config_uuid") or "")
    if not cuuid:
        return {"ok": True, "results": []}
    async with NODES_LOCK:
        nodes = {nid: dict(NODES[nid]) for nid in node_ids if nid in NODES}
    results = []
    for nid, node in nodes.items():
        ok, detail = await _remote_delete_user(node, cuuid)
        if not ok:
            _pending_delete_add(nid, cuuid, str(user.get("username") or ""))
        else:
            _pending_delete_remove(nid, cuuid)
        results.append({"node_id": nid, "ok": ok, "detail": detail})
    await save_state()
    return {"ok": True, "results": results}


@app.delete("/api/users/{user_id}")
async def delete_user(user_id: str, auth=Depends(require_replication_auth)):
    """Delete a user locally and best-effort from every previously-synced Node."""
    async with USERS_LOCK:
        target_uid = user_id if user_id in USERS else next((uid for uid, u in USERS.items() if str(u.get("config_uuid") or "") == str(user_id)), None)
        if target_uid is None:
            raise HTTPException(status_code=404, detail="user not found")
        u = dict(USERS[target_uid])
        username = u.get("username", target_uid)
        config_uuid = u.get("config_uuid")
        proxy_config_uuids = [str(x) for x in (u.get("proxy_bindings") or {}).values() if str(x)]
        node_ids = set(str(x) for x in (u.get("node_configs") or {}).keys())
        node_ids.update(_selected_node_ids_for_user(u))
        telegram_inbound_ids = [
            str(i) for i in (u.get("inbound_ids") or [])
            if (INBOUNDS.get(i, {}).get("protocol") or "").lower() == "telegram"
        ]
        if auth.get("kind") == "api_key":
            # A remote Node deletion must not cascade back to this panel's other Nodes.
            node_ids = set()
        old_path = (u.get("path") or "").strip().lstrip("/")
        if old_path:
            PATH_INDEX.pop(old_path, None)
        if config_uuid:
            PATH_INDEX.pop(config_uuid, None)
        USERS.pop(target_uid, None)
    _USER_SPEED_LIMITERS.pop(target_uid, None)
    iid = find_web_proxy_inbound_id()
    if iid:
        _web_proxy_secret_map(iid).pop(str(target_uid), None)
    # Access ends at delete time: kill any live relay this user was running.
    asyncio.create_task(invalidate_web_proxy_user(target_uid, "user_deleted"))
    stale_paths = []
    async with LINKS_LOCK:
        for cfg_uuid in ([str(config_uuid)] if config_uuid else []) + proxy_config_uuids:
            old_link = LINKS.pop(cfg_uuid, None)
            if old_link and old_link.get("path"):
                stale_paths.append(str(old_link["path"]).lstrip("/"))
    for stale_path in stale_paths:
        PATH_INDEX.pop(stale_path, None)
    for cfg_uuid in proxy_config_uuids:
        PATH_INDEX.pop(cfg_uuid, None)
    if auth.get("kind") == "session" and config_uuid:
        # Best-effort remote cleanup; local deletion never waits for remote success.
        asyncio.create_task(_delete_user_from_nodes_after_local_delete(dict(u), list(node_ids)))
    if WORKER.get("connected") and _user_uses_worker_inbound(u):
        asyncio.create_task(_worker_sync_users())
    # Remove the deleted user's MTProxy secret from the live listener immediately.
    for _tg_iid in telegram_inbound_ids:
        asyncio.create_task(_restart_telegram_proxy(_tg_iid))
    asyncio.create_task(save_state())
    asyncio.create_task(_xray_apply())
    log_activity("user", f"کاربر «{username}» حذف شد", "err")
    return {"ok": True, "deleted": target_uid, "config_uuid": config_uuid}

@app.get("/api/users/{user_id}/config")
async def get_user_config(user_id: str, _=Depends(require_auth)):
    """Return the protocol config string for a user."""
    async with USERS_LOCK:
        u = USERS.get(user_id)
        if not u:
            raise HTTPException(status_code=404, detail="user not found")
        _selected = list(u.get("inbound_ids") or [])
        _default = find_default_tls_ws_inbound_id()
        _config_iid = _default if _default in _selected else (u.get("inbound_id") if u.get("inbound_id") in _selected else (_selected[0] if _selected else u.get("inbound_id")))
        config = generate_user_config(user_id, u, _config_iid)
        username = u.get("username")
        protocol = u.get("protocol")
    host = SETTINGS.get("domain") or get_host()
    return {
        "user_id": user_id,
        "username": username,
        "protocol": protocol,
        "config": config,
        "config_url": f"https://{host}/api/users/{user_id}/config",
        "qr_url": f"https://{host}/api/users/{user_id}/qr",
        "subscription_url": f"https://{host}/link/{u.get('config_uuid')}",
    }

@app.get("/api/users/{user_id}/qr")
async def get_user_qr(user_id: str, _=Depends(require_auth)):
    """Return a QR code PNG for the user's subscription URL (domain/link/uuid)."""
    if not QR_AVAILABLE:
        raise HTTPException(status_code=501, detail="QR code generation not available (install qrcode and Pillow)")

    async with USERS_LOCK:
        u = USERS.get(user_id)
        if not u:
            raise HTTPException(status_code=404, detail="user not found")
        config_uuid = u.get("config_uuid", "")
        username = u.get("username", user_id)

    if not config_uuid:
        raise HTTPException(status_code=404, detail="user has no config_uuid")

    host = SETTINGS.get("domain") or get_host()
    sub_url = f"https://{host}/link/{config_uuid}"

    qr = qrcode.QRCode(version=1, box_size=10, border=4, error_correction=qrcode.constants.ERROR_CORRECT_M)
    qr.add_data(sub_url)
    qr.make(fit=True)
    img = qr.make_image(fill_color="black", back_color="white")
    buf = io.BytesIO()
    img.save(buf, format="PNG")
    buf.seek(0)
    return Response(content=buf.getvalue(), media_type="image/png",
                    headers={"Content-Disposition": f"inline; filename={username}.png"})

@app.get("/api/users/{user_id}/subscription")
async def get_user_subscription(user_id: str, _=Depends(require_auth)):
    """Return the subscription URL for a user."""
    host = SETTINGS.get("domain") or get_host()
    async with USERS_LOCK:
        u = USERS.get(user_id)
        if not u:
            raise HTTPException(status_code=404, detail="user not found")
        sub_uuid = u.get("config_uuid") or u.get("subscription_uuid")
        username = u.get("username")

    if not sub_uuid:
        raise HTTPException(status_code=404, detail="no subscription configured")

    selected_ids = list(u.get("inbound_ids") or [])
    configs = []
    for iid in selected_ids:
        if is_node_control_inbound(iid):
            continue
        cfg = generate_user_config(user_id, u, iid)
        if cfg:
            configs.append(cfg)
    configs.extend(node_subscription_configs(u))
    try:
        configs.extend(_tm_subscription_configs(u, selected_ids))
    except Exception as exc:
        logger.warning("TM subscription configs failed user=%s: %s", u.get("username", user_id), exc)
    if not configs:
        fallback_iid = find_default_tls_ws_inbound_id() if find_default_tls_ws_inbound_id() in selected_ids else (u.get("inbound_id") if u.get("inbound_id") and not is_node_control_inbound(u.get("inbound_id")) else None)
        cfg = generate_user_config(user_id, u, fallback_iid) if fallback_iid else ""
        if cfg:
            configs.append(cfg)
    content = base64.b64encode("\n".join(configs).encode()).decode()

    return {
        "user_id": user_id,
        "username": username,
        "subscription_uuid": sub_uuid,
        "subscription_url": f"https://{host}/link/{sub_uuid}",
        "encoded_config": content,
        "configs": configs,
    }


# ── Public sub page ───────────────────────────────────────────────────────────
@app.get("/p/{uuid_key}", response_class=HTMLResponse)
async def public_sub_page(uuid_key: str, request: Request):
    from public_page import get_public_page_html
    async with SUBS_LOCK:
        sub = next(({"sub_id": sid, **s} for sid, s in SUBS.items() if s.get("uuid_key") == uuid_key), None)
    if not sub:
        return HTMLResponse("<h2 style='font-family:sans-serif;padding:40px'>گروه پیدا نشد</h2>", status_code=404)
    return HTMLResponse(content=get_public_page_html(uuid_key))

@app.get("/api/public/sub/{uuid_key}")
async def public_sub_data(uuid_key: str, request: Request):
    async with SUBS_LOCK:
        sub_entry = next(((sid, s) for sid, s in SUBS.items() if s.get("uuid_key") == uuid_key), None)
    if not sub_entry:
        raise HTTPException(status_code=404, detail="not found")
    sub_id, sub = sub_entry

    has_pw = sub.get("password_hash") is not None
    if has_pw:
        pw = request.query_params.get("pw", "")
        if hash_password(pw) != sub["password_hash"]:
            return JSONResponse({"locked": True, "name": sub["name"]})

    host = SETTINGS.get("domain") or get_host()
    link_ids = sub.get("link_ids", [])
    async with LINKS_LOCK:
        snap = dict(LINKS)

    links_out = []
    active_conns = 0
    for lid in link_ids:
        link = snap.get(lid)
        if not link:
            continue
        allowed = is_link_allowed(link)
        conn_count = sum(1 for c in connections.values() if c.get("uuid") == lid)
        active_conns += conn_count
        proto = link.get("protocol", DEFAULT_PROTOCOL)
        links_out.append({
            "uuid": lid,
            "label": link["label"],
            "active": allowed,
            "protocol": proto,
            "used_bytes": link.get("used_bytes", 0),
            "used_fmt": fmt_bytes(link.get("used_bytes", 0)),
            "limit_bytes": link.get("limit_bytes", 0),
            "limit_fmt": "∞" if link.get("limit_bytes", 0) == 0 else fmt_bytes(link["limit_bytes"]),
            "expires_at": link.get("expires_at"),
            "vless_link": generate_vless_link(lid, host, remark=f"Spider-{link['label']}", protocol=proto),
            "sub_url": f"https://{host}/link/{lid}",
            "connections": conn_count,
        })

    total_used = sum(l["used_bytes"] for l in links_out)
    return {
        "locked": False,
        "name": sub["name"],
        "desc": sub.get("desc", ""),
        "sub_url": f"https://{host}/sub-group/{uuid_key}",
        "active_connections": active_conns,
        "total_used_fmt": fmt_bytes(total_used),
        "links": links_out,
    }

# ── HTML Pages (SPA) ───────────────────────────────────────────────────────
import os as _os
_STATIC_DIR = _os.path.join(_os.path.dirname(_os.path.abspath(__file__)), "static")
_os.makedirs(_STATIC_DIR, exist_ok=True)

# Serve static assets (mp3/png/jpg/index.html for the SPA). This was missing, so
# the panel music + background images 404'd.
app.mount("/static", StaticFiles(directory=_STATIC_DIR), name="static")

@app.get("/login", response_class=HTMLResponse)
async def login_page(request: Request):
    if await is_valid_session(request.cookies.get(SESSION_COOKIE)):
        return RedirectResponse(url="/spider")
    return FileResponse(_os.path.join(_STATIC_DIR, "login.html"))

@app.get("/dashboard", response_class=HTMLResponse)
async def dashboard_redirect(request: Request):
    return RedirectResponse(url="/spider")

@app.get("/spider", response_class=HTMLResponse)
async def spider_panel(request: Request):
    if not await is_valid_session(request.cookies.get(SESSION_COOKIE)):
        return RedirectResponse(url="/login")
    await ensure_default_link()
    return FileResponse(_os.path.join(_STATIC_DIR, "index.html"))


# ══════════════════════════════════════════════════════════════════════════════
# USER SUBSCRIPTION DATA API (Public, UUID only)
# ══════════════════════════════════════════════════════════════════════════════

@app.get("/api/sub/{uuid_key}")
async def api_user_sub(uuid_key: str):
    """Return public subscription data by config UUID only."""
    return await _build_subscription_data_by_uuid(uuid_key)


@app.get("/api/sub/{uuid_key}/qr")
async def sub_qr(uuid_key: str, cfg: str = ""):
    """Public QR code for a UUID-only subscription."""
    if not QR_AVAILABLE:
        raise HTTPException(status_code=501, detail="qr code generation not available")

    uid, user = await _find_user_by_config_uuid(uuid_key)
    if not user:
        raise HTTPException(status_code=404, detail="subscription not found")

    configs_data = await _build_subscription_data_by_uuid(uuid_key)
    qr_data = f"{SETTINGS.get('domain') or get_host()}/link/{uuid_key}"
    if cfg and cfg == uuid_key:
        qr_data = f"https://{SETTINGS.get('domain') or get_host()}/link/{uuid_key}"
    elif cfg and cfg.isdigit():
        idx = int(cfg)
        real_cfgs = [c for c in configs_data.get("configs", []) if c and "%F0%9F%93%8A" not in c]
        if 0 <= idx < len(real_cfgs):
            qr_data = real_cfgs[idx]

    qr = qrcode.QRCode(
        version=1,
        box_size=8,
        border=3,
        error_correction=qrcode.constants.ERROR_CORRECT_M,
    )
    qr.add_data(qr_data if qr_data.startswith("http") else str(qr_data))
    qr.make(fit=True)
    img = qr.make_image(fill_color="black", back_color="white")
    buf = io.BytesIO()
    img.save(buf, format="PNG")
    buf.seek(0)
    return Response(content=buf.getvalue(), media_type="image/png")


# ══════════════════════════════════════════════════════════════════════════════
# TOOLS - Reality Settings
# ══════════════════════════════════════════════════════════════════════════════


@app.get("/api/tools/settings")
async def get_global_settings(_=Depends(require_auth)):
    """Get global panel settings."""
    host = get_host()
    async with SETTINGS_LOCK:
        reality = SETTINGS.get("reality", {})
    return {
        "domain": SETTINGS.get("domain", host),
        "default_path": SETTINGS.get("default_path", "/"),
        "default_transport": SETTINGS.get("default_transport", "ws"),
        "enabled_protocols": SETTINGS.get("enabled_protocols", ["vless", "vmess", "trojan", "reality"]),
        "reality": reality,
        "domain_history": reality.get("domain_history", []),
        "xhttp_mode": SETTINGS.get("xhttp_mode", True),
        "websocket_mode": SETTINGS.get("websocket_mode", True),
        "default_connection_mode": SETTINGS.get("default_connection_mode", "ws"),
        "bg_login": SETTINGS.get("bg_login", ""),
        "bg_dashboard": SETTINGS.get("bg_dashboard", ""),
        "bg_sub": SETTINGS.get("bg_sub", ""),
        "panel_audio": SETTINGS.get("panel_audio", ""),
        "panel_audio_enabled": SETTINGS.get("panel_audio_enabled", False),
    }

@app.post("/api/tools/settings")
async def set_global_settings(request: Request, _=Depends(require_auth)):
    """Save global panel settings."""
    body = await request.json()
    async with SETTINGS_LOCK:
        if "domain" in body:
            domain_val = str(body["domain"]).strip()
            if domain_val:
                # A public panel domain must be a real DNS name or globally
                # routable IP. Do not allow localhost/internal values into state.
                ep = _normalize_public_endpoint(domain_val)
                if not ep:
                    raise HTTPException(
                        status_code=400,
                        detail="domain must be a public hostname or globally routable IP",
                    )
                # Keep the normalized endpoint cache aligned with the manual value.
                _apply_public_endpoint(ep, "manual:settings")
                SETTINGS["domain"] = ep["host"]
                SETTINGS["domain_source"] = "manual"
                # update domain history in reality too
                reality = SETTINGS.get("reality", {})
                history = reality.get("domain_history", [])
                if domain_val in history:
                    history.remove(domain_val)
                history.insert(0, domain_val)
                reality["domain_history"] = history[:20]
                SETTINGS["reality"] = reality
        if "default_path" in body:
            SETTINGS["default_path"] = str(body["default_path"]).strip()
        if "default_transport" in body:
            val = str(body["default_transport"]).strip()
            if val in ("ws", "xhttp", "tcp"):
                SETTINGS["default_transport"] = val
        if "enabled_protocols" in body:
            SETTINGS["enabled_protocols"] = body["enabled_protocols"]
        if "xhttp_mode" in body:
            SETTINGS["xhttp_mode"] = bool(body["xhttp_mode"])
        if "websocket_mode" in body:
            SETTINGS["websocket_mode"] = bool(body["websocket_mode"])
        if "default_connection_mode" in body:
            val = str(body["default_connection_mode"]).strip()
            if val in ("ws", "xhttp", "tcp"):
                SETTINGS["default_connection_mode"] = val
    asyncio.create_task(save_state())
    log_activity("settings", "تنظیمات کلی ذخیره شد", "ok")
    return {"ok": True}


# ══════════════════════════════════════════════════════════════════════════════
# ADVANCED SETTINGS SYSTEM
# ══════════════════════════════════════════════════════════════════════════════

@app.get("/api/settings")
async def get_settings(_=Depends(require_auth)):
    """Return all settings, masking the security token."""
    async with SETTINGS_LOCK:
        s = dict(SETTINGS)
        masked = _get_panel_api_key_sync()
        s["panel_api_key"] = masked[:8] + "********" if masked else ""
        s["security_token"] = s["panel_api_key"]
    s["public_endpoint"] = get_public_endpoint()
    return s


@app.post("/api/settings")
async def update_settings(request: Request, _=Depends(require_auth)):
    """Update settings from any subset of fields."""
    body = await request.json()
    allowed_keys = {
        "websocket_mode", "xhttp_mode", "default_connection_mode",
        "max_ip_per_user", "bandwidth_limit_mbps", "live_monitoring",
        "auto_ip_rotation", "server_ip", "country", "country_code", "country_flag",
    }
    async with SETTINGS_LOCK:
        for k, v in body.items():
            if k in allowed_keys:
                if k == "max_ip_per_user" and isinstance(v, (int, float)):
                    SETTINGS[k] = int(v)
                elif k == "bandwidth_limit_mbps" and isinstance(v, (int, float)):
                    SETTINGS[k] = int(v)
                elif k == "default_connection_mode" and isinstance(v, str):
                    if v in ("ws", "xhttp", "tcp"):
                        SETTINGS[k] = v
                elif isinstance(v, bool):
                    SETTINGS[k] = v
    asyncio.create_task(save_state())
    log_activity("settings", "تنظیمات پیشرفته به‌روزرسانی شد", "info")
    async with SETTINGS_LOCK:
        s = dict(SETTINGS)
        masked = _get_panel_api_key_sync()
        s["panel_api_key"] = masked[:8] + "********" if masked else ""
        s["security_token"] = s["panel_api_key"]
    return {"ok": True, "settings": s}


# ══════════════════════════════════════════════════════════════════════════════
# SERVER EDIT AND DEFAULT TLS+WS CONFIG OPTIONS

def _normalize_config_address(raw: str) -> str:
    value = str(raw or "").strip()
    if value.startswith("[") and value.endswith("]"):
        value = value[1:-1]
    if not value or len(value) > 253 or any(ch.isspace() for ch in value) or any(ch in value for ch in "/?#@"):
        raise HTTPException(status_code=400, detail="Enter a hostname or IP address only")
    try:
        return str(ipaddress.ip_address(value))
    except ValueError:
        pass
    labels = value.rstrip(".").split(".")
    if not labels or any(not re.fullmatch(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?", label) for label in labels):
        raise HTTPException(status_code=400, detail="Enter a valid hostname or IP address")
    return value.rstrip(".").lower()


def _normalize_spoof_sni(raw) -> str:
    """The fake SNI sent by the client — a plain hostname, no scheme or path."""
    value = str(raw or "").strip()
    if not value:
        raise HTTPException(status_code=400, detail="Spoof SNI is required")
    if len(value) > 253 or any(ch.isspace() for ch in value) or any(ch in value for ch in "/?#@"):
        raise HTTPException(status_code=400, detail="Enter a hostname for the spoof SNI")
    labels = value.rstrip(".").split(".")
    if not labels or any(not re.fullmatch(r"[A-Za-z0-9](?:[A-Za-z0-9-]{0,61}[A-Za-z0-9])?", label) for label in labels):
        raise HTTPException(status_code=400, detail="Enter a valid hostname for the spoof SNI")
    return value.rstrip(".").lower()


def _normalize_spoof_ip(raw) -> str:
    """The spoof target must be a literal IP address — not a hostname."""
    value = str(raw or "").strip().strip("[]")
    if not value:
        raise HTTPException(status_code=400, detail="Spoof IP is required")
    try:
        return str(ipaddress.ip_address(value))
    except ValueError:
        raise HTTPException(status_code=400, detail="Enter a valid IPv4 or IPv6 address for the spoof IP")


async def _panel_domain_ipv6() -> str:
    domain = _safe_host(SETTINGS.get("domain"), get_host()).strip().strip("[]")
    if not domain:
        raise HTTPException(status_code=400, detail="Panel domain is not configured")
    try:
        ip = ipaddress.ip_address(domain)
        if ip.version == 6:
            return str(ip)
        raise HTTPException(status_code=400, detail="Panel domain is IPv4 and has no IPv6 address")
    except ValueError:
        pass
    loop = asyncio.get_running_loop()
    try:
        records = await loop.getaddrinfo(domain, None, family=socket.AF_INET6, type=socket.SOCK_STREAM)
    except OSError:
        records = []
    for record in records:
        candidate = str(record[4][0]).split("%", 1)[0]
        try:
            if ipaddress.ip_address(candidate).version == 6:
                return candidate
        except ValueError:
            continue
    raise HTTPException(status_code=404, detail="No IPv6 AAAA address is available for the panel domain")


@app.get("/api/help/settings")
async def get_help_settings(_=Depends(require_auth)):
    async with SETTINGS_LOCK:
        return {
            "address_override": str(SETTINGS.get("default_tls_ws_address_override") or ""),
            "address_mode": str(SETTINGS.get("default_tls_ws_address_mode") or "panel"),
            "ech_enabled": bool(SETTINGS.get("default_tls_ws_ech_enabled")),
            "ech_preset": _selected_ech_preset(),
            "ff_enabled": bool(SETTINGS.get("default_tls_ws_ff_enabled")),
            "spoof_enabled": bool(SETTINGS.get("default_tls_ws_spoof_enabled")),
            "spoof_sni": str(SETTINGS.get("default_tls_ws_spoof_sni") or _SPOOF_DEFAULT_SNI),
            "spoof_ip": str(SETTINGS.get("default_tls_ws_spoof_ip") or _SPOOF_DEFAULT_IP),
        }


@app.post("/api/help/settings")
async def update_help_settings(request: Request, _=Depends(require_auth)):
    body = await request.json()
    mode = str(body.get("address_mode") or "").strip().lower()
    address = None
    if mode == "chatgpt":
        address = "chatgpt.com"
    elif mode == "custom":
        address = _normalize_config_address(body.get("address"))
    elif mode == "panel_ipv6":
        address = await _panel_domain_ipv6()
    elif mode == "panel":
        address = ""
    elif mode:
        raise HTTPException(status_code=400, detail="Unknown address mode")

    async with SETTINGS_LOCK:
        if address is not None:
            SETTINGS["default_tls_ws_address_override"] = address
            SETTINGS["default_tls_ws_address_mode"] = mode
        if "ech_enabled" in body:
            SETTINGS["default_tls_ws_ech_enabled"] = bool(body["ech_enabled"])
        if "ech_preset" in body:
            ech_preset = str(body.get("ech_preset") or "").strip()
            if ech_preset not in _ECH_PRESETS:
                raise HTTPException(status_code=400, detail="Unknown ECH preset")
            SETTINGS["default_tls_ws_ech_preset"] = ech_preset
        if "ff_enabled" in body:
            SETTINGS["default_tls_ws_ff_enabled"] = bool(body["ff_enabled"])
        if "spoof_enabled" in body:
            SETTINGS["default_tls_ws_spoof_enabled"] = bool(body["spoof_enabled"])
        # The spoof SNI is a hostname; the spoof IP must be a literal address.
        # Both are validated on save so a bad value can never reach a config URI.
        if "spoof_sni" in body:
            SETTINGS["default_tls_ws_spoof_sni"] = _normalize_spoof_sni(body.get("spoof_sni"))
        if "spoof_ip" in body:
            SETTINGS["default_tls_ws_spoof_ip"] = _normalize_spoof_ip(body.get("spoof_ip"))
        saved = {
            "address_override": str(SETTINGS.get("default_tls_ws_address_override") or ""),
            "address_mode": str(SETTINGS.get("default_tls_ws_address_mode") or "panel"),
            "ech_enabled": bool(SETTINGS.get("default_tls_ws_ech_enabled")),
            "ech_preset": _selected_ech_preset(),
            "ff_enabled": bool(SETTINGS.get("default_tls_ws_ff_enabled")),
            "spoof_enabled": bool(SETTINGS.get("default_tls_ws_spoof_enabled")),
            "spoof_sni": str(SETTINGS.get("default_tls_ws_spoof_sni") or _SPOOF_DEFAULT_SNI),
            "spoof_ip": str(SETTINGS.get("default_tls_ws_spoof_ip") or _SPOOF_DEFAULT_IP),
        }
    await save_state()
    return {"ok": True, **saved}


# BACKUP / RESTORE - full SpiderPanel state
# ══════════════════════════════════════════════════════════════════════════════

BACKUP_VERSION = 2
BACKUP_MAX_BYTES = 25 * 1024 * 1024


def _build_backup_payload() -> dict:
    """Build a portable JSON backup from the live in-memory state.

    This intentionally mirrors save_state() so a downloaded backup can restore
    the same entities without depending on the on-disk DATA_FILE being present.
    Scanner saved results are included as well because they live outside the
    main JSON state file.
    """
    panel_key = _get_panel_api_key_sync()
    server_info = {
        "public_ip": str(SETTINGS.get("server_ip") or ""),
        "country": str(SETTINGS.get("country") or ""),
        "country_code": str(SETTINGS.get("country_code") or "").upper(),
        "country_flag": str(SETTINGS.get("country_flag") or "🌐"),
        "detected_at": SETTINGS.get("server_info_detected_at") or None,
    }
    return {
        "backup_format": "SpiderPanel",
        "backup_version": BACKUP_VERSION,
        "created_at": datetime.now().isoformat(),
        "state": {
            "links": dict(LINKS),
            "users": dict(USERS),
            "subs": dict(SUBS),
            "settings": dict(SETTINGS),
            "panel_api_key": panel_key,
            "server_info": server_info,
            "groups": dict(GROUPS),
            "inbounds": dict(INBOUNDS),
            "ip_pool": list(IP_POOL),
            "ip_blacklist": list(IP_BLACKLIST),
            "worker": dict(WORKER),
            "nodes": dict(NODES),
            "pending_node_deletions": dict(PENDING_NODE_DELETIONS),
            "bot_orders": dict(BOT_ORDERS),
            "password_hash": AUTH.get("password_hash", ""),
            "saved_secret": CONFIG.get("secret", ""),
        },
        "scanner_saved": {
            ctype: _read_scanned_ips(ctype) for ctype in sorted(_SCANNED_TYPES)
        },
    }


def _validate_backup_payload(payload: dict) -> dict:
    """Validate and normalize both v2 backups and legacy state-file backups."""
    if not isinstance(payload, dict):
        raise HTTPException(status_code=400, detail="فایل بکاپ معتبر نیست")

    state = payload.get("state") if isinstance(payload.get("state"), dict) else payload
    if not isinstance(state, dict):
        raise HTTPException(status_code=400, detail="ساختار فایل بکاپ نامعتبر است")

    # Require a meaningful SpiderPanel state marker so arbitrary JSON cannot be
    # accidentally imported over a live installation.
    required_any = ("users", "settings", "links", "inbounds", "groups", "worker")
    if not any(k in state for k in required_any):
        raise HTTPException(status_code=400, detail="این فایل بکاپ SpiderPanel نیست")

    # Keep only the expected container/value shapes. Individual records remain
    # intentionally schema-compatible with older panel versions.
    dict_fields = ("links", "users", "subs", "settings", "groups", "inbounds", "worker", "nodes", "pending_node_deletions", "bot_orders")
    for key in dict_fields:
        if key in state and not isinstance(state.get(key), dict):
            raise HTTPException(status_code=400, detail=f"فیلد {key} در بکاپ نامعتبر است")
    list_fields = ("ip_pool", "ip_blacklist")
    for key in list_fields:
        if key in state and not isinstance(state.get(key), list):
            raise HTTPException(status_code=400, detail=f"فیلد {key} در بکاپ نامعتبر است")

    return state


@app.get("/api/settings/backup")
async def download_backup(_=Depends(require_auth)):
    """Download the complete current SpiderPanel state as a JSON file."""
    payload = _build_backup_payload()
    body = json.dumps(payload, ensure_ascii=False, indent=2).encode("utf-8")
    filename = "spider-panel-backup-" + datetime.now().strftime("%Y-%m-%d-%H-%M-%S") + ".json"
    return Response(
        content=body,
        media_type="application/json; charset=utf-8",
        headers={
            "Content-Disposition": f'attachment; filename="{filename}"',
            "Cache-Control": "no-store",
        },
    )


@app.post("/api/settings/restore")
async def restore_backup(request: Request, _=Depends(require_auth)):
    """Restore a downloaded SpiderPanel JSON backup atomically."""
    form = await request.form()
    file = form.get("file")
    if not file or not hasattr(file, "read"):
        raise HTTPException(status_code=400, detail="فایل بکاپ انتخاب نشده است")

    raw = await file.read()
    if not raw:
        raise HTTPException(status_code=400, detail="فایل بکاپ خالی است")
    if len(raw) > BACKUP_MAX_BYTES:
        raise HTTPException(status_code=413, detail="حجم فایل بکاپ بیشتر از حد مجاز است (حداکثر 25MB)")

    try:
        payload = json.loads(raw.decode("utf-8-sig"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise HTTPException(status_code=400, detail=f"فایل بکاپ JSON معتبر نیست: {exc}")

    state = _validate_backup_payload(payload)

    # Do not mutate live state until the backup has been fully parsed and
    # validated. The disk write is also atomic so a failed restore cannot leave
    # a half-written spider_state.json.
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    current_bytes = None
    if DATA_FILE.exists():
        try:
            current_bytes = DATA_FILE.read_bytes()
        except Exception:
            current_bytes = None

    normalized = dict(state)
    normalized.setdefault("saved_at", datetime.now().isoformat())
    tmp = DATA_FILE.with_name(DATA_FILE.name + ".restore.tmp")
    try:
        tmp.write_text(json.dumps(normalized, ensure_ascii=False, indent=2), encoding="utf-8")
        try:
            os.chmod(tmp, 0o600)
        except Exception:
            pass
        tmp.replace(DATA_FILE)

        # Clear then reload so omitted optional fields from older backups do not
        # leave stale current-install data behind.
        LINKS.clear(); SUBS.clear(); USERS.clear(); GROUPS.clear(); INBOUNDS.clear()
        NODES.clear(); PENDING_NODE_DELETIONS.clear(); BOT_ORDERS.clear()
        IP_POOL.clear(); IP_BLACKLIST.clear(); WORKER.clear(); SETTINGS.clear()
        await load_state()

        # Restore scanner results that are stored as separate text files.
        scanner_saved = payload.get("scanner_saved", {}) if isinstance(payload, dict) else {}
        if not isinstance(scanner_saved, dict):
            scanner_saved = {}
        for ctype in _SCANNED_TYPES:
            entries = scanner_saved.get(ctype, [])
            if isinstance(entries, list):
                _save_scanned_ips(ctype, [str(x) for x in entries], replace=True)
    except HTTPException:
        if tmp.exists():
            tmp.unlink(missing_ok=True)
        raise
    except Exception as exc:
        if tmp.exists():
            tmp.unlink(missing_ok=True)
        # Best-effort rollback of the state file if writing/reloading failed.
        if current_bytes is not None:
            try:
                DATA_FILE.write_bytes(current_bytes)
            except Exception:
                pass
        logger.exception("Backup restore failed")
        raise HTTPException(status_code=500, detail=f"بازیابی بکاپ ناموفق بود: {exc}")

    await save_state()
    log_activity("settings", "بکاپ با موفقیت بازیابی شد", "ok")
    return {"ok": True, "detail": "بکاپ با موفقیت بازیابی شد"}

# ── Panel self-update (Settings → «بروزرسانی پنل») ───────────────────────────
# The UI POSTs /api/settings/update then polls /api/settings/update/status for
# a running log. The update is a *non-destructive overlay*: the branch tarball
# is laid over the panel directory, runtime state (data/), user uploads and VCS
# metadata are never touched, and every file we are about to replace is first
# copied into data/backups/update-<ts>/ so it can be rolled back by hand.
UPDATE_REPO = os.environ.get("UPDATE_REPO", "")
UPDATE_BRANCH = os.environ.get("UPDATE_BRANCH", "main")
UPDATE_SKIP_DIRS = {"data", ".git", "__pycache__", ".venv", "venv", "node_modules",
                    ".pytest_cache", ".mypy_cache", ".claude"}
UPDATE_SKIP_PREFIXES = ("static/img/", "static/musix/", "data/backups/")
UPDATE_LOG_MAX = 500

PANEL_UPDATE: dict = {
    "running": False, "done": False, "success": False,
    "log": [], "started_at": "", "finished_at": "",
    "files_changed": 0, "current": "", "latest": "",
}


@app.post("/api/settings/security-token/rotate")
async def rotate_security_token(_=Depends(require_auth)):
    """Legacy alias for SpiderPanel API-key regeneration."""
    return await regenerate_panel_api_key()


# ══════════════════════════════════════════════════════════════════════════════
# REMOTE NODES — real SpiderPanel-to-SpiderPanel replication
# ══════════════════════════════════════════════════════════════════════════════

def _get_panel_api_key_sync() -> str:
    key = str(SETTINGS.get("panel_api_key") or SETTINGS.get("security_token") or "").strip()
    if not key:
        key = "spdr_" + secrets.token_urlsafe(24)
        SETTINGS["panel_api_key"] = key
        SETTINGS["security_token"] = key
    return key


def _normalize_node_key(value: str) -> str:
    key = str(value or "").strip()
    if key and not key.startswith("spdr_"):
        return "spdr_" + key
    return key


def _normalize_node_base_url(domain: str) -> str:
    """Normalize a remote SpiderPanel URL and enforce HTTPS except localhost."""
    from urllib.parse import urlsplit, urlunsplit
    raw = str(domain or "").strip()
    if not raw:
        return ""
    if not re.match(r"^https?://", raw, re.I):
        raw = "https://" + raw
    try:
        u = urlsplit(raw)
        host = (u.hostname or "").strip().lower()
        if not host:
            return ""
        local = host in {"localhost", "127.0.0.1", "0.0.0.0", "::1"}
        scheme = (u.scheme or "https").lower()
        if scheme != "https" and not local:
            scheme = "https"
        netloc = u.netloc
        # urlsplit(netloc) preserves userinfo; reject it because node URLs must
        # never carry credentials in the URL.
        if "@" in netloc:
            return ""
        return urlunsplit((scheme, netloc, "", "", "")).rstrip("/")
    except Exception:
        return ""


def _selected_node_ids_for_user(user: dict) -> list[str]:
    """Return the union of all Node IDs selected by the user's inbounds."""
    inbound_ids = list(user.get("inbound_ids") or [])
    if not inbound_ids and user.get("inbound_id"):
        inbound_ids = [user.get("inbound_id")]
    seen = set()
    out = []
    for iid in inbound_ids:
        ib = INBOUNDS.get(str(iid)) or {}
        ids = ib.get("enabled_node_ids")
        if not isinstance(ids, list):
            ids = ib.get("node_ids") or []
        for nid in ids:
            nid = str(nid).strip()
            if nid and nid not in seen and nid in NODES:
                seen.add(nid)
                out.append(nid)
    return out


def _node_status(node: dict) -> str:
    return str(node.get("status") or node.get("last_status") or "offline").strip().lower()


def _node_country_flag(node: dict) -> str:
    return str(node.get("country_flag") or node.get("remote_flag") or "🌐").strip() or "🌐"


def _pending_delete_add(node_id: str, config_uuid: str, username: str = "") -> None:
    if not node_id or not config_uuid:
        return
    rows = PENDING_NODE_DELETIONS.setdefault(node_id, [])
    if any(str(x.get("config_uuid")) == str(config_uuid) for x in rows if isinstance(x, dict)):
        return
    rows.append({"config_uuid": str(config_uuid), "queued_at": datetime.now().isoformat(), "username": username})


def _pending_delete_remove(node_id: str, config_uuid: str) -> None:
    rows = PENDING_NODE_DELETIONS.get(node_id) or []
    rows = [x for x in rows if str(x.get("config_uuid")) != str(config_uuid)]
    if rows:
        PENDING_NODE_DELETIONS[node_id] = rows
    else:
        PENDING_NODE_DELETIONS.pop(node_id, None)


async def _remote_request(node: dict, method: str, path: str, json_body=None, timeout: float = 15.0):
    """Call a remote SpiderPanel using its stored API key."""
    base = _normalize_node_base_url(node.get("domain", ""))
    key = _normalize_node_key(node.get("api_key", ""))
    if not base or not key:
        raise RuntimeError("invalid node endpoint or API key")
    ac = http_client
    own_client = False
    if ac is None:
        ac = httpx.AsyncClient(timeout=httpx.Timeout(timeout, connect=min(8.0, timeout)), follow_redirects=True)
        own_client = True
    try:
        return await ac.request(method, f"{base}{path}", json=json_body, headers={"X-API-Key": key, "Accept": "application/json"})
    finally:
        if own_client:
            await ac.aclose()


async def _remote_delete_user(node: dict, config_uuid: str) -> tuple[bool, str]:
    try:
        r = await _remote_request(node, "DELETE", f"/api/users/{quote(str(config_uuid), safe='')}")
        if r.status_code in (200, 204):
            return True, "deleted"
        if r.status_code == 404:
            return True, "already absent"
        if r.status_code in (401, 403):
            return False, "unauthorized"
        return False, f"HTTP {r.status_code}"
    except Exception as exc:
        return False, str(exc)[:160]


async def _remote_upsert_user(node: dict, payload: dict) -> tuple[bool, dict, str]:
    try:
        r = await _remote_request(node, "POST", "/api/users", payload, timeout=15.0)
        if r.status_code in (200, 201):
            data = r.json() if r.content else {}
            return True, data if isinstance(data, dict) else {}, ""
        if r.status_code in (401, 403):
            return False, {}, "unauthorized"
        return False, {}, f"HTTP {r.status_code}: {r.text[:120]}"
    except Exception as exc:
        return False, {}, str(exc)[:160]


async def _sync_node_traffic(node_id: str, node: dict, user: dict) -> tuple[bool, int, str]:
    config_uuid = str(user.get("config_uuid") or "").strip()
    if not config_uuid:
        return False, 0, "missing config_uuid"
    try:
        r = await _remote_request(node, "GET", f"/api/users/{quote(config_uuid, safe='')}", timeout=10.0)
        if r.status_code == 404:
            return False, 0, "remote user not found"
        if r.status_code in (401, 403):
            return False, 0, "unauthorized"
        if r.status_code != 200:
            return False, 0, f"HTTP {r.status_code}"
        data = r.json() or {}
        used = int(data.get("traffic_used_bytes") or 0)
        return True, used, ""
    except Exception as exc:
        return False, 0, str(exc)[:120]


# `refresh_all_selected_users` and `_poll_node_traffic` are defined later; the
# function references are resolved only when the background task executes.


async def _node_identity(host: str) -> dict:
    """Resolve a host/IP to public IP + country metadata."""
    ip = ""
    flag = ""
    cc = ""
    country_name = ""
    try:
        target = str(host or "").strip()
        ac = http_client or httpx.AsyncClient(timeout=httpx.Timeout(8.0, connect=4.0))
        own_client = http_client is None
        try:
            r = await ac.get(f"https://ipinfo.io/{target}/json", timeout=6)
            if r.status_code == 200:
                j = r.json() or {}
                ip = str(j.get("ip") or "")
                cc = str(j.get("country") or "").strip().upper()
                country_name = str(j.get("country_name") or j.get("countryName") or "").strip()
                if not country_name and cc:
                    try:
                        import pycountry
                        country_name = pycountry.countries.get(alpha_2=cc).name if pycountry.countries.get(alpha_2=cc) else ""
                    except Exception:
                        country_name = ""
                flag = _code_to_flag(cc) if cc else ""
        finally:
            if own_client:
                await ac.aclose()
    except Exception:
        pass
    return {"host": host, "ip": ip, "flag": flag, "country_code": cc, "country_name": country_name}


_main = None

def _get_main():
    """Return this already-loaded main module; never import a second main copy."""
    global _main
    if _main is None:
        _main = sys.modules.get(__name__) or sys.modules.get("main")
    if _main is None:
        raise RuntimeError("main module is not initialized")
    return _main


# ══════════════════════════════════════════════════════════════════════════════
# XHTTP Siz10 Module (merged from xhttp_siz10.py)
# ══════════════════════════════════════════════════════════════════════════════
# xhttp_siz10.py
# ══════════════════════════════════════════════════════════════════════════════
# Siz10a · XHTTP Ultra Transport — دو مد: packet-up / stream-up
#  (stream-one حذف شد. منطق relay_vless دست‌نخورده.
#   stream-up بازنویسی شده با موتور تطبیقی: _AdaptiveFlow (AIMD روی high-water)
#   + _QuotaGate تطبیقی (batch بر اساس نرخ واقعی هر سشن) + سوکت تیون‌شده)
# ══════════════════════════════════════════════════════════════════════════════

import asyncio
import secrets
import socket
import time
from datetime import datetime

from fastapi import APIRouter, Request, HTTPException
from fastapi.responses import StreamingResponse


router = APIRouter()

# session_id -> exact proxy from the /proxyIP/{proxy}/... path (for XHTTP)
_SESSION_PROXY: dict = {}

XHTTP_BUF = 128 * 1024
DOWNLINK_QUEUE_MAX = 512
SESSION_IDLE_TIMEOUT = 30
REAPER_INTERVAL = 10
TCP_CONNECT_TIMEOUT = 10.0

# ── تنظیمات موتور تطبیقی ──────────────────────────────────────────────────────
SOCK_BUF_SIZE = 512 * 1024     # SO_SNDBUF / SO_RCVBUF

# _AdaptiveFlow: بازه‌ی مجاز برای high-water تطبیقی (AIMD)
FLOW_MIN_HW = 64 * 1024
FLOW_MAX_HW = 4 * 1024 * 1024
FLOW_START_HW = 512 * 1024
FLOW_FAST_DRAIN_MS = 2.0    # زیر این یعنی downstream خیلی سریعه → بافر مجاز رو زیاد کن
FLOW_SLOW_DRAIN_MS = 25.0   # بالای این یعنی backpressure واقعی → فوری نصفش کن

# _QuotaGate: بازه‌ی مجاز برای batch تطبیقی چک کوتا
QUOTA_MIN_BATCH = 32 * 1024
QUOTA_MAX_BATCH = 1 * 1024 * 1024
QUOTA_START_BATCH = 64 * 1024
QUOTA_CHECK_INTERVAL = 0.2  # سقف زمانی؛ حتی اگر batch پر نشده، بعد این مدت چک کن

PACKET_UP_HIGH_WATER = 2 * 1024 * 1024  # packet-up همون منطق ساده‌ی قبلی رو داره (تمرکز این راند فقط stream-up بود)

xhttp_sessions: dict = {}
XHTTP_LOCK = asyncio.Lock()

FINGERPRINTS = {
    "chrome": {
        "content-type": "application/grpc",
        "cache-control": "no-cache, no-store",
        "x-accel-buffering": "no",
        "server": "cloudflare",
    },
    "plain": {
        "content-type": "application/octet-stream",
        "cache-control": "no-store",
        "x-accel-buffering": "no",
    },
}
DEFAULT_FINGERPRINT = "chrome"


def _resp_headers(fp: str) -> dict:
    return dict(FINGERPRINTS.get(fp, FINGERPRINTS[DEFAULT_FINGERPRINT]))


def _tune_socket(writer: asyncio.StreamWriter):
    """Apply low-latency TCP_NODELAY plus bounded OS socket buffers."""
    sock = writer.transport.get_extra_info("socket")
    if not sock:
        return
    try:
        sock.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_SNDBUF, SOCK_BUF_SIZE)
        sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, SOCK_BUF_SIZE)
        if hasattr(socket, "SO_KEEPALIVE"):
            sock.setsockopt(socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1)
    except OSError:
        pass


class _QuotaGate:
    """
    نسخه‌ی تطبیقی: به‌جای await check_and_use() به‌ازای هر چانک، و به‌جای یک آستانه‌ی
    ثابت، نرخ واقعی ترافیک هر سشن رو با EWMA اندازه می‌گیره و اندازه‌ی batch رو زنده
    عوض می‌کنه:
      - سشن پرسرعت (دانلود حجیم) → batch بزرگ می‌شه → await های سنگین کمتر.
      - سشن کم‌ترافیک/تعاملی → batch کوچیک می‌مونه → کوتا دقیق‌تر و قطع سریع‌تر
        اگه کاربر تموم کرده باشه.
    داده هیچ‌وقت نگه داشته نمی‌شه، فقط لحظه‌ی چک‌کردنِ کوتا adaptive هست.
    """
    __slots__ = ("uuid", "pending", "last_check", "ok", "batch_bytes", "rate_ewma")

    def __init__(self, uuid: str):
        self.uuid = uuid
        self.pending = 0
        self.last_check = time.monotonic()
        self.ok = True
        self.batch_bytes = QUOTA_START_BATCH
        self.rate_ewma = 0.0

    async def add(self, nbytes: int) -> bool:
        if not self.ok:
            return False
        self.pending += nbytes
        now = time.monotonic()
        elapsed = now - self.last_check
        if self.pending >= self.batch_bytes or elapsed >= QUOTA_CHECK_INTERVAL:
            flush, self.pending = self.pending, 0
            if elapsed > 0:
                inst_rate = flush / elapsed
                self.rate_ewma = inst_rate if self.rate_ewma == 0 else (0.7 * self.rate_ewma + 0.3 * inst_rate)
                target = int(self.rate_ewma * QUOTA_CHECK_INTERVAL)
                self.batch_bytes = max(QUOTA_MIN_BATCH, min(QUOTA_MAX_BATCH, target or QUOTA_MIN_BATCH))
            self.last_check = now
            self.ok = await check_and_use(self.uuid, flush)
            return self.ok
        return True

    async def flush(self) -> bool:
        if self.pending:
            flush, self.pending = self.pending, 0
            self.ok = self.ok and await check_and_use(self.uuid, flush)
        return self.ok


class _UserSpeedLimiter:
    """A shared leaky-bucket scheduler that caps total relay throughput per user."""
    __slots__ = ("rate_bytes_sec", "next_send_at", "lock")

    def __init__(self, rate_bytes_sec: float):
        self.rate_bytes_sec = max(0.0, float(rate_bytes_sec))
        self.next_send_at = 0.0
        self.lock = asyncio.Lock()

    async def wait_for(self, byte_count: int):
        if byte_count <= 0 or self.rate_bytes_sec <= 0:
            return
        async with self.lock:
            rate = self.rate_bytes_sec
            if rate <= 0:
                return
            now = time.monotonic()
            start_at = max(now, self.next_send_at)
            # Reserve the byte-time for this chunk before allowing it through.
            # Waiting only until start_at lets the first chunk (and any isolated
            # chunk) bypass the cap; waiting through its slot also keeps all
            # sessions for this user on one aggregate rate.
            self.next_send_at = start_at + (byte_count / rate)
            delay = self.next_send_at - now
        if delay > 0:
            await asyncio.sleep(delay)


def _parse_speed_limit_mbps(value) -> float:
    """Parse a finite, non-negative per-user relay speed cap; zero is unlimited."""
    try:
        speed = float(value or 0)
    except (TypeError, ValueError):
        raise HTTPException(status_code=400, detail="Speed limit must be a non-negative number")
    if not math.isfinite(speed) or speed < 0:
        raise HTTPException(status_code=400, detail="Speed limit must be a non-negative number")
    return speed


def _user_speed_limiter(user_id: str, speed_limit_mbps: float):
    if not user_id or speed_limit_mbps <= 0:
        return None
    rate = (float(speed_limit_mbps) * 1_000_000) / 8.0
    limiter = _USER_SPEED_LIMITERS.get(user_id)
    if limiter is None:
        limiter = _UserSpeedLimiter(rate)
        _USER_SPEED_LIMITERS[user_id] = limiter
    else:
        limiter.rate_bytes_sec = max(0.0, rate)
    return limiter


class _AdaptiveFlow:
    """
    high-water تطبیقی برای drain(), رفتار شبیه AIMD در TCP congestion control:
      - هر بار drain() صدا زده می‌شه، مدت زمانش اندازه‌گیری می‌شه.
      - اگه سریع تموم بشه (لینک پایین‌دستی داره جواب می‌ده) → سقف بافر مجاز رو
        additive increase می‌کنیم؛ یعنی دفعه‌ی بعد دیرتر drain صدا زده می‌شه،
        پس syscall/context-switch کمتر می‌شه و throughput واقعی بالا می‌ره.
      - اگه drain کند بشه (backpressure واقعیه، صف داره جمع می‌شه) → سقف رو فوری
        نصف می‌کنیم (multiplicative decrease) تا بافربلوت/لتنسی رشد نکنه.
    هر سشن یک نمونه‌ی جدا از این داره، پس مسیرهای کند و سریع تداخلی با هم ندارن.
    """
    __slots__ = ("high_water", "last_drain_ms")

    def __init__(self):
        self.high_water = FLOW_START_HW
        self.last_drain_ms = 0.0

    def should_drain(self, buf_size: int) -> bool:
        return buf_size > self.high_water

    async def drain(self, writer: asyncio.StreamWriter):
        t0 = time.monotonic()
        await writer.drain()
        elapsed_ms = (time.monotonic() - t0) * 1000
        self.last_drain_ms = elapsed_ms
        if elapsed_ms < FLOW_FAST_DRAIN_MS:
            self.high_water = min(FLOW_MAX_HW, int(self.high_water * 1.5) + 65536)
        elif elapsed_ms > FLOW_SLOW_DRAIN_MS:
            self.high_water = max(FLOW_MIN_HW, self.high_water // 2)


def _req_client_ip(request: Request) -> str:
    fwd = request.headers.get("x-forwarded-for")
    if fwd:
        return fwd.split(",")[0].strip()
    real_ip = request.headers.get("x-real-ip")
    if real_ip:
        return real_ip.strip()
    return request.client.host if request.client else "نامشخص"


async def _open_tcp_from_header(first_chunk: bytes, uuid: str = "", proxy_override: str = ""):
    command, address, port, payload = await parse_vless_header(first_chunk, uuid)
    # Route outbound through the same proxy selection pipeline as the WS relay.
    # The helper is named ``proxy_connect`` in this single-file application;
    # ``_proxy_connect`` does not exist and caused every XHTTP POST to return 502.
    reader, writer = await asyncio.wait_for(
        proxy_connect(uuid, address, port, proxy_override=proxy_override or None),
        timeout=TCP_CONNECT_TIMEOUT,
    )
    _tune_socket(writer)
    if payload:
        writer.write(payload)
        await writer.drain()
    return reader, writer, address, port


async def _check_link(uuid: str):
    async with LINKS_LOCK:
        link = LINKS.get(uuid)
    if not is_link_allowed(link):
        raise HTTPException(status_code=403, detail="not authorized")


async def _speed_limiter_for_uuid(uuid: str):
    """Per-user leaky bucket for a config UUID, or None when unlimited.

    Resolved once per session so XHTTP configs honour speed_limit_mbps exactly
    like the WebSocket relay does (they previously ignored it entirely).
    """
    user_id = await _resolve_user_id_for_link(uuid)
    if not user_id:
        return None
    async with USERS_LOCK:
        u = USERS.get(user_id)
        if not u:
            return None
        try:
            mbps = max(0.0, float(u.get("speed_limit_mbps") or 0))
        except (TypeError, ValueError):
            mbps = 0.0
    return _user_speed_limiter(user_id, mbps)

async def _get_or_create_session(uuid: str, mode: str, session_id: str, ip: str = "نامشخص") -> dict:
    """Session بر اساس session_id که خودِ کلاینت در URL فرستاده، lazily ساخته می‌شه.

    همچنین IP واقعی کانفیگ را در USER_IP_MAP ثبت می‌کند و در صورت رسیدن
    کاربر به حداکثر IPهای مجاز، ارتباط را رد می‌کند.
    """
    # This XHTTP implementation was merged into main.py from a module that
    # used a module alias named `m`. Resolve the active module explicitly here
    # so the check uses this running SpiderPanel instance.
    m = _get_main()
    if not await m.enforce_ip_limit_for_link(uuid, ip):
        raise HTTPException(status_code=403, detail="ip limit reached")
    # Resolve before taking XHTTP_LOCK so we never nest LINKS/USERS under it.
    speed_limiter = await _speed_limiter_for_uuid(uuid)
    async with XHTTP_LOCK:
        sess = xhttp_sessions.get(session_id)
        if sess is not None:
            sess["last_seen"] = time.time()
            return sess
        conn_id = secrets.token_urlsafe(6)
        connections[conn_id] = {
            "uuid": uuid,
            "ip": ip,
            "connected_at": datetime.now().isoformat(),
            "bytes": 0,
            "transport": f"xhttp-{mode}",
        }
        sess = {
            "uuid": uuid, "mode": mode, "writer": None,
            "downlink_task": None, "uplink_task": None,
            "down_q": asyncio.Queue(maxsize=DOWNLINK_QUEUE_MAX),
            "last_seen": time.time(),
            "conn_id": conn_id, "tcp_open": False, "closed": False,
            "seq_buf": {}, "next_seq": 0,
            "gate": None,  # لازی ساخته می‌شه: _QuotaGate تطبیقی مخصوص stream-up
            "flow": None,  # لازی ساخته می‌شه: _AdaptiveFlow مخصوص stream-up
            "speed_limiter": speed_limiter,
            "ip": ip,
        }
        xhttp_sessions[session_id] = sess
        logger.info(f"new XHTTP[{mode}] session [{session_id[:8]}] uuid={uuid[:8]} ip={ip}")
        return sess


async def _teardown(session_id: str):
    async with XHTTP_LOCK:
        sess = xhttp_sessions.pop(session_id, None)
    if not sess:
        return
    sess["closed"] = True
    for t in ("uplink_task", "downlink_task"):
        task = sess.get(t)
        if task:
            task.cancel()
            try:
                await task
            except (asyncio.CancelledError, Exception):
                pass
    writer = sess.get("writer")
    if writer:
        try:
            writer.close()
            await writer.wait_closed()
        except Exception:
            pass
    connections.pop(sess.get("conn_id"), None)
    # Release the IP so USER_IP_MAP reflects live concurrent connections.
    # Resolve the active app module: `m` was a module alias in the original
    # standalone XHTTP module and must not be assumed to exist after merging.
    try:
        m = _get_main()
        asyncio.create_task(m.release_ip_for_link(sess.get("uuid", ""), sess.get("ip", "")))
    except Exception:
        pass
    dq = sess.get("down_q")
    if dq:
        try:
            dq.put_nowait(None)
        except Exception:
            pass
    logger.info(f"closed XHTTP[{sess.get('mode')}] [{session_id[:8]}] total={len(xhttp_sessions)}")


async def _reaper():
    while True:
        await asyncio.sleep(REAPER_INTERVAL)
        now = time.time()
        async with XHTTP_LOCK:
            stale = [sid for sid, s in xhttp_sessions.items()
                     if now - s["last_seen"] > SESSION_IDLE_TIMEOUT and not s.get("tcp_open")]
        for sid in stale:
            await _teardown(sid)


_reaper_started = False


def ensure_reaper():
    global _reaper_started
    if not _reaper_started:
        asyncio.create_task(_reaper())
        _reaper_started = True


async def _pump_tcp_to_queue(session_id: str, uuid: str, reader: asyncio.StreamReader, down_q: asyncio.Queue):
    first = True
    gate = _QuotaGate(uuid)  # دانلینک هم از همون گیت batched استفاده می‌کنه
    try:
        while True:
            data = await reader.read(XHTTP_BUF)
            if not data:
                break
            if not await gate.add(len(data)):
                break
            async with XHTTP_LOCK:
                sess = xhttp_sessions.get(session_id)
            if sess:
                c = connections.get(sess["conn_id"])
                if c:
                    c["bytes"] += len(data)
                lim = sess.get("speed_limiter")
                if lim:
                    # Throttle before enqueueing: the backpressure lands on the
                    # TCP read, which is what actually caps download speed.
                    await lim.wait_for(len(data))
            payload = (b"\x00\x00" + data) if first else data
            first = False
            await down_q.put(payload)
    except (asyncio.CancelledError, Exception):
        pass
    finally:
        await gate.flush()
        await _teardown(session_id)


async def _open_tcp_for_session(session_id: str, uuid: str, sess: dict, first_chunk: bytes):
    """تونل TCP رو از روی هدر VLESS باز می‌کنه و پمپ دانلینک رو راه می‌اندازه."""
    proxy_override = _SESSION_PROXY.get(session_id, "")
    reader, writer, address, port = await _open_tcp_from_header(first_chunk, uuid, proxy_override)
    logger.info(f"connect XHTTP[{sess['mode']}] [{session_id[:8]}] -> {address}:{port}")
    sess["writer"] = writer
    sess["tcp_open"] = True
    sess["downlink_task"] = asyncio.create_task(
        _pump_tcp_to_queue(session_id, uuid, reader, sess["down_q"])
    )
    asyncio.create_task(save_state())


def _downstream_gen(sess: dict):
    async def gen():
        try:
            while True:
                chunk = await sess["down_q"].get()
                if chunk is None:
                    break
                sess["last_seen"] = time.time()
                yield chunk
        finally:
            pass
    return gen()


# ══════════════════════════════ GET دانلینک (مشترک بین سه مد) ══════════════════════════════
@router.get("/xhttp-siz10/{mode}/{uuid}/{session_id}")
async def xhttp_downlink(mode: str, uuid: str, session_id: str, request: Request):
    ensure_reaper()
    if mode not in ("packet-up", "stream-up"):
        raise HTTPException(status_code=404, detail="unknown mode")
    await _check_link(uuid)
    fp = request.query_params.get("fp", DEFAULT_FINGERPRINT)
    sess = await _get_or_create_session(uuid, mode, session_id, _req_client_ip(request))
    if sess.get("closed"):
        raise HTTPException(status_code=404, detail="session closed")

    headers = _resp_headers(fp)
    return StreamingResponse(_downstream_gen(sess), headers=headers, media_type=headers["content-type"])


# ══════════════════════════════ PACKET-UP (آپلینک با seq) ══════════════════════════════
@router.post("/xhttp-siz10/packet-up/{uuid}/{session_id}/{seq}")
async def packet_up_upload(uuid: str, session_id: str, seq: int, request: Request):
    ensure_reaper()
    sess = await _get_or_create_session(uuid, "packet-up", session_id, _req_client_ip(request))
    if sess.get("closed"):
        raise HTTPException(status_code=404, detail="session closed")

    sess["last_seen"] = time.time()
    body = await request.body()
    if not body:
        return {"ok": True}

    if not await check_and_use(uuid, len(body)):
        await _teardown(session_id)
        raise HTTPException(status_code=403, detail="quota/disabled/unknown")

    stats["total_requests"] += 1
    connections[sess["conn_id"]]["bytes"] += len(body)

    _lim = sess.get("speed_limiter")
    if _lim:
        await _lim.wait_for(len(body))

    try:
        if sess["writer"] is None:
            # اولین پکتی که حاوی هدر VLESS است، می‌تونه seq=0 نباشه اگر پکت‌ها
            # خارج از ترتیب برسن؛ بافر کوچیک برای سورت کردن seqهای زودرس.
            if seq != 0:
                sess["seq_buf"][seq] = body
                return {"ok": True, "buffered": True}
            await _open_tcp_for_session(session_id, uuid, sess, body)
            # هر پکت بافرشده‌ای که حالا نوبتش رسیده رو هم بفرست
            nxt = 1
            while nxt in sess["seq_buf"]:
                pending = sess["seq_buf"].pop(nxt)
                sess["writer"].write(pending)
                nxt += 1
            sess["next_seq"] = nxt
            return {"ok": True, "connected": True}

        if seq == sess["next_seq"]:
            sess["writer"].write(body)
            sess["next_seq"] += 1
            while sess["next_seq"] in sess["seq_buf"]:
                pending = sess["seq_buf"].pop(sess["next_seq"])
                sess["writer"].write(pending)
                sess["next_seq"] += 1
        else:
            sess["seq_buf"][seq] = body

        if sess["writer"].transport.get_write_buffer_size() > PACKET_UP_HIGH_WATER:
            await sess["writer"].drain()
    except Exception as exc:
        error_logs.append({"error": str(exc), "time": datetime.now().isoformat()})
        await _teardown(session_id)
        raise HTTPException(status_code=502, detail="write failed")

    return {"ok": True}


# ══════════════════════════════ STREAM-UP (یک POST پیوسته) ══════════════════════════════
# موتور تطبیقی: _QuotaGate (batch کوتا بر اساس نرخ واقعی) + _AdaptiveFlow (AIMD روی
# high-water درین) + کش رفرنس‌ها داخل لوپ. هیچ داده‌ای بافر/coalesce نمی‌شه —
# هر بایت فوری write() می‌شه، فقط «کِی صبر کنیم برای drain» تطبیقیه.
@router.post("/xhttp-siz10/stream-up/{uuid}/{session_id}")
async def stream_up_upload(uuid: str, session_id: str, request: Request):
    ensure_reaper()
    sess = await _get_or_create_session(uuid, "stream-up", session_id, _req_client_ip(request))
    if sess.get("closed"):
        raise HTTPException(status_code=404, detail="session closed")

    gate = sess.get("gate")
    if gate is None:
        gate = _QuotaGate(uuid)
        sess["gate"] = gate

    flow = sess.get("flow")
    if flow is None:
        flow = _AdaptiveFlow()
        sess["flow"] = flow

    conn = connections[sess["conn_id"]]   # یک بار لوک‌آپ، نه هر چانک
    writer = sess["writer"]               # ممکنه هنوز None باشه
    # Buffer only until the complete VLESS header is available. Proxies such
    # as Vercel can split a single streamed POST into small arbitrary chunks;
    # parse_vless_header must not assume the first ASGI chunk is a full header.
    header_buffer = bytearray()
    max_header_buffer = 4096

    try:
        async for chunk in request.stream():
            if not chunk:
                continue
            sess["last_seen"] = time.time()

            if not await gate.add(len(chunk)):
                raise HTTPException(status_code=403, detail="quota/disabled/unknown")

            _lim = sess.get("speed_limiter")
            if _lim:
                await _lim.wait_for(len(chunk))

            stats["total_requests"] += 1
            conn["bytes"] += len(chunk)

            if writer is None:
                header_buffer.extend(chunk)
                try:
                    # Parse once to determine whether we have the full header.
                    # _open_tcp_for_session parses again and forwards any bytes
                    # following the header to the destination socket.
                    await parse_vless_header(bytes(header_buffer), uuid)
                except IncompleteVlessHeader:
                    if len(header_buffer) > max_header_buffer:
                        raise ValueError("VLESS header exceeded maximum buffered size")
                    continue
                await _open_tcp_for_session(session_id, uuid, sess, bytes(header_buffer))
                header_buffer.clear()
                writer = sess["writer"]
                continue

            writer.write(chunk)
            if flow.should_drain(writer.transport.get_write_buffer_size()):
                await flow.drain(writer)
    except HTTPException:
        await gate.flush()
        await _teardown(session_id)
        raise
    except Exception as exc:
        error_logs.append({"error": str(exc), "time": datetime.now().isoformat()})
        logger.exception("XHTTP stream-up failed while opening/forwarding upload for session %s", session_id[:8])
        await gate.flush()
        await _teardown(session_id)
        raise HTTPException(status_code=502, detail="stream error")

    if writer is None and header_buffer:
        await gate.flush()
        await _teardown(session_id)
        raise HTTPException(status_code=400, detail="incomplete VLESS header in upload stream")

    await gate.flush()
    return {"ok": True}


# ══════════════════════════════ PROXY-IP ROUTES ══════════════════════════════
# Configs with a selected proxy IP carry path /proxyIP/{ip}/xhttp-siz10/...
# Accept the route and delegate to the real handler so the connection works,
# remembering the exact proxy from the path for the session.
@router.get("/proxyIP/{proxy}/xhttp-siz10/{mode}/{uuid}/{session_id}")
async def xhttp_downlink_proxy(proxy: str, mode: str, uuid: str, session_id: str, request: Request):
    _SESSION_PROXY[session_id] = proxy
    return await xhttp_downlink(mode, uuid, session_id, request)


@router.post("/proxyIP/{proxy}/xhttp-siz10/packet-up/{uuid}/{session_id}/{seq}")
async def packet_up_upload_proxy(proxy: str, uuid: str, session_id: str, seq: int, request: Request):
    _SESSION_PROXY[session_id] = proxy
    return await packet_up_upload(uuid, session_id, seq, request)


@router.post("/proxyIP/{proxy}/xhttp-siz10/stream-up/{uuid}/{session_id}")
async def stream_up_upload_proxy(proxy: str, uuid: str, session_id: str, request: Request):
    _SESSION_PROXY[session_id] = proxy
    return await stream_up_upload(uuid, session_id, request)


# ══════════════════════════════════════════════════════════════════════════════
# VLESS Relay — low-latency + high-throughput transport
# ══════════════════════════════════════════════════════════════════════════════
#
# A single TCP/VLESS stream cannot be safely split across several TCP sockets
# without protocol-aware reassembly. Browsers already make multiple independent
# connections for page resources, so the relay optimizes those connection
# establishments instead:
#   * race a small number of viable proxy paths;
#   * keep an EWMA latency score for route ordering;
#   * apply TCP_NODELAY/keepalive where supported;
#   * use moderate buffers to avoid latency spikes from oversized queues;
#   * keep direct fallback after proxy paths only, preventing egress-IP leaks.
#
RELAY_BUF_LOCAL = 64 * 1024
RELAY_WRITE_HIGH_WATER = 128 * 1024
RELAY_PROXY_RACE = max(
    1, min(3, int(os.environ.get("RELAY_PROXY_RACE", "2") or "2"))
)
RELAY_PROXY_CONNECT_TIMEOUT = max(
    1.5,
    min(
        6.0,
        float(
            os.environ.get("RELAY_PROXY_CONNECT_TIMEOUT", "3.25") or "3.25"
        ),
    ),
)
RELAY_DIRECT_CONNECT_TIMEOUT = max(
    3.0,
    min(
        15.0,
        float(
            os.environ.get("RELAY_DIRECT_CONNECT_TIMEOUT", "8") or "8"
        ),
    ),
)
RELAY_PROXY_STAGGER_SECONDS = max(
    0.0,
    min(
        0.5,
        float(
            os.environ.get("RELAY_PROXY_STAGGER_SECONDS", "0.06") or "0.06"
        ),
    ),
)

_RELAY_PROXY_METRICS: dict[str, dict] = {}
_RELAY_PROXY_METRICS_LOCK = asyncio.Lock()


def _relay_proxy_key(proxy: dict) -> str:
    return "|".join(
        str(proxy.get(k) or "")
        for k in ("protocol", "hostname", "port", "username")
    )


async def _relay_record_proxy_result(
    proxy: dict, elapsed_ms: float, ok: bool
) -> None:
    key = _relay_proxy_key(proxy)
    async with _RELAY_PROXY_METRICS_LOCK:
        metric = _RELAY_PROXY_METRICS.setdefault(
            key,
            {
                "ewma_ms": 0.0,
                "failures": 0,
                "successes": 0,
                "last_ok": 0.0,
            },
        )
        if ok:
            old = float(metric.get("ewma_ms") or 0.0)
            metric["ewma_ms"] = round(
                elapsed_ms
                if old <= 0
                else (old * 0.75 + elapsed_ms * 0.25),
                2,
            )
            metric["failures"] = max(
                0, int(metric.get("failures") or 0) - 1
            )
            metric["successes"] = int(metric.get("successes") or 0) + 1
            metric["last_ok"] = time.time()
        else:
            metric["failures"] = int(metric.get("failures") or 0) + 1


async def _relay_rank_proxies(proxies: list[dict]) -> list[dict]:
    """Prefer fast/healthy routes while keeping unmeasured routes eligible."""
    async with _RELAY_PROXY_METRICS_LOCK:
        snapshot = {
            k: dict(v) for k, v in _RELAY_PROXY_METRICS.items()
        }

    def score(proxy: dict) -> tuple:
        metric = snapshot.get(_relay_proxy_key(proxy), {})
        ewma = float(metric.get("ewma_ms") or 0.0)
        failures = int(metric.get("failures") or 0)
        return (
            0 if ewma > 0 else 1,
            ewma if ewma > 0 else 9000.0,
            min(failures, 8) * 400.0,
        )

    return sorted(proxies, key=score)


def _tune_relay_socket(writer: asyncio.StreamWriter) -> None:
    """Apply conservative low-latency TCP options when supported."""
    try:
        transport = writer.transport
        sock = transport.get_extra_info("socket") if transport else None
    except Exception:
        sock = None
    if sock is None:
        return

    import socket as _socket

    options = [
        (_socket.IPPROTO_TCP, _socket.TCP_NODELAY, 1),
    ]
    if hasattr(_socket, "SO_KEEPALIVE"):
        options.append((_socket.SOL_SOCKET, _socket.SO_KEEPALIVE, 1))

    for name, value in (
        ("TCP_KEEPIDLE", 45),
        ("TCP_KEEPINTVL", 15),
        ("TCP_KEEPCNT", 3),
    ):
        opt = getattr(_socket, name, None)
        if opt is not None:
            options.append((_socket.IPPROTO_TCP, opt, value))

    for level, opt, value in options:
        try:
            sock.setsockopt(level, opt, value)
        except OSError:
            pass


async def _race_proxy_candidates(
    candidates: list[dict],
    address: str,
    port: int,
    uuid_value: str,
):
    """Race small batches of proxy paths and return the first working stream.

    At most RELAY_PROXY_RACE sockets are attempted concurrently. If the batch
    fails, the next candidates are tried. This gives fast recovery without
    opening a large number of speculative connections per browser request.
    """
    if not candidates:
        return None

    async def attempt(proxy: dict, delay: float = 0.0):
        if delay:
            await asyncio.sleep(delay)

        started = time.perf_counter()

        try:
            got = await asyncio.wait_for(
                _try_proxy_order(proxy, address, port),
                timeout=RELAY_PROXY_CONNECT_TIMEOUT,
            )
            if got:
                elapsed = (time.perf_counter() - started) * 1000.0
                await _relay_record_proxy_result(proxy, elapsed, True)
                return got, proxy, elapsed
        except asyncio.CancelledError:
            raise
        except Exception:
            pass

        # Auto-detected proxy records must use their selected protocol only;
        # a raw VLESS frame is not a valid fallback for a normal proxy port.
        if proxy.get("protocol_explicit"):
            elapsed = (time.perf_counter() - started) * 1000.0
            await _relay_record_proxy_result(proxy, elapsed, False)
            return None

        # Raw ZEUS-style VLESS relay fallback for legacy untyped proxy pools.
        rwtr = None
        try:
            rrdr, rwtr = await asyncio.wait_for(
                asyncio.open_connection(
                    proxy["hostname"], proxy["port"]
                ),
                timeout=RELAY_PROXY_CONNECT_TIMEOUT,
            )
            _tune_relay_socket(rwtr)
            hdr = _build_vless_connect_header(
                uuid_value, address, port
            )
            rwtr.write(hdr)
            await rwtr.drain()

            elapsed = (time.perf_counter() - started) * 1000.0
            await _relay_record_proxy_result(proxy, elapsed, True)
            return (rrdr, rwtr), proxy, elapsed
        except asyncio.CancelledError:
            await _close_writer_safely(rwtr)
            raise
        except Exception:
            await _close_writer_safely(rwtr)
            elapsed = (time.perf_counter() - started) * 1000.0
            await _relay_record_proxy_result(proxy, elapsed, False)
            return None

    for offset in range(0, len(candidates), RELAY_PROXY_RACE):
        batch = candidates[offset:offset + RELAY_PROXY_RACE]
        tasks = [
            asyncio.create_task(
                attempt(proxy, idx * RELAY_PROXY_STAGGER_SECONDS)
            )
            for idx, proxy in enumerate(batch)
        ]

        try:
            for future in asyncio.as_completed(tasks):
                try:
                    result = await future
                except asyncio.CancelledError:
                    raise
                except Exception:
                    result = None

                if result:
                    for task in tasks:
                        if not task.done():
                            task.cancel()
                    await asyncio.gather(*tasks, return_exceptions=True)
                    return result

            await asyncio.gather(*tasks, return_exceptions=True)
        finally:
            for task in tasks:
                if not task.done():
                    task.cancel()
            await asyncio.gather(*tasks, return_exceptions=True)

    return None


def _build_proxy_candidates(
    entry: str, targets: list[list]
) -> list[dict]:
    """Preserve scheme/auth while expanding a proxy hostname to IP targets."""
    parsed = _parse_proxy_entry(entry)
    if not parsed:
        return []

    out = []
    seen = set()
    for target_host, target_port in targets:
        proxy = {
            **parsed,
            "hostname": str(target_host),
            "port": int(target_port),
        }
        key = _relay_proxy_key(proxy)
        if key in seen:
            continue
        seen.add(key)
        out.append(proxy)
    return out

def _ws_client_ip(ws: WebSocket) -> str:
    fwd = ws.headers.get("x-forwarded-for")
    if fwd:
        return fwd.split(",")[0].strip()
    real_ip = ws.headers.get("x-real-ip")
    if real_ip:
        return real_ip.strip()
    return ws.client.host if ws.client else "نامشخص"

class IncompleteVlessHeader(ValueError):
    """The current XHTTP upload chunk ends before the complete VLESS header."""


async def parse_vless_header(chunk: bytes, expected_uuid: str | None = None):
    # XHTTP is carried over a streaming HTTP request. Reverse proxies are free
    # to split the request body at arbitrary byte boundaries, so an initial
    # chunk is not guaranteed to contain the entire VLESS header.
    if len(chunk) < 18:
        raise IncompleteVlessHeader("incomplete VLESS header: version/UUID/addon length")

    # The UUID is carried inside the VLESS request header. Validate it against
    # the UUID in /ws/{uuid} (or the XHTTP URL) so path/UUID can never diverge.
    header_uuid = chunk[1:17]
    if expected_uuid:
        try:
            expected_bytes = uuid.UUID(str(expected_uuid)).bytes
            if header_uuid != expected_bytes:
                raise ValueError("vless uuid mismatch")
        except (ValueError, AttributeError) as exc:
            if str(exc) == "vless uuid mismatch":
                raise
            raise ValueError("invalid expected uuid") from exc

    addon_len = chunk[17]
    pos = 18 + addon_len
    if len(chunk) < pos + 1:
        raise IncompleteVlessHeader("incomplete VLESS header: addons/command")
    command = chunk[pos]; pos += 1
    if len(chunk) < pos + 3:
        raise IncompleteVlessHeader("incomplete VLESS header: port/address type")
    port = int.from_bytes(chunk[pos:pos+2], "big"); pos += 2
    addr_type = chunk[pos]; pos += 1
    if addr_type == 1:
        if len(chunk) < pos + 4:
            raise IncompleteVlessHeader("incomplete VLESS header: IPv4 address")
        address = ".".join(str(b) for b in chunk[pos:pos+4]); pos += 4
    elif addr_type == 2:
        if len(chunk) < pos + 1:
            raise IncompleteVlessHeader("incomplete VLESS header: domain length")
        dlen = chunk[pos]; pos += 1
        if len(chunk) < pos + dlen:
            raise IncompleteVlessHeader("incomplete VLESS header: domain name")
        address = chunk[pos:pos+dlen].decode("utf-8", errors="ignore"); pos += dlen
    elif addr_type == 3:
        if len(chunk) < pos + 16:
            raise IncompleteVlessHeader("incomplete VLESS header: IPv6 address")
        ab = chunk[pos:pos+16]; pos += 16
        address = ":".join(f"{ab[i]:02x}{ab[i+1]:02x}" for i in range(0, 16, 2))
    else:
        raise ValueError(f"unknown addr type: {addr_type}")
    return command, address, port, chunk[pos:]

async def check_and_use(uid: str, n: int) -> bool:
    m = _get_main()
    async with m.LINKS_LOCK:
        link = m.LINKS.get(uid)
        if link is None:
            return False
        if not m.is_link_allowed(link):
            return False
        link["used_bytes"] += n
        stats["total_bytes"] += n
        hourly_traffic[m.now_ir().strftime("%H:00")] += n
        user_id = link.get("user_id")

    # Usage is a per-USER number: one quota shared by every config that user
    # holds (default, per-proxy, node), so the panel reports one real total.
    if user_id:
        total = None
        async with m.USERS_LOCK:
            u = m.USERS.get(user_id)
            if u:
                u["traffic_used_bytes"] = int(u.get("traffic_used_bytes") or 0) + n
                total = int(u["traffic_used_bytes"])
        if total is not None:
            async with m.LINKS_LOCK:
                lk = m.LINKS.get(uid)
                if lk is not None:
                    # Mirror the user total onto every config counter so the
                    # quota check and the UI always agree on the same number.
                    lk["used_bytes"] = total

    return True

async def relay_ws_to_tcp(ws: WebSocket, writer: asyncio.StreamWriter, conn_id: str, uid: str, speed_limiter=None):
    try:
        while True:
            msg = await ws.receive()
            if msg["type"] == "websocket.disconnect":
                break
            data = msg.get("bytes") or (msg.get("text") or "").encode()
            if not data:
                continue
            if not await check_and_use(uid, len(data)):
                await ws.close(code=1008, reason="quota/disabled/unknown")
                break
            if speed_limiter:
                await speed_limiter.wait_for(len(data))
            stats["total_requests"] += 1
            connections[conn_id]["bytes"] += len(data)
            writer.write(data)
            if writer.transport.get_write_buffer_size() > RELAY_WRITE_HIGH_WATER:
                await writer.drain()
    except (WebSocketDisconnect, Exception):
        pass
    finally:
        try:
            writer.write_eof()
        except Exception:
            pass

async def relay_tcp_to_ws(ws: WebSocket, reader: asyncio.StreamReader, conn_id: str, uid: str, speed_limiter=None):
    first = True
    try:
        while True:
            data = await reader.read(RELAY_BUF_LOCAL)
            if not data:
                break
            if not await check_and_use(uid, len(data)):
                await ws.close(code=1008, reason="quota/disabled/unknown")
                break
            if speed_limiter:
                await speed_limiter.wait_for(len(data))
            connections[conn_id]["bytes"] += len(data)
            payload = (b"\x00\x00" + data) if first else data
            first = False
            await ws.send_bytes(payload)
    except Exception:
        pass

async def websocket_tunnel(ws: WebSocket, uuid: str, proxy_override: str = None, expected_relay_inbound_id: str | None = None):
    if proxy_override:
        try:
            from urllib.parse import unquote
            proxy_override = unquote(proxy_override)
        except Exception:
            pass
    await ws.accept()
    m = _get_main()

    async with m.LINKS_LOCK:
        link = m.LINKS.get(uuid)

    default_relay_id = find_default_tls_ws_inbound_id()
    expected_relay_inbound_id = expected_relay_inbound_id or default_relay_id

    # External-proxy path: /px/{proxy_id}/{uuid}. The inbound owns the namespace
    # and the LINK must belong to the same proxy; when both check out the
    # outbound is pinned to that proxy (no direct fallback).
    proxy_id = ""
    if expected_relay_inbound_id:
        proxy_id = str((INBOUNDS.get(expected_relay_inbound_id) or {}).get("proxy_id") or "").strip()

    if proxy_id:
        proxy_rec = PROXIES.get(proxy_id)
        if not proxy_rec or not proxy_rec.get("active"):
            logger.warning(f"WS rejected uuid={uuid[:8]}…: proxy {proxy_id} is missing or disabled")
            await ws.close(code=1008, reason="proxy disabled")
            return
        if not link or str(link.get("proxy_id") or "") != proxy_id:
            logger.warning(f"WS rejected uuid={uuid[:8]}…: config not bound to proxy {proxy_id}")
            await ws.close(code=1008, reason="not authorized")
            return
        if not proxy_override:
            proxy_override = _proxy_entry_string(proxy_rec)
        relay_allowed = True
    else:
        relay_inbound_ids = list(link.get("relay_inbound_ids") or ([link.get("relay_inbound_id")] if link and link.get("relay_inbound_id") else []))
        relay_inbound = INBOUNDS.get(expected_relay_inbound_id) if expected_relay_inbound_id else None
        # Tunnel and Reverse each have their own inbound + path, and a user may
        # legitimately select ONLY that inbound — the relay still serves it.
        if expected_relay_inbound_id and str((relay_inbound or {}).get("protocol") or "").lower() in ("tunnel", "reverse"):
            if expected_relay_inbound_id not in relay_inbound_ids:
                relay_inbound_ids.append(expected_relay_inbound_id)
        expected_is_managed = bool(
            (expected_relay_inbound_id == default_relay_id and is_default_tls_ws_inbound(relay_inbound))
            or str((relay_inbound or {}).get("protocol") or "").lower() in ("tunnel", "reverse")
        )
        relay_allowed = bool(
            link
            and link.get("relay_enabled")
            and expected_relay_inbound_id in relay_inbound_ids
            and expected_is_managed
        )
    if not relay_allowed:
        logger.warning(f"WS rejected uuid={uuid[:8]}…: relay is unavailable for inbound {expected_relay_inbound_id!r}")
        await ws.close(code=1008, reason="relay unavailable for this inbound")
        return

    if not m.is_link_allowed(link):
        logger.warning(f"WS rejected uuid={uuid[:8]}… (link={'not found' if link is None else 'disabled/expired'})")
        await ws.close(code=1008, reason="not authorized")
        return

    ip = _ws_client_ip(ws)
    conn_id = secrets.token_urlsafe(6)
    connections[conn_id] = {
        "uuid": uuid,
        "ip": ip,
        "transport": "vless-ws",
        "connected_at": datetime.now().isoformat(),
        "bytes": 0,
    }
    logger.info(f"WS [{conn_id}] uuid={uuid[:8]}… ip={ip} total={len(connections)}")
    _px_note = ""
    if proxy_id:
        _pinfo = PROXIES.get(proxy_id) or {}
        _px_note = f" · پروکسی {_pinfo.get('country_flag', '')} {_pinfo.get('country', proxy_id)}".rstrip()
    m.log_activity("connection", f"اتصال جدید از {ip} (کانفیگ {link.get('label','?')}{_px_note})", "info")

    speed_limiter = None
    user_id = str(link.get("user_id") or "")
    if user_id:
        async with m.USERS_LOCK:
            linked_user = m.USERS.get(user_id) or {}
            try:
                user_speed_mbps = max(0.0, float(linked_user.get("speed_limit_mbps") or 0))
            except (TypeError, ValueError):
                user_speed_mbps = 0.0
        speed_limiter = _user_speed_limiter(user_id, user_speed_mbps)

    # Enforce per-user IP limit using the real connection IP
    if not await m.enforce_ip_limit_for_link(uuid, ip):
        logger.warning(f"WS rejected uuid={uuid[:8]}… ip={ip}: IP limit reached")
        # Drop the placeholder entry BEFORE returning: this path is above the
        # try/finally, so leaving it behind leaked a connection forever and
        # inflated the dashboard's connection counter.
        connections.pop(conn_id, None)
        m.log_activity("connection", f"رد اتصال {ip}: سقف اتصال همزمان پر شد", "warn")
        await ws.close(code=1008, reason="ip limit reached")
        return
    writer = None

    try:
        first_msg = await asyncio.wait_for(ws.receive(), timeout=15.0)
        if first_msg["type"] == "websocket.disconnect":
            return
        first_chunk = first_msg.get("bytes") or (first_msg.get("text") or "").encode()
        if not first_chunk:
            return

        command, address, port, payload = await parse_vless_header(first_chunk, uuid)

        if not await check_and_use(uuid, len(first_chunk)):
            await ws.close(code=1008, reason="quota/disabled")
            return

        stats["total_requests"] += 1
        connections[conn_id]["bytes"] += len(first_chunk)
        logger.info(f"[{conn_id}] → {address}:{port}")

        # Route the outbound connection through the user's selected proxy IP(s),
        # so egress shows the proxy IP instead of the Railway host.
        reader, writer = await m.proxy_connect(uuid, address, port, proxy_override=proxy_override, require_proxy=bool(proxy_id))
        _tune_relay_socket(writer)

        if payload:
            if speed_limiter:
                await speed_limiter.wait_for(len(payload))
            writer.write(payload)
            await writer.drain()

        done, pending = await asyncio.wait(
            {
                asyncio.create_task(relay_ws_to_tcp(ws, writer, conn_id, uuid, speed_limiter)),
                asyncio.create_task(relay_tcp_to_ws(ws, reader, conn_id, uuid, speed_limiter)),
            },
            return_when=asyncio.FIRST_COMPLETED,
        )
        for t in pending:
            t.cancel()
            try:
                await t
            except asyncio.CancelledError:
                pass

        asyncio.create_task(m.save_state())

    except WebSocketDisconnect:
        pass
    except asyncio.TimeoutError:
        stats["total_errors"] += 1
        error_logs.append({"error": "connection timeout", "time": datetime.now().isoformat()})
    except Exception as exc:
        stats["total_errors"] += 1
        error_logs.append({"error": str(exc), "time": datetime.now().isoformat()})
        m.log_activity("error", f"خطای اتصال {ip}: {exc}", "err")
        logger.error(f"WS error [{conn_id}]: {exc}")
    finally:
        if writer:
            try:
                writer.close()
                await writer.wait_closed()
            except Exception:
                pass
        connections.pop(conn_id, None)
        # Release the IP so USER_IP_MAP reflects live concurrent connections
        try:
            asyncio.create_task(m.release_ip_for_link(uuid, ip))
        except Exception:
            pass
        m.log_activity("connection", f"اتصال قطع شد از {ip}", "info")
        logger.info(f"WS closed [{conn_id}] total={len(connections)}")


async def node_identity(request: Request):
    """Public handshake endpoint: a peer panel presents our security_token as
    X-Node-Key and gets back this panel's host/ip/flag + user count.

    This is the only endpoint a remote node is allowed to read, and it exposes
    nothing beyond identity — users, keys and configs stay local.
    """
    key = request.headers.get("X-API-Key") or request.headers.get("X-Node-Key") or request.query_params.get("key") or ""
    async with SETTINGS_LOCK:
        expected = _get_panel_api_key_sync()
    if not key or not expected or not secrets.compare_digest(str(key), expected):
        raise HTTPException(status_code=401, detail="invalid node key")
    host = SETTINGS.get("domain") or get_host()
    ident = await _node_identity(host)
    async with USERS_LOCK:
        users = len(USERS)
    default_iid = find_default_tls_ws_inbound_id()
    default_ib = dict(INBOUNDS.get(default_iid, {})) if default_iid else {}
    return {
        "ok": True, "host": host, "ip": ident.get("ip", ""), "flag": ident.get("flag", ""),
        "country_code": ident.get("country_code", ""), "country": ident.get("country_name", ""),
        "users": users, "version": "11.0",
        "default_tls_ws": {
            "id": default_iid or "", "name": default_ib.get("name", ""),
            "domain": default_ib.get("domain") or host,
            "port": default_ib.get("port") or 443,
            "external_port": default_ib.get("external_port") or 443,
            "network": default_ib.get("network", "ws"),
            "security": default_ib.get("security", "tls"),
            "path": str((default_ib.get("ws_settings") or {}).get("path") or "/ws/{uuid}"),
            "fingerprint": default_ib.get("fingerprint") or "chrome",
            "sni": default_ib.get("sni") or default_ib.get("domain") or host,
        },
    }


async def _ensure_user_sync_password(user_id: str, user: dict) -> str:
    pwd = str(user.get("node_sync_password") or "").strip()
    if len(pwd) >= 8:
        return pwd
    pwd = secrets.token_urlsafe(18)
    async with USERS_LOCK:
        current = USERS.get(user_id)
        if current is not None:
            current["node_sync_password"] = pwd
    return pwd


def _expire_days_from_user(user: dict) -> int:
    raw = user.get("expire_at")
    if not raw:
        return 0
    try:
        dt = datetime.fromisoformat(str(raw))
        days = int(max(0, (dt - datetime.now()).total_seconds() // 86400))
        return days
    except Exception:
        return 0


async def _sync_user_to_selected_nodes(user_id: str, user: dict, selected_override: list[str] | None = None, force_reset: bool = False) -> dict:
    """Authoritative Main Panel reconciliation for one user.

    Main Panel is the source of truth for user identity, UUID, limits, expiry,
    status and Node assignment. The remote panel is only the execution target.
    Selected Nodes are upserted; previously-synced but now-unselected Nodes are
    deleted. A failure on one Node never stops the others.
    """
    selected = [str(x) for x in (selected_override if selected_override is not None else _selected_node_ids_for_user(user)) if str(x).strip()]
    selected = list(dict.fromkeys(selected))
    previous = set(str(x) for x in (user.get("node_configs") or {}).keys())
    previous.update(str(x) for x in (user.get("node_sync_state") or {}).keys())
    targets = set(selected) | previous

    async with NODES_LOCK:
        nodes = {nid: dict(NODES[nid]) for nid in targets if nid in NODES}

    password = await _ensure_user_sync_password(user_id, user)
    cuuid = str(user.get("config_uuid") or "").strip()
    if not cuuid:
        return {"ok": False, "results": [], "error": "missing config_uuid"}

    results = []
    new_cfgs = dict(user.get("node_configs") or {})
    sync_states = dict(user.get("node_sync_state") or {})
    node_traffic = dict(user.get("node_traffic") or {})
    origin = SETTINGS.get("domain") or get_host()
    inbound_default = find_default_tls_ws_inbound_id() or ""

    for nid in targets:
        node = nodes.get(nid)
        if not node:
            continue
        if nid in selected:
            payload = {
                "username": user.get("username") or user_id,
                "password": password,
                "config_uuid": cuuid,
                "traffic_limit_gb": round(float(user.get("traffic_limit_bytes", 0)) / (1024 ** 3), 6) if user.get("traffic_limit_bytes", 0) else 0,
                "expire_days": _expire_days_from_user(user),
                "concurrent_connections": int(user.get("concurrent_connections") or 0),
                "speed_limit_mbps": float(user.get("speed_limit_mbps") or 0),
                "status": user.get("status", "active"),
                "inbound_id": inbound_default,
                "inbound_ids": [inbound_default] if inbound_default else [],
                "subscription_uuid": user.get("subscription_uuid") or "",
                "path": f"/ws/{cuuid}",
                "from_node": origin,
                "reset_traffic": bool(force_reset),
            }
            ok, remote_json, detail = await _remote_upsert_user(node, payload)
            status = "online" if ok else ("unauthorized" if detail == "unauthorized" else "error")
            if ok:
                cfg = str(remote_json.get("config") or "")
                if cfg:
                    new_cfgs[nid] = cfg
                remote_used = int(remote_json.get("traffic_used_bytes") or 0)
                node_traffic[nid] = remote_used
                sync_states[nid] = {
                    "status": "online",
                    "last_sync": datetime.now().isoformat(),
                    "last_error": "",
                    "traffic_used_bytes": remote_used,
                }
                async with NODES_LOCK:
                    if nid in NODES:
                        NODES[nid]["last_sync"] = datetime.now().isoformat()
                _pending_delete_remove(nid, cuuid)
            else:
                sync_states[nid] = {
                    "status": status,
                    "last_sync": sync_states.get(nid, {}).get("last_sync"),
                    "last_error": detail,
                    "traffic_used_bytes": node_traffic.get(nid, 0),
                }
                if detail == "unauthorized":
                    async with NODES_LOCK:
                        if nid in NODES:
                            NODES[nid]["status"] = "unauthorized"
                            NODES[nid]["last_status"] = "unauthorized"
                            NODES[nid]["last_error"] = detail
            results.append({"node_id": nid, "name": node.get("name") or nid, "ok": ok, "status": status, "detail": detail})
        else:
            ok, detail = await _remote_delete_user(node, cuuid)
            if ok:
                new_cfgs.pop(nid, None)
                sync_states.pop(nid, None)
                node_traffic.pop(nid, None)
                _pending_delete_remove(nid, cuuid)
            else:
                _pending_delete_add(nid, cuuid, str(user.get("username") or user_id))
                sync_states[nid] = {
                    "status": "delete_pending",
                    "last_sync": sync_states.get(nid, {}).get("last_sync"),
                    "last_error": detail,
                    "traffic_used_bytes": node_traffic.get(nid, 0),
                }
            results.append({"node_id": nid, "name": node.get("name") or nid, "ok": ok, "status": "deleted" if ok else "delete_pending", "detail": detail})

    aggregate = sum(int(v or 0) for nid, v in node_traffic.items() if nid in selected)
    async with USERS_LOCK:
        current = USERS.get(user_id)
        if current is not None:
            current["node_configs"] = {nid: cfg for nid, cfg in new_cfgs.items() if nid in selected}
            current["node_sync_state"] = sync_states
            current["node_traffic"] = node_traffic
            current["node_traffic_used_bytes"] = aggregate
            snapshot = dict(current)
        else:
            snapshot = dict(user)
    await save_state()
    return {"ok": True, "results": results, "selected": selected, "node_traffic_used_bytes": aggregate}


async def refresh_all_selected_users() -> dict:
    async with USERS_LOCK:
        users = [(uid, dict(u)) for uid, u in USERS.items()]
    results = []
    for uid, user in users:
        selected = _selected_node_ids_for_user(user)
        if selected or user.get("node_configs"):
            try:
                results.append(await _sync_user_to_selected_nodes(uid, user, selected))
            except Exception as exc:
                logger.warning("Node reconciliation failed for %s: %s", uid, exc)
                results.append({"ok": False, "user_id": uid, "error": str(exc)[:160]})
    await save_state()
    return {"ok": True, "users": len(results), "results": results}


async def _poll_node_traffic(node_id: str, node: dict):
    """Pull real traffic counters from the remote panel for selected users."""
    async with USERS_LOCK:
        candidates = [
            (uid, dict(u)) for uid, u in USERS.items()
            if node_id in _selected_node_ids_for_user(u)
        ]
    if not candidates:
        return
    for offset in range(0, len(candidates), 10):
        batch = candidates[offset:offset + 10]
        polled = await asyncio.gather(*[
            _sync_node_traffic(node_id, node, u) for _, u in batch
        ], return_exceptions=True)
        async with USERS_LOCK:
            for (uid, user), row in zip(batch, polled):
                if not isinstance(row, tuple) or len(row) != 3:
                    continue
                ok, used, detail = row
                current = USERS.get(uid)
                if current is None:
                    continue
                traffic = dict(current.get("node_traffic") or {})
                states = dict(current.get("node_sync_state") or {})
                if ok:
                    traffic[node_id] = int(used)
                    st = dict(states.get(node_id) or {})
                    st.update({"status": "online", "traffic_used_bytes": int(used), "last_error": ""})
                    states[node_id] = st
                elif detail == "unauthorized":
                    st = dict(states.get(node_id) or {})
                    st.update({"status": "unauthorized", "last_error": detail})
                    states[node_id] = st
                current["node_traffic"] = traffic
                selected_now = _selected_node_ids_for_user(current)
                current["node_traffic_used_bytes"] = sum(int(traffic.get(nid) or 0) for nid in selected_now)
                current["node_sync_state"] = states


async def refresh_node_inbound_configs(inbound_id: str = "Node"):
    """Reconcile every User attached to a Node selector inbound."""
    async with USERS_LOCK:
        users = [(uid, dict(u)) for uid, u in USERS.items()
                 if inbound_id in list(u.get("inbound_ids") or [])]
    for uid, user in users:
        try:
            await _sync_user_to_selected_nodes(uid, user)
        except Exception as exc:
            logger.warning("refresh_node_inbound_configs failed for user %s: %s", uid, exc)
    await save_state()


# ══════════════════════════════════════════════════════════════════════════════
# GROUP MANAGEMENT SYSTEM
# ══════════════════════════════════════════════════════════════════════════════

@app.get("/api/groups")
async def list_groups(_=Depends(require_auth)):
    """List all groups with user count."""
    async with GROUPS_LOCK:
        snap = dict(GROUPS)
    result = []
    for gid, g in snap.items():
        user_ids = g.get("user_ids", [])
        result.append({
            "group_id": gid,
            "name": g.get("name"),
            "description": g.get("description", ""),
            "user_count": len(user_ids),
            "user_ids": user_ids,
            "speed_limit": g.get("speed_limit", 0),
            "traffic_limit": g.get("traffic_limit", 0),
            "expire_days": g.get("expire_days", 0),
            "ip_pool": g.get("ip_pool", []),
            "rules": g.get("rules", {}),
            "created_at": g.get("created_at"),
        })
    result.sort(key=lambda x: x.get("created_at") or "", reverse=True)
    return {"groups": result}


@app.post("/api/groups")
async def create_group(request: Request, _=Depends(require_auth)):
    """Create a new group."""
    body = await request.json()
    name = (body.get("name") or "گروه جدید").strip()[:60]
    description = (body.get("description") or "").strip()[:200]
    speed_limit = int(body.get("speed_limit") or 0)
    traffic_limit = int(body.get("traffic_limit") or 0)
    expire_days = int(body.get("expire_days") or 0)

    group_id = generate_short_id()
    async with GROUPS_LOCK:
        GROUPS[group_id] = {
            "name": name,
            "description": description,
            "user_ids": [],
            "ip_pool": body.get("ip_pool", []),
            "rules": body.get("rules", {}),
            "speed_limit": speed_limit,
            "traffic_limit": traffic_limit,
            "expire_days": expire_days,
            "created_at": datetime.now().isoformat(),
        }
    asyncio.create_task(save_state())
    log_activity("group", f"گروه «{name}» ساخته شد", "ok")
    return {"ok": True, "group_id": group_id, **GROUPS[group_id]}


@app.patch("/api/groups/{group_id}")
async def update_group(group_id: str, request: Request, _=Depends(require_auth)):
    """Update an existing group."""
    body = await request.json()
    async with GROUPS_LOCK:
        g = GROUPS.get(group_id)
        if not g:
            raise HTTPException(status_code=404, detail="group not found")
        if "name" in body:
            g["name"] = str(body["name"])[:60]
        if "description" in body:
            g["description"] = str(body["description"])[:200]
        if "speed_limit" in body:
            g["speed_limit"] = int(body["speed_limit"])
        if "traffic_limit" in body:
            g["traffic_limit"] = int(body["traffic_limit"])
        if "expire_days" in body:
            g["expire_days"] = int(body["expire_days"])
        if "ip_pool" in body:
            g["ip_pool"] = list(body["ip_pool"])
        if "rules" in body:
            g["rules"] = dict(body["rules"])
    asyncio.create_task(save_state())
    log_activity("group", f"گروه «{g.get('name', group_id)}» ویرایش شد", "info")
    return {"ok": True}


@app.delete("/api/groups/{group_id}")
async def delete_group(group_id: str, _=Depends(require_auth)):
    """Delete a group and unlink all users from it."""
    async with GROUPS_LOCK:
        g = GROUPS.pop(group_id, None)
        if not g:
            raise HTTPException(status_code=404, detail="group not found")
        name = g.get("name", group_id)
        user_ids = g.get("user_ids", [])
    asyncio.create_task(save_state())
    log_activity("group", f"گروه «{name}» حذف شد", "warn")
    return {"ok": True, "deleted": group_id, "unlinked_users": len(user_ids)}


@app.post("/api/groups/{group_id}/users")
async def add_user_to_group(group_id: str, request: Request, _=Depends(require_auth)):
    """Add a user to a group."""
    body = await request.json()
    user_id = str(body.get("user_id", ""))
    if not user_id:
        raise HTTPException(status_code=400, detail="user_id is required")

    async with USERS_LOCK:
        if user_id not in USERS:
            raise HTTPException(status_code=404, detail="user not found")

    async with GROUPS_LOCK:
        g = GROUPS.get(group_id)
        if not g:
            raise HTTPException(status_code=404, detail="group not found")
        ids = g.setdefault("user_ids", [])
        if user_id not in ids:
            ids.append(user_id)
    asyncio.create_task(save_state())
    log_activity("group", f"کاربر «{user_id}» به گروه «{g.get('name', group_id)}» اضافه شد", "info")
    return {"ok": True}


@app.delete("/api/groups/{group_id}/users/{user_id}")
async def remove_user_from_group(group_id: str, user_id: str, _=Depends(require_auth)):
    """Remove a user from a group."""
    async with GROUPS_LOCK:
        g = GROUPS.get(group_id)
        if not g:
            raise HTTPException(status_code=404, detail="group not found")
        ids = g.get("user_ids", [])
        if user_id in ids:
            ids.remove(user_id)
        else:
            raise HTTPException(status_code=404, detail="user not in group")
    asyncio.create_task(save_state())
    log_activity("group", f"کاربر «{user_id}» از گروه «{g.get('name', group_id)}» حذف شد", "info")
    return {"ok": True}


@app.get("/api/groups/{group_id}/subscription")
async def group_subscription(group_id: str, _=Depends(require_auth)):
    """Generate subscription link for a group — base64-encoded configs of all active users."""
    async with GROUPS_LOCK:
        g = GROUPS.get(group_id)
        if not g:
            raise HTTPException(status_code=404, detail="group not found")
        user_ids = list(g.get("user_ids", []))

    async with USERS_LOCK:
        snap = dict(USERS)

    configs = []
    for uid in user_ids:
        u = snap.get(uid)
        if u and is_user_allowed(u):
            cfg = generate_user_config(uid, u, u.get("inbound_id"))
            if cfg:
                configs.append(cfg)

    if not configs:
        raise HTTPException(status_code=404, detail="no active users in group")

    content = base64.b64encode("\n".join(configs).encode()).decode()
    host = SETTINGS.get("domain") or get_host()
    return {
        "group_id": group_id,
        "group_name": g.get("name"),
        "active_users": len(configs),
        "total_users": len(user_ids),
        "subscription_url": f"https://{host}/api/groups/{group_id}/subscription",
        "encoded_config": content,
    }


# ══════════════════════════════════════════════════════════════════════════════
# IP POOL MANAGEMENT
# ══════════════════════════════════════════════════════════════════════════════

@app.get("/api/ips")
async def list_ips(_=Depends(require_auth)):
    """List all IPs in the pool with status."""
    async with IP_POOL_LOCK:
        ips = list(IP_POOL)
    async with IP_BLACKLIST_LOCK:
        bl = set(IP_BLACKLIST)
    for entry in ips:
        entry["blacklisted"] = entry["ip"] in bl
    return {"ips": ips, "total": len(ips), "blacklisted_count": len(bl)}


@app.post("/api/ips")
async def add_ip(request: Request, _=Depends(require_auth)):
    """Add an IP to the pool."""
    body = await request.json()
    ip_addr = (body.get("ip") or "").strip()
    if not ip_addr:
        raise HTTPException(status_code=400, detail="ip is required")
    async with IP_POOL_LOCK:
        if any(e["ip"] == ip_addr for e in IP_POOL):
            raise HTTPException(status_code=409, detail="ip already in pool")
        entry = {
            "ip": ip_addr,
            "status": body.get("status", "active"),
            "latency_ms": body.get("latency_ms", 0),
            "location": body.get("location", "Unknown"),
            "assigned_user": body.get("assigned_user"),
            "last_check": datetime.now().isoformat(),
        }
        IP_POOL.append(entry)
    asyncio.create_task(save_state())
    log_activity("ip", f"IP «{ip_addr}» به مخزن اضافه شد", "info")
    return {"ok": True, "ip": entry}


@app.delete("/api/ips")
async def remove_ip(request: Request, _=Depends(require_auth)):
    """Remove an IP from the pool."""
    body = await request.json()
    ip_addr = (body.get("ip") or "").strip()
    if not ip_addr:
        raise HTTPException(status_code=400, detail="ip is required")
    async with IP_POOL_LOCK:
        before = len(IP_POOL)
        IP_POOL[:] = [e for e in IP_POOL if e["ip"] != ip_addr]
        if len(IP_POOL) == before:
            raise HTTPException(status_code=404, detail="ip not found in pool")
    asyncio.create_task(save_state())
    log_activity("ip", f"IP «{ip_addr}» از مخزن حذف شد", "warn")
    return {"ok": True, "deleted": ip_addr}


@app.post("/api/ips/blacklist")
async def blacklist_ip(request: Request, _=Depends(require_auth)):
    """Add an IP to the blacklist."""
    body = await request.json()
    ip_addr = (body.get("ip") or "").strip()
    if not ip_addr:
        raise HTTPException(status_code=400, detail="ip is required")
    async with IP_BLACKLIST_LOCK:
        IP_BLACKLIST.add(ip_addr)
    asyncio.create_task(save_state())
    log_activity("ip", f"IP «{ip_addr}» به لیست سیاه اضافه شد", "warn")
    return {"ok": True, "blacklisted": ip_addr}


@app.delete("/api/ips/blacklist")
async def unblacklist_ip(request: Request, _=Depends(require_auth)):
    """Remove an IP from the blacklist."""
    body = await request.json()
    ip_addr = (body.get("ip") or "").strip()
    if not ip_addr:
        raise HTTPException(status_code=400, detail="ip is required")
    async with IP_BLACKLIST_LOCK:
        if ip_addr not in IP_BLACKLIST:
            raise HTTPException(status_code=404, detail="ip not in blacklist")
        IP_BLACKLIST.discard(ip_addr)
    asyncio.create_task(save_state())
    log_activity("ip", f"IP «{ip_addr}» از لیست سیاه خارج شد", "info")
    return {"ok": True, "removed": ip_addr}


@app.post("/api/ips/assign")
async def assign_ip_to_user(request: Request, _=Depends(require_auth)):
    """Assign an IP from the pool to a user."""
    body = await request.json()
    user_id = str(body.get("user_id", ""))
    ip_addr = str(body.get("ip", ""))
    if not user_id or not ip_addr:
        raise HTTPException(status_code=400, detail="user_id and ip are required")

    async with USERS_LOCK:
        if user_id not in USERS:
            raise HTTPException(status_code=404, detail="user not found")

    async with IP_POOL_LOCK:
        entry = next((e for e in IP_POOL if e["ip"] == ip_addr), None)
        if not entry:
            raise HTTPException(status_code=404, detail="ip not found in pool")
        entry["assigned_user"] = user_id
        entry["status"] = "assigned"

    async with USER_IP_MAP_LOCK:
        USER_IP_MAP[user_id].add(ip_addr)
        IP_MANUAL[user_id].add(ip_addr)

    asyncio.create_task(save_state())
    log_activity("ip", f"IP «{ip_addr}» به کاربر «{user_id}» اختصاص یافت", "info")
    return {"ok": True, "user_id": user_id, "ip": ip_addr}


@app.get("/api/ips/test")
async def test_ips(_=Depends(require_auth)):
    """Return simulated ping results for pool IPs."""
    import random
    async with IP_POOL_LOCK:
        ips = list(IP_POOL)
    results = []
    for entry in ips:
        latency = random.randint(20, 350)
        status = "ok" if latency < 300 else "timeout"
        results.append({
            "ip": entry["ip"],
            "latency_ms": latency,
            "status": status,
            "location": entry.get("location", "Unknown"),
            "assigned_user": entry.get("assigned_user"),
            "tested_at": datetime.now().isoformat(),
        })
    results.sort(key=lambda x: x["latency_ms"])
    return {"results": results, "tested_at": datetime.now().isoformat()}


@app.get("/api/ips/check")
async def check_ip(request: Request, _=Depends(require_auth)):
    """Check if an IP is in the blacklist."""
    ip_addr = request.query_params.get("ip", "").strip()
    if not ip_addr:
        raise HTTPException(status_code=400, detail="ip query param is required")
    async with IP_BLACKLIST_LOCK:
        blacklisted = ip_addr in IP_BLACKLIST
    return {"ip": ip_addr, "blacklisted": blacklisted}


# ══════════════════════════════════════════════════════════════════════════════
# LIVE SERVER STATS — Helpers & WebSocket
# ══════════════════════════════════════════════════════════════════════════════

ws_client_count = 0
WS_LIVE_CLIENTS: set = set()

def get_live_stats() -> dict:
    """Get real server stats using psutil with fallback."""
    conn_count = len(connections)
    cpu_count = os.cpu_count() or 1
    swap_pct = swap_used_gb = swap_total_gb = 0.0
    tcp_connections, udp_connections = conn_count, 0
    public_ipv4 = str(SETTINGS.get("server_ip") or "").strip()
    public_ipv6 = ""
    net_sent_bytes = net_recv_bytes = 0
    try:
        import psutil as _ps
        cpu_pct = round(_ps.cpu_percent(interval=0.3), 1)
        cpu_count = int(_ps.cpu_count(logical=True) or cpu_count)
        mem = _ps.virtual_memory()
        ram_pct = round(mem.percent, 1)
        ram_used_gb = round(mem.used / (1024**3), 2)
        ram_total_gb = round(mem.total / (1024**3), 2)
        swap = _ps.swap_memory()
        swap_pct = round(float(swap.percent or 0), 1)
        swap_used_gb = round(swap.used / (1024**3), 2)
        swap_total_gb = round(swap.total / (1024**3), 2)
        disk = _ps.disk_usage('/')
        disk_pct = round(disk.percent, 1)
        disk_used_gb = round(disk.used / (1024**3), 2)
        disk_total_gb = round(disk.total / (1024**3), 2)
        try:
            net_connections = _ps.net_connections(kind="inet")
            tcp_connections = sum(
                1 for item in net_connections
                if item.type == socket.SOCK_STREAM and item.status == _ps.CONN_ESTABLISHED
            )
            udp_connections = sum(
                1 for item in net_connections
                if item.type == socket.SOCK_DGRAM and bool(item.raddr)
            )
        except Exception:
            # Container permissions can hide the process-wide socket table.
            tcp_connections, udp_connections = conn_count, 0
        try:
            for addresses in _ps.net_if_addrs().values():
                for address in addresses:
                    if address.family != socket.AF_INET6:
                        continue
                    candidate = str(address.address or "").split("%", 1)[0]
                    try:
                        parsed = ipaddress.ip_address(candidate)
                        if parsed.version == 6 and parsed.is_global and not parsed.is_loopback:
                            public_ipv6 = str(parsed)
                            break
                    except ValueError:
                        continue
                if public_ipv6:
                    break
        except Exception:
            pass
        net = _ps.net_io_counters()
        net_sent_bytes = int(net.bytes_sent)
        net_recv_bytes = int(net.bytes_recv)
        net_sent_mb = round(net.bytes_sent / (1024**2), 2)
        net_recv_mb = round(net.bytes_recv / (1024**2), 2)
        network_mbps = round(max((net.bytes_sent + net.bytes_recv) / (1024**2) / max(uptime_secs(), 1) * 8, 0.5), 2)
    except Exception:
        cpu_pct = round(min(conn_count * 0.3 + 5, 95), 1)
        ram_pct = round(min(45 + len(USERS) * 0.5 + conn_count * 0.1, 95), 1)
        ram_used_gb = round(ram_pct / 100 * 8, 2)
        ram_total_gb = 8
        disk_pct = round(min(25 + len(LINKS) * 0.02 + len(USERS) * 0.1, 90), 1)
        disk_used_gb = round(disk_pct / 100 * 50, 2)
        disk_total_gb = 50
        net_sent_mb = 0
        net_recv_mb = 0
        net_sent_bytes = net_recv_bytes = 0
        network_mbps = 2.5
        tcp_connections, udp_connections = conn_count, 0
    # Calculate total traffic from all users
    total_used = sum(u.get("traffic_used_bytes", 0) for u in USERS.values())
    total_limit = sum(u.get("traffic_limit_bytes", 0) for u in USERS.values())
    return {
        "cpu_percent": max(0, cpu_pct),
        "cpu_count": cpu_count,
        "ram_percent": max(0, ram_pct),
        "ram_used_gb": ram_used_gb,
        "ram_total_gb": ram_total_gb,
        "swap_percent": max(0, swap_pct),
        "swap_used_gb": swap_used_gb,
        "swap_total_gb": swap_total_gb,
        "disk_percent": max(0, disk_pct),
        "disk_used_gb": disk_used_gb,
        "disk_total_gb": disk_total_gb,
        "network_mbps": network_mbps,
        "net_sent_bytes": net_sent_bytes,
        "net_recv_bytes": net_recv_bytes,
        "net_sent_mb": net_sent_mb,
        "net_recv_mb": net_recv_mb,
        "net_total_mb": round(net_sent_mb + net_recv_mb, 2),
        "active_connections": conn_count,
        "tcp_connections": tcp_connections,
        "udp_connections": udp_connections,
        "public_ipv4": public_ipv4,
        "public_ipv6": public_ipv6,
        "ws_connections": ws_client_count,
        "total_users": len(USERS),
        "total_traffic_used_tb": round(total_used / (1024**4), 3),
        "total_traffic_used_gb": round(total_used / (1024**3), 2),
        "total_traffic_limit_tb": round(total_limit / (1024**4), 3) if total_limit > 0 else 0,
        "uptime": uptime(),
        "uptime_seconds": uptime_secs(),
        "timestamp": datetime.now().isoformat(),
    }


@app.websocket("/ws/live")
async def websocket_live_stats(websocket: WebSocket):
    global ws_client_count
    await websocket.accept()
    ws_client_count += 1
    WS_LIVE_CLIENTS.add(websocket)
    try:
        while True:
            try:
                stats_data = get_live_stats()
                await websocket.send_json(stats_data)
                await asyncio.sleep(2)
            except WebSocketDisconnect:
                break
            except Exception:
                break
    finally:
        ws_client_count = max(0, ws_client_count - 1)
        WS_LIVE_CLIENTS.discard(websocket)


# ══════════════════════════════════════════════════════════════════════════════
# IP LIMIT ENFORCEMENT
# ══════════════════════════════════════════════════════════════════════════════

@app.post("/api/users/{user_id}/ip-check")
async def check_user_ip_limit(user_id: str, _=Depends(require_auth)):
    """Check if a user is within their IP limit."""
    async with USERS_LOCK:
        u = USERS.get(user_id)
        if not u:
            raise HTTPException(status_code=404, detail="user not found")
        username = u.get("username")

    async with USER_IP_MAP_LOCK:
        ip_count = len(USER_IP_MAP.get(user_id, set()))

    async with SETTINGS_LOCK:
        max_ip = SETTINGS.get("max_ip_per_user", 3)

    within_limit = ip_count < max_ip
    return {
        "user_id": user_id,
        "username": username,
        "current_ip_count": ip_count,
        "max_ip_per_user": max_ip,
        "within_limit": within_limit,
        "ips": list(USER_IP_MAP.get(user_id, set())),
    }


async def _resolve_user_id_for_link(uuid: str) -> str | None:
    """Map a link/config UUID back to its owning user id.

    Priority: LINKS[link].user_id (explicit link) → USERS entry whose
    config_uuid matches (user-driven links) → a USERS key equal to the uuid.
    """
    async with LINKS_LOCK:
        link = LINKS.get(uuid)
        if link and link.get("user_id"):
            return link["user_id"]
    for uid, u in USERS.items():
        if (u.get("config_uuid") or "") == uuid:
            return uid
    if uuid in USERS:
        return uuid
    return None


def _parse_proxy_entry(entry: str) -> dict | None:
    """Parse a proxy entry like the BPB worker does.

    Accepts: ip:port, user:pass@ip:port, socks5://user:pass@ip:port,
    http://ip:port, https://ip:port. Auth may be plain "user:pass" or a
    base64 blob. Returns {protocol, username, password, hostname, port}
    or None on invalid input.
    """
    import base64 as _b64
    import re as _re
    from urllib.parse import unquote as _unquote

    if not entry:
        return None
    e = str(entry).strip()
    # Strip leading protocol
    proto = "http"
    m = _re.match(r"^(socks5|socks4|http|https|turn|sstp)://", e, _re.I)
    protocol_explicit = bool(m)
    if m:
        proto = m.group(1).lower()
        e = e[m.end():]
    # Drop fragment
    e = e.split("#")[0].strip()

    at = e.rfind("@")
    hostpart = e[at + 1:] if at != -1 else e
    authpart = e[:at] if at != -1 else ""
    username = password = None
    if authpart:
        # base64-encoded auth (worker supports it)
        b64re = _re.compile(r"^(?:[A-Z0-9+/]{4})*(?:[A-Z0-9+/]{2}==|[A-Z0-9+/]{3}=)?$", _re.I)
        a = authpart.replace("%3D", "=")
        if ":" not in a and b64re.match(a):
            try:
                a = _b64.b64decode(a).decode("utf-8", "ignore")
            except Exception:
                a = authpart
        if ":" in a:
            username, password = a.split(":", 1)
            username, password = _unquote(username), _unquote(password)
        else:
            return None
    if hostpart.startswith("["):
        # IPv6 [::1]:port
        if "]:" in hostpart:
            h, _, rest = hostpart.partition("]:")
            hostname = h[1:]
            pport = rest.strip()
        else:
            hostname, pport = hostpart[1:-1], ""
    elif ":" in hostpart:
        hostname, _, pport = hostpart.rpartition(":")
    else:
        hostname, pport = hostpart, ""
    try:
        port = int(pport) if pport else 80
    except ValueError:
        return None
    if not hostname:
        return None
    return {"protocol": proto, "protocol_explicit": protocol_explicit,
            "username": username, "password": password,
            "hostname": hostname, "port": port}


async def _close_writer_safely(wtr):
    try:
        wtr.close()
        await wtr.wait_closed()
    except Exception:
        pass


async def _socks5_connect(proxy: dict, address: str, port: int):
    """SOCKS5 CONNECT through the proxy, mirroring the worker's socks5Connect."""
    import socket as _sock
    rdr, wtr = await asyncio.wait_for(
        asyncio.open_connection(proxy["hostname"], proxy["port"]), timeout=4.0
    )
    try:
        # Method negotiation
        methods = bytes([0x05, 0x02, 0x00, 0x02]) if proxy.get("username") else bytes([0x05, 0x01, 0x00])
        wtr.write(methods)
        await wtr.drain()
        resp = await asyncio.wait_for(rdr.readexactly(2), timeout=4.0)
        if resp[1] == 0x02:
            if not proxy.get("username"):
                raise ConnectionError("socks5 requires auth")
            ub = proxy["username"].encode()
            pb = proxy["password"].encode()
            if len(ub) > 255 or len(pb) > 255:
                raise ConnectionError("socks5 credentials exceed 255 bytes")
            wtr.write(bytes([0x01, len(ub)]) + ub + bytes([len(pb)]) + pb)
            await wtr.drain()
            auth = await asyncio.wait_for(rdr.readexactly(2), timeout=4.0)
            if auth[1] != 0x00:
                raise ConnectionError("socks5 auth failed")
        elif resp[1] != 0x00:
            raise ConnectionError(f"socks5 unsupported auth method {resp[1]}")
        return await _socks5_connect_send(proxy, address, port, rdr, wtr, _sock)
    except BaseException:
        await _close_writer_safely(wtr)
        raise


async def _socks5_connect_send(proxy: dict, address: str, port: int, rdr, wtr, _sock):
    """Send the SOCKS5 CONNECT packet and consume the full reply."""
    # CONNECT
    try:
        try:
            hb = _sock.inet_aton(address)
            atyp = 0x01
        except OSError:
            if ":" in address:  # IPv6
                atyp, hb = 0x04, _sock.inet_pton(_sock.AF_INET6, address)
            else:  # domain
                eb = address.encode()
                atyp, hb = 0x03, bytes([len(eb)]) + eb
        pkt = bytes([0x05, 0x01, 0x00, atyp]) + hb + bytes([port >> 8, port & 0xff])
        wtr.write(pkt)
        await wtr.drain()
        resp = await asyncio.wait_for(rdr.readexactly(4), timeout=4.0)
        if resp[1] != 0x00:
            raise ConnectionError(f"socks5 connect failed code={resp[1]}")
        # Consume the reply's BND.ADDR + BND.PORT so those bytes don't leak into
        # the relay's first read of the tunneled stream (RFC 1928 reply = VER REP
        # RSV ATYP BND.ADDR BND.PORT). ATYP of the reply drives the length.
        ratyp = resp[3]
        if ratyp == 0x01:
            await asyncio.wait_for(rdr.readexactly(4 + 2), timeout=4.0)
        elif ratyp == 0x04:
            await asyncio.wait_for(rdr.readexactly(16 + 2), timeout=4.0)
        elif ratyp == 0x03:
            ln = (await asyncio.wait_for(rdr.readexactly(1), timeout=4.0))[0]
            await asyncio.wait_for(rdr.readexactly(ln + 2), timeout=4.0)
        return rdr, wtr
    except BaseException:
        await _close_writer_safely(wtr)
        raise


async def _socks4_connect(proxy: dict, address: str, port: int):
    """Open a SOCKS4/SOCKS4a CONNECT stream (SOCKS4 has no password auth)."""
    import socket as _sock
    host = str(address or "").strip()
    try:
        address_bytes = _sock.inet_aton(host)
        domain = ""
    except OSError:
        if ":" in host:
            raise ConnectionError("SOCKS4 does not support IPv6 destinations")
        domain = host.encode("idna")
        if not domain or len(domain) > 255:
            raise ConnectionError("invalid SOCKS4a destination")
        address_bytes = b"\x00\x00\x00\x01"
    user_id = str(proxy.get("username") or "").encode()[:255]
    packet = (b"\x04\x01" + int(port).to_bytes(2, "big") + address_bytes
              + user_id + b"\x00" + (domain + b"\x00" if domain else b""))
    rdr, wtr = await asyncio.wait_for(
        asyncio.open_connection(proxy["hostname"], proxy["port"]), timeout=3.5
    )
    try:
        wtr.write(packet)
        await wtr.drain()
        resp = await asyncio.wait_for(rdr.readexactly(8), timeout=3.5)
        if resp[0] not in (0, 4) or resp[1] != 90:
            raise ConnectionError(f"SOCKS4 connect failed code={resp[1]}")
        return rdr, wtr
    except BaseException:
        await _close_writer_safely(wtr)
        raise


async def _http_connect(proxy: dict, address: str, port: int, tls: bool = False):
    """Open an HTTP CONNECT stream; HTTPS proxies use TLS to the proxy host."""
    import ssl as _ssl
    ssl_context = _ssl.create_default_context() if tls else None
    tls_server_name = str(proxy.get("hostname") or "") if tls else None
    if tls:
        # An IP address cannot match a DNS-name certificate SAN. Keep normal CA
        # chain validation, but for IP-literal proxy endpoints omit hostname
        # verification and SNI; domain endpoints retain full verification.
        tls_host = tls_server_name.strip().strip("[]").split("%", 1)[0]
        try:
            ipaddress.ip_address(tls_host)
        except ValueError:
            pass
        else:
            ssl_context.check_hostname = False
            tls_server_name = None
    rdr, wtr = await asyncio.wait_for(
        asyncio.open_connection(
            proxy["hostname"], proxy["port"], ssl=ssl_context,
            server_hostname=tls_server_name,
        ), timeout=3.5
    )
    try:
        host_header = f"[{address}]" if ":" in address else address
        auth = ""
        if proxy.get("username"):
            import base64 as _b64
            token = _b64.b64encode(f"{proxy['username']}:{proxy.get('password') or ''}".encode()).decode()
            auth = f"Proxy-Authorization: Basic {token}\r\n"
        req = (f"CONNECT {host_header}:{port} HTTP/1.1\r\n"
               f"Host: {host_header}:{port}\r\n{auth}"
               f"User-Agent: Mozilla/5.0\r\nConnection: keep-alive\r\n\r\n")
        wtr.write(req.encode())
        await wtr.drain()
        status = await asyncio.wait_for(rdr.readline(), timeout=3.5)
        while True:
            line = await asyncio.wait_for(rdr.readline(), timeout=3.5)
            if line in (b"\r\n", b"\n", b""):
                break
        if not re.search(rb"HTTP/\d\.\d 200", status):
            raise ConnectionError(f"http connect failed {status.decode(errors='ignore').strip()}")
        return rdr, wtr
    except BaseException:
        await _close_writer_safely(wtr)
        raise


_PROXY_DOH_CACHE: dict = {}   # (host, type) -> list[str]


async def _resolve_proxy_targets(token: str):
    """Resolve a proxy token to concrete IPv4/IPv6 targets.

    Supports:
      - IP:PORT
      - user:pass@host:PORT
      - socks5://user:pass@host:PORT
      - domain.tp8443
      - plain domains (default port 443 for proxy lists)

    Authentication/scheme are kept by _build_proxy_candidates(); this helper
    only returns host/port pairs.
    """
    import ipaddress as _ipa

    token = str(token or "").strip()
    if not token:
        return []

    raw = re.sub(r"^(?:socks5|socks4|http|https|turn|sstp)://", "", token, flags=re.I)
    # Credentials do not belong in DNS hostnames.
    if "@" in raw:
        raw = raw.rsplit("@", 1)[1]

    host = raw
    port = 443

    # Bracketed IPv6.
    if host.startswith("[") and "]" in host:
        close = host.find("]")
        base = host[:close + 1]
        rest = host[close + 1:]
        host = base
        if rest.startswith(":"):
            try:
                port = int(rest[1:].strip())
            except ValueError:
                port = 443
    elif ":" in host:
        possible_host, possible_port = host.rsplit(":", 1)
        if possible_port.isdigit():
            host = possible_host
            port = int(possible_port)

    # Custom .tpN notation used by the worker/source lists.
    tp_m = re.search(r"\.tp(\d+)$", host, re.I)
    if tp_m:
        port = int(tp_m.group(1))
        host = re.sub(r"\.tp\d+$", "", host, flags=re.I)

    host = host.strip("[]").strip()
    if not host or not 1 <= port <= 65535:
        return []

    def _is_ip(h: str) -> bool:
        try:
            _ipa.ip_address(h)
            return True
        except ValueError:
            return False

    if _is_ip(host):
        return [[host, port]]

    cache_key = (host.lower(), "IP")
    cache_hit = _PROXY_DOH_CACHE.get(cache_key)
    if cache_hit and cache_hit["expires"] > time.time():
        return [[ip, port] for ip in cache_hit["ips"]]

    try:
        infos = await asyncio.wait_for(
            asyncio.to_thread(
                lambda: [i[4][0] for i in socket.getaddrinfo(
                    host, None, type=socket.SOCK_STREAM
                )]
            ),
            timeout=2.5,
        )
        ips = list(dict.fromkeys(infos))
        if ips:
            _PROXY_DOH_CACHE[cache_key] = {
                "ips": ips,
                "expires": time.time() + 300,
            }
        return [[ip, port] for ip in ips]
    except Exception:
        return [[host, port]]


def _build_vless_connect_header(uuid: str, address: str, port: int) -> bytes:
    """Rebuild a VLESS CONNECT header for a raw relay (ZEUS-style).

    The proxy's relay reads this header, connects to `address:port`, and then
    tunnels the remaining payload (which the caller writes right after this
    header). Format: version(1) uuid(16) opt_len(1) cmd(1) port(2) atype(1) addr.
    """
    import socket as _sock
    try:
        hb = _sock.inet_aton(address)
        atype, ab = 0x01, hb
    except OSError:
        if ":" in address:
            atype, ab = 0x04, _sock.inet_pton(_sock.AF_INET6, address)
        else:
            eb = address.encode()
            atype, ab = 0x03, bytes([len(eb)]) + eb
    raw_uuid = uuid.replace("-", "")
    if len(raw_uuid) != 32:
        raw_uuid = (raw_uuid + "0" * 32)[:32]
    ubytes = bytes.fromhex(raw_uuid)
    return (b"\x00" + ubytes + b"\x00\x01"
            + bytes([port >> 8, port & 0xff]) + bytes([atype]) + ab)


async def proxy_connect(
    uuid: str, address: str, port: int, proxy_override: str = None,
    require_proxy: bool = False,
):
    """Open an outbound stream using the lowest-latency viable proxy path.

    The relay does not split one TCP stream across several sockets. Instead it
    races independent proxy paths for each browser-created connection. This is
    safe for HTTP/TLS/WebSocket streams and reduces connect-time variance.
    """
    user_id = await _resolve_user_id_for_link(uuid)
    entries: list[str] = []

    if proxy_override:
        entries = [proxy_override.strip()]
    elif user_id:
        async with USERS_LOCK:
            user = USERS.get(user_id)
            if user:
                entries = [
                    str(item).strip()
                    for item in (user.get("proxy_ips") or [])
                    if str(item).strip()
                ]

    if entries:
        candidates: list[dict] = []

        for entry in entries:
            try:
                targets = await _resolve_proxy_targets(entry)
                candidates.extend(
                    _build_proxy_candidates(entry, targets)
                )
            except Exception:
                continue

        unique: dict[str, dict] = {}
        for candidate in candidates:
            unique.setdefault(
                _relay_proxy_key(candidate), candidate
            )

        ordered = await _relay_rank_proxies(
            list(unique.values())
        )
        result = await _race_proxy_candidates(
            ordered, address, port, uuid
        )
        if result:
            conn, proxy, elapsed_ms = result
            _tune_relay_socket(conn[1])
            logger.info(
                "proxy_connect[race] %s:%s via %s:%s %.1fms",
                address,
                port,
                proxy.get("hostname"),
                proxy.get("port"),
                elapsed_ms,
            )
            return conn

        logger.warning(
            "proxy_connect pool failed for %s",
            ",".join(entries)[:300],
        )
        if require_proxy:
            # A proxy-bound config must never fall back to direct egress:
            # that would silently send the user's traffic out of the panel host
            # instead of through the proxy they paid for.
            raise ConnectionError(
                "egress proxy unavailable: " + ",".join(entries)[:200]
            )

    # Direct fallback stays last so an unhealthy proxy never causes an
    # accidental egress-IP leak during the racing phase.
    reader, writer = await asyncio.wait_for(
        asyncio.open_connection(address, port),
        timeout=RELAY_DIRECT_CONNECT_TIMEOUT,
    )
    _tune_relay_socket(writer)
    return reader, writer


def _order_for(proto: str, protocol_explicit: bool = False):
    proto = str(proto or "http").lower()
    if protocol_explicit:
        return [proto]
    if proto == "http":
        return ["http", "https", "socks5", "socks4"]
    return [proto, "http", "https", "socks5", "socks4"]


def _proxy_entry_string(proxy: dict) -> str:
    """One-line protocol-specific proxy entry consumed by the relay."""
    if not proxy:
        return ""
    host = str(proxy.get("host") or proxy.get("hostname") or "").strip()
    port = str(proxy.get("port") or "").strip()
    if not host or not port:
        return ""
    if ":" in host and not (host.startswith("[") and host.endswith("]")):
        host = f"[{host}]"
    cred = ""
    user = str(proxy.get("username") or "").strip()
    pw = str(proxy.get("password") or "")
    if user:
        cred = f"{quote(user, safe='')}:{quote(pw, safe='')}@" if pw else f"{quote(user, safe='')}@"
    protocol = str(proxy.get("protocol") or "http").lower()
    if protocol not in ("socks4", "socks5", "http", "https"):
        protocol = "http"
    return f"{protocol}://{cred}{host}:{port}"


async def _try_proxy_order(proxy, address, port):
    for protocol in _order_for(
        proxy.get("protocol", "http"), bool(proxy.get("protocol_explicit"))
    ):
        try:
            if protocol == "socks4":
                reader, writer = await _socks4_connect(proxy, address, port)
            elif protocol == "socks5":
                reader, writer = await _socks5_connect(proxy, address, port)
            elif protocol in ("http", "https"):
                reader, writer = await _http_connect(
                    proxy, address, port, tls=(protocol == "https")
                )
            else:
                continue
            _tune_relay_socket(writer)
            return reader, writer
        except Exception:
            continue
    return None


async def _link_max_ip(uuid: str) -> int:
    """Per-user concurrent_connections, falling back to global max_ip_per_user."""
    user_id = await _resolve_user_id_for_link(uuid)
    if user_id:
        async with USERS_LOCK:
            u = USERS.get(user_id)
        if u:
            _cc = u.get("concurrent_connections")
            return int(_cc) if _cc is not None else 0
    # No registered user → use global setting (covers raw links / group links)
    async with SETTINGS_LOCK:
        _mip = SETTINGS.get("max_ip_per_user")
        return int(_mip) if _mip is not None else 3

async def enforce_ip_limit_for_link(uuid: str, ip: str) -> bool:
    """Real per-user concurrent-IP limit enforcement.

    Called from the WS/XHTTP entrypoints with the actual client IP. Tracks the
    IP in USER_IP_MAP (the same store the dashboard's ip-check endpoint reads),
    so the panel shows real connected IPs instead of fake/manual assignments.
    Rejects the connection (returns False) when the user's IP count already
    reached the configured concurrent_connections / max_ip_per_user limit.

    NOTE: the relay modules import main lazily (avoiding circular imports), so
    they can call this function at connection time.
    """
    if not ip or ip in ("نامشخص", "unknown", "127.0.0.1"):
        return True

    max_ip = await _link_max_ip(uuid)
    if max_ip < 1:
        return True

    user_id = await _resolve_user_id_for_link(uuid)
    if not user_id:
        # No registered user → fall back to per-uuid tracking so the limit
        # still applies to raw links (default link, sub-group links, etc.)
        user_id = f"link:{uuid}"

    async with USER_IP_MAP_LOCK:
        ips = USER_IP_MAP[user_id]
        live = IP_LIVE[user_id]
        if ip in live:
            # Same IP on a second live connection: it already occupies exactly
            # one slot, so just bump the refcount.
            live[ip] += 1
            return True
        if max_ip >= 1 and len(ips) >= max_ip:
            return False
        ips.add(ip)
        live[ip] = 1
    asyncio.create_task(save_state())
    return True

async def release_ip_for_link(uuid: str, ip: str) -> None:
    """Drop one live connection's hold on an IP for a user/link.

    The IP only leaves USER_IP_MAP once its last live connection is gone, so a
    busy user can't free limit budget just by closing one of two sessions from
    the same address. Manually assigned IPs are never removed here.
    """
    if not ip or ip in ("نامشخص", "unknown", "127.0.0.1"):
        return
    user_id = await _resolve_user_id_for_link(uuid)
    if not user_id:
        user_id = f"link:{uuid}"
    async with USER_IP_MAP_LOCK:
        live = IP_LIVE.get(user_id)
        remaining = int(live.get(ip, 0)) - 1 if live else 0
        if remaining > 0:
            live[ip] = remaining
            return
        if live:
            live.pop(ip, None)
        s = USER_IP_MAP.get(user_id)
        if s and ip not in IP_MANUAL.get(user_id, set()):
            s.discard(ip)
    asyncio.create_task(save_state())


# ══════════════════════════════════════════════════════════════════════════════
# ADMIN TOOLS
# ══════════════════════════════════════════════════════════════════════════════


@app.post("/api/tools/bulk-create")
async def bulk_create_users(request: Request, _=Depends(require_auth)):
    """Create multiple users at once based on a template."""
    body = await request.json()
    count = int(body.get("count", 1))
    if count < 1:
        raise HTTPException(status_code=400, detail="count must be at least 1")
    if count > 100:
        raise HTTPException(status_code=400, detail="count cannot exceed 100")

    template = body.get("template", {})
    base_username = str(template.get("username_prefix", "bulk")).strip()[:20]
    protocol = str(template.get("protocol", "vless")).lower()
    traffic_limit_gb = float(template.get("traffic_limit_gb") or 0)
    expire_days = int(template.get("expire_days") or 0)
    concurrent = int(template.get("concurrent_connections") or 0)
    server = str(template.get("server", "IR-Tehran-01")).strip()[:40]

    if protocol not in USER_PROTOCOLS:
        raise HTTPException(status_code=400, detail=f"Invalid protocol: {protocol}")

    created = []
    async with USERS_LOCK:
        for i in range(count):
            user_id = generate_short_id()
            username = f"{base_username}{i + 1}"
            # Avoid duplicates: append random suffix if needed
            if any(u.get("username") == username for u in USERS.values()):
                username = f"{base_username}{i + 1}_{secrets.token_hex(3)}"
            config_uuid = generate_uuid()
            traffic_limit_bytes = int(traffic_limit_gb * 1024 ** 3) if traffic_limit_gb > 0 else 0
            expire_at = (datetime.now() + timedelta(days=expire_days)).isoformat() if expire_days > 0 else None
            USERS[user_id] = {
                "username": username,
                "password_hash": hash_password(secrets.token_urlsafe(8)),
                "protocol": protocol,
                "traffic_limit_bytes": traffic_limit_bytes,
                "traffic_used_bytes": 0,
                "expire_at": expire_at,
                "concurrent_connections": concurrent,
                "created_at": datetime.now().isoformat(),
                "status": "active",
                "server": server,
                "config_uuid": config_uuid,
                "subscription_uuid": secrets.token_urlsafe(16),
            }
            if protocol == "telegram":
                USERS[user_id]["telegram_secret"] = derive_secret_from_uuid(config_uuid)
            created.append({"user_id": user_id, "username": username})

    asyncio.create_task(save_state())
    log_activity("user", f"{count} کاربر به‌صورت انبوه ساخته شد", "ok")
    return {"ok": True, "created_count": len(created), "users": created}


# ══════════════════════════════════════════════════════════════════════════════
# SERVER RESOURCES (neon bars)
# ══════════════════════════════════════════════════════════════════════════════

@app.get("/api/server/resources")
async def server_resources(_=Depends(require_auth)):
    """Return live CPU, RAM, Disk, uptime for neon status bars."""
    try:
        import psutil
        return {
            "cpu_percent": psutil.cpu_percent(interval=0.3),
            "cpu_count": psutil.cpu_count(),
            "ram_percent": psutil.virtual_memory().percent,
            "ram_total_gb": round(psutil.virtual_memory().total / 1024**3, 1),
            "ram_used_gb": round(psutil.virtual_memory().used / 1024**3, 1),
            "disk_percent": psutil.disk_usage("/").percent,
            "disk_total_gb": round(psutil.disk_usage("/").total / 1024**3, 1),
            "net_sent_mb": round(psutil.net_io_counters().bytes_sent / 1024**2, 1),
            "net_recv_mb": round(psutil.net_io_counters().bytes_recv / 1024**2, 1),
            "uptime_seconds": int(time.time() - stats.get("start_time", time.time())),
        }
    except ImportError:
        return {"error": "psutil not installed", "cpu_percent": 0, "ram_percent": 0, "disk_percent": 0}


# ══════════════════════════════════════════════════════════════════════════════
# XRAY CORE CONFIG GENERATOR
# ══════════════════════════════════════════════════════════════════════════════

def generate_xray_server_config(inbound_id: str = None) -> dict:
    """
    Generate a complete Xray-core server config.json based on inbound settings.
    Returns a dict that can be saved as config.json for Xray core.
    """
    inbound = None
    if inbound_id:
        inbound = INBOUNDS.get(inbound_id)
    
    host = SETTINGS.get("domain") or get_host()
    xray_config = {
        "log": {"loglevel": "warning"},
        "inbounds": [],
        "outbounds": [{"protocol": "freedom", "tag": "direct"}],
        "routing": {
            "domainStrategy": "IPIfNonMatch",
            "rules": []
        }
    }
    
    if not inbound:
        # Generate for all inbounds
        for iid, ib in INBOUNDS.items():
            _add_inbound_to_xray(xray_config, ib, iid, host)
    else:
        _add_inbound_to_xray(xray_config, inbound, inbound_id, host)
    
    return xray_config


def _add_inbound_to_xray(cfg: dict, ib: dict, iid: str, host: str):
    """Add a single inbound to an Xray config dict.

    Only REALITY inbounds are served by Xray: WS/XHTTP TLS inbounds are handled
    by the FastAPI relay (Railway terminates TLS on the public port), and the
    Worker inbound is handled by the Cloudflare Worker. Adding TLS inbounds with
    a fake /etc/xray/cert.pem made Xray fail on Railway (no cert file), which
    took down Reality too.
    """
    protocol = ib.get("protocol", "vless")
    security = ib.get("security", "tls")
    is_reality = protocol == "reality" or security == "reality"
    if not is_reality:
        return  # WS/XHTTP-TLS + worker inbounds are NOT Xray's job
    # A reality inbound without a configured port is not ready yet — skip it
    # so Xray doesn't start on a wrong/default port.
    _raw_port = str(ib.get("port") or "").strip()
    if not _raw_port:
        return
    # Xray listens on the INTERNAL port; the external port is the Railway TCP
    # proxy port that forwards to it (client config uses external_port).
    port = int(_raw_port)
    network = ib.get("network", "ws")
    domain = ib.get("domain", host)
    sni_val = ib.get("sni", domain)
    fingerprint = ib.get("fingerprint", "chrome")
    rs = ib.get("reality_settings", {}) if (protocol == "reality" or security == "reality") else {}
    ws_settings = ib.get("ws_settings", {})
    xh_settings = ib.get("xhttp_settings", {})
    grpc_settings = ib.get("grpc_settings", {})
    
    inbound_obj = {
        "tag": f"inbound-{iid}",
        "listen": "0.0.0.0",
        "port": port,
        # Xray has no "reality" protocol id — Reality is a security layer on top
        # of VLESS, so reality inbounds must declare protocol "vless".
        "protocol": "vless" if protocol == "reality" else protocol,
        "settings": {"clients": [], "decryption": "none"},
        "streamSettings": {}
    }

    # Protocol-specific client settings — use REAL user UUIDs that picked this
    # inbound so they can actually connect through Xray. (Reality is a VLESS
    # client too, so it also carries uuid clients.)
    # Only users that are currently allowed (active + not expired + quota left)
    # are served — expired/disabled/quota-exceeded users are dropped so Xray
    # rejects their connections (real expiry/volume enforcement for Reality).
    if protocol in ("vless", "reality", "vmess", "trojan"):
        client_ids = set()
        for u in USERS.values():
            uids = u.get("inbound_ids") or ([u.get("inbound_id")] if u.get("inbound_id") else [])
            if iid in uids and u.get("config_uuid") and is_user_allowed(u):
                client_ids.add(u["config_uuid"])
        if not client_ids:
            # Keep a valid placeholder only when the inbound currently has no
            # active users. Never add a malformed/legacy user UUID.
            client_ids.add(str(uuid.uuid4()))
        clients = []
        for uid in client_ids:
            client = {"id": uid}
            if protocol in ("vless", "reality"):
                client["flow"] = ""
            elif protocol == "vmess":
                client["alterId"] = 0
            elif protocol == "trojan":
                client["password"] = secrets.token_urlsafe(16)
            clients.append(client)
        inbound_obj["settings"]["clients"] = clients

    # Transport / Stream settings
    if protocol == "reality" or security == "reality":
        # The Reality target is authoritative from this inbound's own
        # SNI/Destination/Server Names. Do not silently replace it with a
        # hard-coded target, otherwise the client SNI and Xray destination can
        # describe different TLS targets.
        rs_sni = str(rs.get("sni") or ib.get("sni") or "is1-ssl.mzstatic.com").strip()
        rs_dest = str(rs.get("dest") or (rs_sni + ":443")).strip()
        if "://" in rs_dest:
            rs_dest = rs_dest.split("://", 1)[1]
        rs_server_names = rs.get("server_names") or rs.get("serverNames") or [rs_sni]
        if isinstance(rs_server_names, str):
            rs_server_names = [x.strip() for x in rs_server_names.split(",") if x.strip()]
        if not rs_server_names:
            rs_server_names = [rs_sni]
        private_key = _xray_x25519_privkey_norm(str(rs.get("private_key") or ""))
        if not private_key:
            private_key = str(rs.get("private_key") or "").strip()
        short_id = str(rs.get("short_id") or rs.get("short_ids") or "").strip().lower()
        if not re.fullmatch(r"[0-9a-f]{1,16}", short_id or "") or len(short_id) % 2:
            short_id = secrets.token_hex(5)
        reality_settings = {
            "show": False,
            "target": rs_dest,
            "xver": 0,
            "serverNames": rs_server_names,
            "privateKey": private_key,
            "shortIds": [short_id],
        }
        # ML-DSA-65 is optional. Emit the fields only when a real seed was
        # generated by Xray and passed validation; never send stale placeholders.
        if _valid_mldsa65_seed(str(rs.get("mldsa65_seed") or "")):
            reality_settings["mldsa65Seed"] = rs["mldsa65_seed"]
        inbound_obj["streamSettings"] = {
            "network": network if network in ("tcp", "xhttp", "grpc") else "tcp",
            "security": "reality",
            "realitySettings": reality_settings,
        }
        if network == "xhttp":
            _xhttp_path = str(xh_settings.get("path") or "/").strip()
            if not _xhttp_path.startswith("/") or "#" in _xhttp_path or "?" in _xhttp_path:
                _xhttp_path = "/"
            _xhttp_mode = str(xh_settings.get("mode") or "stream-up").strip().lower()
            if _xhttp_mode == "auto" or _xhttp_mode not in ("packet-up", "stream-up", "stream-one"):
                _xhttp_mode = "stream-up"
            inbound_obj["streamSettings"]["xhttpSettings"] = {
                "path": _xhttp_path,
                "host": str(xh_settings.get("host") or "").strip(),
                "mode": _xhttp_mode,
                "xPaddingBytes": xh_settings.get("xPaddingBytes", "100-1000"),
                "scMaxEachPostBytes": xh_settings.get("scMaxEachPostBytes", "1000000"),
                "scMaxBufferedPosts": xh_settings.get("scMaxBufferedPosts", 30),
                "scStreamUpServerSecs": xh_settings.get("scStreamUpServerSecs", "20-80"),
            }
    elif security == "tls":
        inbound_obj["streamSettings"] = {
            "network": network,
            "security": "tls",
            "tlsSettings": {
                "certificates": [{
                    "certificateFile": "/etc/xray/cert.pem",
                    "keyFile": "/etc/xray/key.pem"
                }]
            }
        }
        if network == "ws":
            inbound_obj["streamSettings"]["wsSettings"] = {
                "path": ws_settings.get("path", "/"),
                "headers": {"Host": ws_settings.get("host", domain)}
            }
        elif network == "grpc":
            inbound_obj["streamSettings"]["grpcSettings"] = {
                "serviceName": grpc_settings.get("serviceName", "")
            }
        elif network == "xhttp":
            inbound_obj["streamSettings"]["xhttpSettings"] = {
                "path": xh_settings.get("path", "/"),
                "host": xh_settings.get("host", domain),
                "mode": xh_settings.get("mode", "auto"),
                "xPaddingBytes": xh_settings.get("xPaddingBytes", "100-1000"),
                "scMaxEachPostBytes": xh_settings.get("scMaxEachPostBytes", "1000000"),
            }
    else:
        # No TLS (raw)
        inbound_obj["streamSettings"] = {"network": network}
        if network == "ws":
            inbound_obj["streamSettings"]["wsSettings"] = {"path": ws_settings.get("path", "/")}
    
    # Add sniffing
    inbound_obj["sniffing"] = {
        "enabled": True,
        "destOverride": ["http", "tls", "quic"]
    }
    
    cfg["inbounds"].append(inbound_obj)


def _validate_xray_server_config(config: dict) -> list[str]:
    """Fail closed on malformed Xray Reality/XHTTP configs before spawning Xray."""
    errors = []
    seen = set()
    for ib in config.get("inbounds") or []:
        try:
            port = int(ib.get("port"))
        except Exception:
            port = 0
        if not 1 <= port <= 65535:
            errors.append(f"{ib.get('tag')}: invalid port {ib.get('port')!r}")
        listen = str(ib.get("listen") or "")
        key = (listen, port)
        if key in seen:
            errors.append(f"{ib.get('tag')}: duplicate listener {listen}:{port}")
        seen.add(key)
        if ib.get("protocol") != "vless":
            errors.append(f"{ib.get('tag')}: Reality inbound must use VLESS protocol")
            continue
        clients = ((ib.get("settings") or {}).get("clients") or [])
        for client in clients:
            uid = str(client.get("id") or "")
            try:
                uuid.UUID(uid)
            except Exception:
                errors.append(f"{ib.get('tag')}: invalid VLESS client UUID {uid!r}")
        ss = ib.get("streamSettings") or {}
        if ss.get("security") != "reality":
            errors.append(f"{ib.get('tag')}: security must be reality")
        rs = ss.get("realitySettings") or {}
        private = str(rs.get("privateKey") or "")
        if not _xray_x25519_privkey_norm(private):
            errors.append(f"{ib.get('tag')}: invalid Reality privateKey")
        sids = rs.get("shortIds") or []
        if not sids or any(not re.fullmatch(r"[0-9a-fA-F]{2,16}", str(x)) or len(str(x)) % 2 for x in sids):
            errors.append(f"{ib.get('tag')}: invalid Reality shortIds")
        names = rs.get("serverNames") or []
        if not isinstance(names, list) or not names or any(not str(x).strip() for x in names):
            errors.append(f"{ib.get('tag')}: serverNames is empty")
        elif any("*" in str(x) for x in names):
            errors.append(f"{ib.get('tag')}: Reality serverNames must not contain wildcard '*' entries")
        if ss.get("network") == "xhttp":
            xh = ss.get("xhttpSettings") or {}
            path = str(xh.get("path") or "")
            if not path.startswith("/") or "#" in path or "?" in path:
                errors.append(f"{ib.get('tag')}: invalid XHTTP path")
            if xh.get("mode") not in ("packet-up", "stream-up", "stream-one"):
                errors.append(f"{ib.get('tag')}: invalid XHTTP mode {xh.get('mode')!r}")
    return errors

# ── Xray process manager ───────────────────────────────────────────────────────
_xray_proc: asyncio.subprocess.Process | None = None
_xray_restart_lock = asyncio.Lock()
# Set of user config_uuids the last _xray_apply() served on reality inbounds.
# The audit loop re-applies Xray when this set changes (user expires / disabled /
# quota exhausted over time), so Reality connections are actually cut.
_xray_last_served: set = set()


def _expected_xray_client_uuids() -> set:
    """Real users Xray should currently serve on reality inbounds."""
    out = set()
    for iid, ib in INBOUNDS.items():
        is_reality = ((ib.get("protocol") or "").lower() == "reality"
                      or (ib.get("security") or "").lower() == "reality")
        if not is_reality:
            continue
        for u in USERS.values():
            uids = u.get("inbound_ids") or ([u.get("inbound_id")] if u.get("inbound_id") else [])
            if iid in uids and u.get("config_uuid") and is_user_allowed(u):
                out.add(u["config_uuid"])
    return out


def _xray_bin_path() -> Path:
    return Path(os.path.dirname(os.path.abspath(__file__))) / "xray" / "xray"


async def _xray_start(config: dict) -> bool:
    """Write config.json and start the Xray subprocess (or restart if running)."""
    global _xray_proc
    bin_path = _xray_bin_path()
    if not bin_path.exists():
        logger.warning("xray binary missing; skipping xray start")
        return False
    # No reality inbounds configured yet → don't run Xray with an empty config
    # (it would fail to bind any listener). Stop any running instance.
    if not (config.get("inbounds") or []):
        if _xray_proc and _xray_proc.returncode is None:
            try:
                _xray_proc.terminate()
            except Exception:
                pass
        return False
    validation_errors = _validate_xray_server_config(config)
    if validation_errors:
        logger.error("Xray config validation failed: %s", " | ".join(validation_errors))
        return False
    async with _xray_restart_lock:
        # Stop existing
        if _xray_proc and _xray_proc.returncode is None:
            try:
                _xray_proc.terminate()
                await asyncio.wait_for(_xray_proc.wait(), timeout=3)
            except Exception:
                try:
                    _xray_proc.kill()
                except Exception:
                    pass
        cfg_path = bin_path.parent / "config.json"
        try:
            cfg_path.write_text(json.dumps(config, indent=2, ensure_ascii=False))
        except Exception as e:
            logger.warning(f"xray config write failed: {e}")
            return False
        try:
            log_path = bin_path.parent / "xray-runtime.log"
            log_fp = open(log_path, "ab", buffering=0)
            _xray_proc = await asyncio.create_subprocess_exec(
                str(bin_path), "-c", str(cfg_path),
                stdout=log_fp,
                stderr=asyncio.subprocess.STDOUT,
            )
            await asyncio.sleep(0.8)
            if _xray_proc.returncode is not None:
                try:
                    tail = log_path.read_text(errors="ignore")[-5000:]
                except Exception:
                    tail = ""
                logger.error(f"Xray exited immediately (code={_xray_proc.returncode}). {tail}")
                return False
            logger.info(f"Xray started (pid={_xray_proc.pid}) on configured Reality ports")
            return True
        except Exception as e:
            logger.warning(f"xray start failed: {e}")
            return False


async def _xray_apply():
    """Regenerate config for all inbounds and (re)start Xray with it."""
    global _xray_last_served
    config = generate_xray_server_config()
    await _xray_start(config)
    _xray_last_served = _expected_xray_client_uuids()


# ══════════════════════════════════════════════════════════════════════════════
# SERVER STATS (HTTP polling)
# ══════════════════════════════════════════════════════════════════════════════

@app.get("/api/server/stats")
async def server_stats_http(_=Depends(require_auth)):
    """One-shot HTTP response with live server stats (for polling clients)."""
    return get_live_stats()


# ── Static files mount (MUST be after all routes) ──
# ── Static files mount (MUST be after all routes) ──


# ══════════════════════════════════════════════════════════════════════════════
# FILE UPLOADS - Backgrounds, Audio, Custom Assets
# ══════════════════════════════════════════════════════════════════════════════

UPLOAD_DIR = _os.path.join(_STATIC_DIR, "uploads")
_os.makedirs(UPLOAD_DIR, exist_ok=True)

ALLOWED_IMAGE_TYPES = {"image/jpeg", "image/png", "image/jpg", "image/webp", "image/gif"}
ALLOWED_AUDIO_TYPES = {"audio/mpeg", "audio/mp3", "audio/wav", "audio/ogg", "audio/webm"}


@app.post("/api/upload/background")
async def upload_background(request: Request, _=Depends(require_auth)):
    """Upload a custom background image for login, dashboard, or sub page."""
    form = await request.form()
    file = form.get("file")
    bg_type = str(form.get("type") or "login").lower()  # login, dashboard, sub
    
    if not file:
        raise HTTPException(status_code=400, detail="No file uploaded")
    
    content_type = file.content_type or ""
    if content_type not in ALLOWED_IMAGE_TYPES:
        raise HTTPException(status_code=400, detail=f"Invalid file type: {content_type}. Allowed: jpg, png, webp, gif")
    
    # Save file
    ext = file.filename.split(".")[-1] if "." in (file.filename or "") else "jpg"
    safe_name = f"bg_{bg_type}.{ext}"
    file_path = _os.path.join(UPLOAD_DIR, safe_name)
    
    content = await file.read()
    if len(content) > 10 * 1024 * 1024:  # 10MB max
        raise HTTPException(status_code=400, detail="File too large (max 10MB)")
    
    _os.makedirs(_os.path.dirname(file_path), exist_ok=True)
    with open(file_path, "wb") as f:
        f.write(content)
    
    # Update settings
    bg_key = f"bg_{bg_type}"
    async with SETTINGS_LOCK:
        SETTINGS[bg_key] = f"/static/uploads/{safe_name}?t={int(time.time())}"
    
    await save_state()
    log_activity("settings", f"Background {bg_type} uploaded", "ok")
    return {"ok": True, "url": SETTINGS[bg_key], "type": bg_type}


@app.post("/api/settings/background/remove")
async def remove_background(request: Request, _=Depends(require_auth)):
    """Remove a custom background."""
    body = await request.json()
    bg_type = str(body.get("type") or "login").lower()
    bg_key = f"bg_{bg_type}"
    async with SETTINGS_LOCK:
        SETTINGS.pop(bg_key, None)
    await save_state()
    return {"ok": True, "removed": bg_type}


# ══════════════════════════════════════════════════════════════════════════════
# IP SCANNER - Railway IPs, Ping Tests, Current IP
# ══════════════════════════════════════════════════════════════════════════════

RAILWAY_REGIONS = [
    {"name": "us-west1 (Oregon)", "host": "us-west1.railway.app"},
    {"name": "us-east4 (Virginia)", "host": "us-east4.railway.app"},
    {"name": "us-central1 (Iowa)", "host": "us-central1.railway.app"},
    {"name": "europe-west4 (Netherlands)", "host": "europe-west4.railway.app"},
    {"name": "europe-west1 (Belgium)", "host": "europe-west1.railway.app"},
    {"name": "asia-southeast1 (Singapore)", "host": "asia-southeast1.railway.app"},
    {"name": "asia-east1 (Taiwan)", "host": "asia-east1.railway.app"},
    {"name": "asia-northeast1 (Tokyo)", "host": "asia-northeast1.railway.app"},
    {"name": "australia-southeast1 (Sydney)", "host": "australia-southeast1.railway.app"},
    {"name": "southamerica-east1 (Sao Paulo)", "host": "southamerica-east1.railway.app"},
]

FAMOUS_SITES = [
    {"name": "Google", "host": "google.com"},
    {"name": "Cloudflare", "host": "cloudflare.com"},
    {"name": "GitHub", "host": "github.com"},
    {"name": "YouTube", "host": "youtube.com"},
    {"name": "Amazon", "host": "amazon.com"},
    {"name": "Wikipedia", "host": "wikipedia.org"},
    {"name": "Microsoft", "host": "microsoft.com"},
    {"name": "Twitter/X", "host": "twitter.com"},
    {"name": "Instagram", "host": "instagram.com"},
    {"name": "Telegram", "host": "telegram.org"},
]


import subprocess
import platform


@app.get("/api/tools/my-ip")
async def get_my_ip(_=Depends(require_auth)):
    """Get the server's current public IP."""
    ips = {}
    # Try multiple services
    for service, url in [
        ("ipify", "https://api.ipify.org?format=json"),
        ("icanhazip", "https://icanhazip.com"),
        ("ipinfo", "https://ipinfo.io/json"),
    ]:
        try:
            async with http_client as client:
                resp = await client.get(url, timeout=5)
                if resp.status_code == 200:
                    body = resp.text.strip()
                    ips[service] = body
        except Exception:
            ips[service] = None
    
    # Try Railway metadata
    railway_ip = None
    try:
        if os.environ.get("RAILWAY_STATIC_URL"):
            railway_ip = os.environ.get("RAILWAY_STATIC_URL")
    except Exception:
        pass
    
    return {
        "ips": ips,
        "railway_url": railway_ip,
        "local_hostname": platform.node(),
    }


# ══════════════════════════════════════════════════════════════════════════════
# CLOUDFLARE PAGES WORKER MANAGER — multi-location proxy via Cloudflare Pages Advanced Mode
# Traffic: Client → Worker Domain → Cloudflare Worker → Selected Proxy IP → Internet
# Railway only hosts the panel/API; it is NOT in the VPN data path.
# ══════════════════════════════════════════════════════════════════════════════

CF_API = "https://api.cloudflare.com/client/v4"
CF_TOKEN_LINK = "https://dash.cloudflare.com/profile/api-tokens?permissionGroupKeys=%5B%7B%22key%22%3A%22workers_scripts%22%2C%22type%22%3A%22edit%22%7D%2C%7B%22key%22%3A%22workers_kv_storage%22%2C%22type%22%3A%22edit%22%7D%2C%7B%22key%22%3A%22workers_routes%22%2C%22type%22%3A%22edit%22%7D%2C%7B%22key%22%3A%22account_settings%22%2C%22type%22%3A%22read%22%7D%2C%7B%22key%22%3A%22zone%22%2C%22type%22%3A%22read%22%7D%2C%7B%22key%22%3A%22dns%22%2C%22type%22%3A%22edit%22%7D%5D&accountId=*&zoneId=all&name=spider-Token"

# Worker script deployed to the user's Cloudflare account lives in the project
# at worker/worker.js (source of truth; deployment uploads it as _worker.js).
# The proxy map is stored in the worker KV control plane; adding/removing a country
# updates the KV config and may trigger a managed worker redeploy (see /api/worker/sync).
CF_WORKER_DIR = Path(os.path.dirname(os.path.abspath(__file__))) / "worker"
CF_WORKER_TEMPLATE = CF_WORKER_DIR / "worker.js"


def _worker_script() -> str:
    """Return the worker template source, or raise if the file is missing."""
    if not CF_WORKER_TEMPLATE.is_file():
        raise FileNotFoundError(
            f"worker template not found: {CF_WORKER_TEMPLATE} "
            "(create worker/worker.js in the project repo)"
        )
    return CF_WORKER_TEMPLATE.read_text(encoding="utf-8")


def _is_cf_gak(token: str) -> bool:
    """True if token is a Cloudflare Global API Key (panel cfk_/cf_ prefix).

    The full prefixed token is sent as-is to Cloudflare's X-Auth-Key header;
    the cfk_ prefix is part of the accepted key format.
    """
    t = str(token or "").strip()
    return t.startswith("cfk_") or t.startswith("cf_") or bool(re.fullmatch(r"[a-f0-9]{37}", t, re.IGNORECASE))


async def _cf_api(method: str, path: str, token: str, payload: dict = None, email: str = ""):
    """Call the Cloudflare API v4. Returns (status_code, json).

    token is either a Bearer token (modern) or a Global API Key (cfk_...). When
    the token looks like a Global API Key, we authenticate with X-Auth-Email +
    X-Auth-Key instead of Authorization: Bearer.
    """
    token = str(token or "").strip()
    email = str(email or "").strip()
    headers = {"Content-Type": "application/json", "User-Agent": "Spider-Panel"}
    # Cloudflare Global API Key (cfk_/cf_ prefix or 37-char hex) → Global Key
    # auth (X-Auth-Email + X-Auth-Key). Modern Bearer tokens → Authorization.
    # Only a real GAK is sent via X-Auth-Key; a Bearer token always uses Bearer
    # auth even if an email happens to be on file (filling email must not turn a
    # valid API token into a rejected X-Auth-Key).
    _is_gak = _is_cf_gak(token)
    if _is_gak:
        headers["X-Auth-Key"] = token
        headers["X-Auth-Email"] = email or os.environ.get("CF_EMAIL", "")
    else:
        headers["Authorization"] = f"Bearer {token}"
    async with httpx.AsyncClient(timeout=40) as client:
        try:
            r = await client.request(method, f"{CF_API}{path}", headers=headers, json=payload)
            try:
                return r.status_code, r.json()
            except Exception:
                return r.status_code, {}
        except Exception as e:
            return 0, {"errors": [{"message": str(e)}]}


def _worker_safe_domain(raw: str) -> str:
    raw = str(raw or "").strip().lower()
    raw = re.sub(r"^https?://", "", raw).rstrip("/")
    if not raw or raw in ("localhost", "0.0.0.0", "127.0.0.1"):
        return ""
    return raw


async def _ensure_worker_kv() -> str | None:
    """Find or create the dedicated KV namespace for THIS worker ({worker}-db).

    Every deployed worker gets its own private KV namespace so multiple
    workers never share user/proxy state. The id is persisted in WORKER state;
    on reconnect the namespace is looked up by title and reused.
    """
    acct = str(WORKER.get("account_id") or "")
    cf_token = str(WORKER.get("token") or "")
    if not acct or not cf_token:
        return None
    existing = str(WORKER.get("kv_namespace_id") or "")
    if existing:
        return existing
    wname = str(WORKER.get("worker_name") or "").strip()
    kv_title = f"{wname}-db" if wname else "spider-worker-kv"
    # List existing namespaces, reuse ours if a previous deploy created it.
    code, data = await _cf_api("GET", f"/accounts/{acct}/storage/kv/namespaces", cf_token, email="")
    if code == 200:
        for ns in (data.get("result") or []):
            if ns.get("title") == kv_title:
                async with WORKER_LOCK:
                    WORKER["kv_namespace_id"] = ns.get("id")
                    WORKER["kv_namespace_title"] = kv_title
                asyncio.create_task(save_state())
                return ns.get("id")
    # Create a fresh dedicated namespace for this worker.
    code, data = await _cf_api(
        "POST", f"/accounts/{acct}/storage/kv/namespaces",
        cf_token, {"title": kv_title}, email="",
    )
    if code == 200 and data.get("result"):
        nid = data["result"].get("id")
        async with WORKER_LOCK:
            WORKER["kv_namespace_id"] = nid
            WORKER["kv_namespace_title"] = kv_title
        asyncio.create_task(save_state())
        return nid
    return None


async def _ensure_tunnel_kv() -> str | None:
    """Find or create the TUNNEL's own KV namespace ({worker}-tunnel-db).

    The tunnel keeps its state separate from the main worker KV. The name is
    derived from the worker's KV title so the pairing is always obvious.
    """
    acct = str(WORKER.get("account_id") or "")
    cf_token = str(WORKER.get("token") or "")
    if not acct or not cf_token:
        return None
    existing = str(WORKER.get("tunnel_kv_namespace_id") or "")
    if existing:
        return existing
    wname = str(WORKER.get("worker_name") or "").strip()
    base = f"{wname}-db" if wname else "spider-worker-kv"
    kv_title = f"{base}-tunnel"  # e.g. spider-a1b2c3-db-tunnel
    code, data = await _cf_api("GET", f"/accounts/{acct}/storage/kv/namespaces", cf_token, email="")
    if code == 200:
        for ns in (data.get("result") or []):
            if ns.get("title") == kv_title:
                async with WORKER_LOCK:
                    WORKER["tunnel_kv_namespace_id"] = ns.get("id")
                    WORKER["tunnel_kv_namespace_title"] = kv_title
                asyncio.create_task(save_state())
                return ns.get("id")
    code, data = await _cf_api(
        "POST", f"/accounts/{acct}/storage/kv/namespaces",
        cf_token, {"title": kv_title}, email="",
    )
    if code == 200 and data.get("result"):
        nid = data["result"].get("id")
        async with WORKER_LOCK:
            WORKER["tunnel_kv_namespace_id"] = nid
            WORKER["tunnel_kv_namespace_title"] = kv_title
        asyncio.create_task(save_state())
        return nid
    return None


async def _ensure_reverse_kv() -> str | None:
    """Find or create the REVERSE's own KV namespace ({worker}-db-reverse).

    Reverse mode: user → Worker → Railway → site. Its state (users, usage)
    lives in a third dedicated namespace so tunnel/reverse/worker never share
    keys and can never interfere with each other.
    """
    acct = str(WORKER.get("account_id") or "")
    cf_token = str(WORKER.get("token") or "")
    if not acct or not cf_token:
        return None
    existing = str(WORKER.get("reverse_kv_namespace_id") or "")
    if existing:
        return existing
    wname = str(WORKER.get("worker_name") or "").strip()
    base = f"{wname}-db" if wname else "spider-worker-kv"
    kv_title = f"{base}-reverse"  # e.g. spider-a1b2c3-db-reverse
    code, data = await _cf_api("GET", f"/accounts/{acct}/storage/kv/namespaces", cf_token, email="")
    if code == 200:
        for ns in (data.get("result") or []):
            if ns.get("title") == kv_title:
                async with WORKER_LOCK:
                    WORKER["reverse_kv_namespace_id"] = ns.get("id")
                    WORKER["reverse_kv_namespace_title"] = kv_title
                asyncio.create_task(save_state())
                return ns.get("id")
    code, data = await _cf_api(
        "POST", f"/accounts/{acct}/storage/kv/namespaces",
        cf_token, {"title": kv_title}, email="",
    )
    if code == 200 and data.get("result"):
        nid = data["result"].get("id")
        async with WORKER_LOCK:
            WORKER["reverse_kv_namespace_id"] = nid
            WORKER["reverse_kv_namespace_title"] = kv_title
        asyncio.create_task(save_state())
        return nid
    return None


async def _ensure_worker_pages_project(kv_id: str | None, tunnel_kv_id: str | None = None, reverse_kv_id: str | None = None) -> dict:
    """Create/refresh a Cloudflare Pages project used for the managed worker.

    The Pages project runs the advanced-mode `_worker.js` file generated from
    the local `worker/worker.js` source and binds the dedicated SPIDER_KV
    namespace (plus optional tunnel/reverse namespaces).
    """
    acct = str(WORKER.get("account_id") or "").strip()
    token = str(WORKER.get("token") or "").strip()
    name = str(WORKER.get("pages_project_name") or WORKER.get("worker_name") or "").strip().lower()
    if not acct or not token or not name:
        return {"ok": False, "detail": "Cloudflare account, token or Pages project name missing"}
    if not re.fullmatch(r"[a-z][a-z0-9-]{0,30}", name):
        name = "spider-" + secrets.token_hex(3)
        async with WORKER_LOCK:
            WORKER["pages_project_name"] = name
            WORKER["worker_name"] = name

    def deployment_config():
        kvs = {}
        if kv_id:
            kvs["SPIDER_KV"] = {"namespace_id": kv_id}
        if tunnel_kv_id:
            kvs["TUNNEL_KV"] = {"namespace_id": tunnel_kv_id}
        if reverse_kv_id:
            kvs["REVERSE_KV"] = {"namespace_id": reverse_kv_id}
        return {
            "compatibility_date": "2026-09-18",
            "kv_namespaces": kvs,
        }

    dep_cfg = {
        "production": deployment_config(),
        "preview": deployment_config(),
    }

    # Reuse project if it already exists.
    code, data = await _cf_api("GET", f"/accounts/{acct}/pages/projects/{name}", token, email="")
    project = data.get("result") if isinstance(data, dict) else None
    if code == 200 and project:
        project_id = project.get("id") or ""
        async with WORKER_LOCK:
            WORKER["pages_project_name"] = name
            WORKER["pages_project_id"] = project_id
            WORKER["worker_name"] = name
            WORKER["pages_url"] = f"https://{name}.pages.dev"
            WORKER["worker_domain"] = f"{name}.pages.dev"
            WORKER["worker_url"] = f"https://{name}.pages.dev"
        # Keep production/preview bindings in sync with our dedicated KV.
        ucode, udata = await _cf_api(
            "PATCH",
            f"/accounts/{acct}/pages/projects/{name}",
            token,
            {"production_branch": "main", "deployment_configs": dep_cfg},
            email="",
        )
        if ucode not in (200, 201):
            return {"ok": False, "detail": f"Pages binding update failed: {udata} "[:500]}
        return {"ok": True, "project": project, "status": ucode}

    # Create a new Direct Upload Pages project.
    payload = {
        "name": name,
        "production_branch": "main",
        "deployment_configs": dep_cfg,
    }
    ccode, cdata = await _cf_api(
        "POST",
        f"/accounts/{acct}/pages/projects",
        token,
        payload,
        email="",
    )
    if ccode not in (200, 201):
        errs = cdata.get("errors") or [] if isinstance(cdata, dict) else []
        msg = "; ".join(str(e.get("message") or e.get("code") or "unknown") for e in errs[:3]) or str(cdata)[:400]
        return {"ok": False, "detail": f"Pages project creation failed: {msg}"}
    project = cdata.get("result") or {}
    project_id = project.get("id") or ""
    async with WORKER_LOCK:
        WORKER["pages_project_name"] = name
        WORKER["pages_project_id"] = project_id
        WORKER["worker_name"] = name
        WORKER["pages_url"] = f"https://{name}.pages.dev"
        WORKER["worker_domain"] = f"{name}.pages.dev"
        WORKER["worker_url"] = f"https://{name}.pages.dev"
    asyncio.create_task(save_state())
    return {"ok": True, "project": project, "status": ccode}


async def _worker_deploy() -> tuple:
    """Deploy the managed VLESS Worker as a Cloudflare Pages Advanced Mode project.

    The panel creates/reuses a Pages project, configures the dedicated KV
    binding, and uploads `worker/worker.js` as `_worker.js` using the Pages
    Direct Upload API.
    """
    try:
        template = _worker_script()
    except Exception as e:
        return 0, {"errors": [{"message": str(e)}]}

    ctrl = str(WORKER.get("control_token") or "")
    if not ctrl:
        ctrl = secrets.token_urlsafe(24)
        async with WORKER_LOCK:
            WORKER["control_token"] = ctrl
        asyncio.create_task(save_state())

    panel_domain = _safe_host(SETTINGS.get("domain"), get_host())
    async with WORKER_LOCK:
        WORKER["panel_domain"] = panel_domain

    worker_domain = _worker_safe_domain(WORKER.get("worker_domain"))
    script = (
        template
        .replace("__PANEL_DOMAIN__", json.dumps(panel_domain))
        .replace("__WORKER_DOMAIN__", json.dumps(worker_domain))
        .replace("__PANEL_TOKEN__", json.dumps(ctrl))
    )

    cf_token = str(WORKER.get("token") or "")
    if not cf_token:
        return 0, {"errors": [{"message": "Cloudflare API token is missing"}]}

    kv_id = await _ensure_worker_kv()
    tunnel_kv_id = await _ensure_tunnel_kv() if WORKER.get("tunnel_enabled") else None
    reverse_kv_id = await _ensure_reverse_kv() if WORKER.get("tunnel_enabled") else None
    pages_res = await _ensure_worker_pages_project(kv_id, tunnel_kv_id, reverse_kv_id)
    if not pages_res.get("ok"):
        return 0, {"errors": [{"message": pages_res.get("detail", "Pages project setup failed")}]}

    # Refresh the resolved Pages domain after project creation/reuse.
    worker_domain = _worker_safe_domain(WORKER.get("worker_domain"))
    worker_bytes = script.encode("utf-8")
    # Pages direct-upload manifest uses content hashes.
    manifest = json.dumps({"_worker.js": hashlib.md5(worker_bytes).hexdigest()})

    _is_gak = _is_cf_gak(cf_token)
    if _is_gak:
        auth_headers = {"X-Auth-Email": "", "X-Auth-Key": cf_token}
    else:
        auth_headers = {"Authorization": f"Bearer {cf_token}"}

    project_name = str(WORKER.get("pages_project_name") or WORKER.get("worker_name") or "").strip()
    if not project_name:
        return 0, {"errors": [{"message": "Pages project name missing"}]}

    boundary = "----SpiderPages" + secrets.token_hex(12)
    def field(name: str, value: str) -> bytes:
        return (
            f"--{boundary}\r\n"
            f'Content-Disposition: form-data; name="{name}"\r\n\r\n'
            f"{value}\r\n"
        ).encode()

    body = bytearray()
    body += field("branch", "main")
    body += field("commit_dirty", "false")
    body += field("commit_message", "SpiderPanel managed worker deploy")
    body += field("manifest", manifest)
    body += (
        f"--{boundary}\r\n"
        'Content-Disposition: form-data; name="_worker.js"; filename="_worker.js"\r\n'
        "Content-Type: application/javascript\r\n\r\n"
    ).encode()
    body += worker_bytes + b"\r\n"
    body += f"--{boundary}--\r\n".encode()

    try:
        async with httpx.AsyncClient(timeout=120, follow_redirects=True) as client:
            r = await client.post(
                f"{CF_API}/accounts/{WORKER.get('account_id','')}/pages/projects/{project_name}/deployments",
                headers={**auth_headers, "Content-Type": f"multipart/form-data; boundary={boundary}"},
                content=bytes(body),
            )
        try:
            deploy_json = r.json()
        except Exception:
            deploy_json = {}

        if r.status_code not in (200, 201):
            return r.status_code, deploy_json or {"errors": [{"message": r.text[:500]}]}

        result = deploy_json.get("result") or {}
        live_url = str(result.get("url") or "").strip()
        aliases = result.get("aliases") or []
        if not live_url and aliases:
            live_url = str(aliases[0] or "").strip()
        if live_url:
            live_domain = _worker_safe_domain(live_url)
            # Only use stable project.pages.dev for the VLESS address.
            stable_domain = f"{project_name}.pages.dev"
            async with WORKER_LOCK:
                WORKER["pages_url"] = f"https://{stable_domain}"
                WORKER["worker_domain"] = stable_domain
                WORKER["worker_url"] = f"https://{stable_domain}"
                WORKER["last_error"] = ""
                WORKER["remote_status"] = "deployed"
            asyncio.create_task(save_state())
        return r.status_code, deploy_json
    except Exception as e:
        return 0, {"errors": [{"message": str(e)}]}


async def _worker_domain_user_payload() -> list[dict]:
    result = []
    async with USERS_LOCK:
        users = list(USERS.items())
    for uid, user in users:
        if not isinstance(user, dict):
            continue
        config_uuid = str(user.get("config_uuid") or uid).strip()
        if not _is_valid_uuid(config_uuid):
            continue
        expires = 0
        if user.get("expire_at"):
            try:
                expires = int(datetime.fromisoformat(str(user["expire_at"])).timestamp())
            except Exception:
                pass
        result.append({
            "uuid": config_uuid,
            "remark": str(user.get("username") or uid),
            "limit_bytes": int(user.get("traffic_limit_bytes") or 0),
            "expire": expires,
            "used_bytes": int(user.get("traffic_used_bytes") or 0),
            "concurrent_connections": int(user.get("concurrent_connections") or 0),
            "proxy_ip": str(user.get("proxy_ip") or ""),
            "proxy_ips": [str(x).strip() for x in (user.get("proxy_ips") or []) if str(x).strip()][:6],
            "disabled": str(user.get("status") or "active").lower() != "active",
        })
    return result


async def _worker_domain_sync_users() -> dict:
    if not WORKER_DOMAIN.get("connected"):
        return {"ok": False, "detail": "Pages Domain is not connected"}
    async with WORKER_DOMAIN_SYNC_LOCK:
        state = dict(WORKER_DOMAIN)
        users = await _worker_domain_user_payload()
        try:
            response = await cf_sync_worker_domain_users(state, users)
            async with WORKER_DOMAIN_LOCK:
                WORKER_DOMAIN["last_error"] = ""
            asyncio.create_task(save_state())
            return {"ok": True, "count": len(users), "worker": response}
        except CloudflareWorkerError as exc:
            async with WORKER_DOMAIN_LOCK:
                WORKER_DOMAIN["last_error"] = str(exc)[:500]
            asyncio.create_task(save_state())
            logger.warning("Worker Domain user sync failed: %s", exc)
            return {"ok": False, "detail": str(exc)}


async def _worker_sync_users() -> dict:
    """Push all panel users (with volume + expiry) to the worker's KV store.

    Each active panel user who picked the worker inbound is written to the
    worker via its admin API (POST /api/users) so the VLESS worker can
    authenticate them and enforce traffic/expiry. Returns {"ok": bool, count": N}.
    """
    if WORKER_DOMAIN.get("connected"):
        asyncio.create_task(_worker_domain_sync_users())
    domain = str(WORKER.get("worker_domain") or "").strip().lower()
    ctrl = str(WORKER.get("control_token") or "")
    if not domain or not ctrl or domain in ("localhost", "0.0.0.0", "127.0.0.1"):
        return {"ok": False, "detail": "worker not connected / no control token"}
    # Only users that reference the worker inbound are synced.
    wid = None
    for iid, ib in INBOUNDS.items():
        if (ib.get("protocol") or "").lower() == "worker":
            wid = iid
            break
    if not wid:
        return {"ok": False, "detail": "no worker inbound"}
    synced = 0
    async with httpx.AsyncClient(timeout=60, follow_redirects=True) as client:
        for uid, u in USERS.items():
            iids = u.get("inbound_ids") or ([u.get("inbound_id")] if u.get("inbound_id") else [])
            if wid not in iids:
                continue
            cuuid = u.get("config_uuid") or uid
            deadline = 0
            if u.get("expire_at"):
                try:
                    deadline = int(datetime.fromisoformat(u["expire_at"]).timestamp())
                except Exception:
                    deadline = 0
            limit = int(u.get("traffic_limit_bytes") or 0)
            disabled = (u.get("status") or "active") != "active"
            try:
                if disabled:
                    # Disabled user → drop from the worker so it stops authenticating.
                    r = await client.delete(
                        f"https://{domain}/api/user/{cuuid}",
                        headers={"Authorization": f"Bearer {ctrl}"},
                    )
                else:
                    r = await client.post(
                        f"https://{domain}/api/users",
                        headers={"Authorization": f"Bearer {ctrl}"},
                        json={
                            "uuid": cuuid,
                            "remark": u.get("username", uid),
                            "limit_bytes": limit,
                            "expire": deadline,
                            "used_bytes": int(u.get("traffic_used_bytes") or 0),
                            "proxy_ip": str(u.get("proxy_ip") or ""),
                            "proxy_ips": [str(x).strip() for x in (u.get("proxy_ips") or []) if str(x).strip()][:6],
                            "concurrent_connections": int(u.get("concurrent_connections") or 0),
                            "countries": [],
                        },
                    )
                if r.status_code in (200, 204):
                    if r.status_code == 200:
                        try:
                            payload = r.json().get("user") or {}
                            if payload.get("configs") is not None:
                                u["worker_configs"] = payload.get("configs") or []
                            if payload.get("used_bytes") is not None:
                                u["traffic_used_bytes"] = int(payload.get("used_bytes") or 0)
                        except Exception:
                            pass
                    synced += 1
            except Exception as e:
                logger.warning(f"worker user sync failed for {uid}: {e}")
    return {"ok": True, "count": synced}


async def _worker_pull_user(uid: str, u: dict) -> dict:
    """Pull usage/expiry/country and worker-generated config metadata back from Worker."""
    domain = str(WORKER.get("worker_domain") or "").strip().lower()
    ctrl = str(WORKER.get("control_token") or "")
    cuuid = u.get("config_uuid") or uid
    if not domain or not ctrl or not cuuid:
        return u
    try:
        async with httpx.AsyncClient(timeout=20, follow_redirects=True) as client:
            r = await client.get(f"https://{domain}/api/user/{cuuid}", headers={"Authorization": f"Bearer {ctrl}"})
        if r.status_code != 200:
            return u
        data = r.json().get("user") or {}
        if "used_bytes" in data:
            u["traffic_used_bytes"] = int(data.get("used_bytes") or 0)
        if data.get("expire"):
            u["worker_expire"] = int(data.get("expire"))
        # countries field removed - no longer used
        if isinstance(data.get("configs"), list):
            u["worker_configs"] = list(data.get("configs"))
        return u
    except Exception as e:
        logger.warning(f"worker pull failed for {uid}: {e}")
        return u


def _user_uses_worker_inbound(u: dict) -> bool:
    """True if the user references the worker inbound (needs quota/expiry sync)."""
    iids = u.get("inbound_ids") or ([u.get("inbound_id")] if u.get("inbound_id") else [])
    return any((INBOUNDS.get(iid) or {}).get("protocol") == "worker" for iid in iids)


async def _ensure_worker_inbound() -> bool:
    """Create or refresh the default Worker inbound to match the connected
    worker domain. Called after a worker connects/deploys so the worker inbound
    always points address/host/sni at the current worker domain."""
    wdom = _worker_safe_domain(WORKER.get("worker_domain"))
    if not wdom:
        return False
    changed = False
    async with INBOUNDS_LOCK:
        wid = next((i for i, ib in INBOUNDS.items() if (ib.get("protocol") or "").lower() == "worker"), None)
        if wid:
            ib = INBOUNDS[wid]
            if not ib.get("advanced_customized") and ((ib.get("domain") or "") != wdom or (ib.get("external_domain") or "") != wdom):
                ib["domain"] = wdom
                ib["external_domain"] = wdom
                changed = True
        else:
            INBOUNDS["default-worker"] = {
                "name": "Worker (Multi-Location)",
                "protocol": "worker",
                "port": 443,
                "network": "ws",
                "security": "tls",
                "domain": wdom,
                "external_domain": wdom,
                "sni": "www.hcaptcha.com",
                "spoof_ip": "8.6.112.4",
                "external_port": 443,
                "fingerprint": "chrome",
                "reality_settings": {},
                "xhttp_settings": {},
                "ws_settings": {"path": "/ws/{uuid}"},
                "grpc_settings": {},
                "created_at": datetime.now().isoformat(),
            }
            changed = True
    if changed:
        asyncio.create_task(save_state())
    return True


# ── Daily proxy source sync ──────────────────────────────────────────────────
# Source file format (ProxyIP-Daily.md by NiREvil):
#   ## 🇩🇪 Germany (517 proxies)      ← flag emoji encodes the ISO code
#   <details><summary>...</summary>
#   | IP | ISP | Location | Risk Score |
#   | <pre><code>94.141.123.243</code></pre> | ISP | Hesse, Frankfurt | badge |
# ISP-grouped sections (Google/Amazon/…) have no flag → skipped.
_FLAG_RE = re.compile(r"^##\s*([\U0001F1E6-\U0001F1FF]{2})\s*([^\s(][^()]*?)\s*\(\d+\s*proxies\)")
_IPCELL_RE = re.compile(r"<pre><code>\s*((?:\d{1,3}\.){3}\d{1,3}|[a-z0-9.-]+\.[a-z]{2,})\s*</code></pre>", re.I)
# A few sections show only a bare code (e.g. "AD") instead of a full name.
_CODE_NAME = {
    "AD": "Andorra", "BA": "Bosnia & Herzegovina", "BD": "Bangladesh",
    "DO": "Dominican Republic", "IS": "Iceland", "KG": "Kyrgyzstan", "SY": "Syria",
}


def _code_to_flag(code: str) -> str:
    """Encode an ISO 3166-1 alpha-2 code into a flag emoji."""
    code = str(code or "").strip().upper()
    if len(code) != 2 or not code.isalpha():
        return ""
    return chr(0x1F1E6 + (ord(code[0]) - ord('A'))) + chr(0x1F1E6 + (ord(code[1]) - ord('A')))


# ══════════════════════════════════════════════════════════════════════════════
# Vercel Domain — TLS WebSocket clients -> Vercel WS bridge -> Railway WS relay
# ══════════════════════════════════════════════════════════════════════════════


# ══════════════════════════════════════════════════════════════════════════════
# TUNNEL — user → Railway → Cloudflare Worker → site
# The tunnel inbound is a TLS+WS inbound on the RAILWAY domain with path
# /tunnel/{uuid}. Railway forwards to the Worker; the Worker connects out to
# the destination. The tunnel has its own dedicated KV namespace (TUNNEL_KV).
# ══════════════════════════════════════════════════════════════════════════════


# ══════════════════════════════════════════════════════════════════════════════
# WORKER SECTION — three accordions (Tunnel / Reverse / Worker), one inbound each
# ══════════════════════════════════════════════════════════════════════════════


# ══════════════════════════════════════════════════════════════════════════════
# EXTERNAL PROXIES — PROXY tab
# ══════════════════════════════════════════════════════════════════════════════

_COUNTRY_NAMES = {
    "AF": "Afghanistan", "AL": "Albania", "AM": "Armenia", "AR": "Argentina", "AT": "Austria", "AU": "Australia",
    "AZ": "Azerbaijan", "BA": "Bosnia", "BD": "Bangladesh", "BE": "Belgium", "BG": "Bulgaria", "BR": "Brazil",
    "BY": "Belarus", "CA": "Canada", "CH": "Switzerland", "CL": "Chile", "CN": "China", "CO": "Colombia",
    "CR": "Costa Rica", "CY": "Cyprus", "CZ": "Czechia", "DE": "Germany", "DK": "Denmark", "EE": "Estonia",
    "EG": "Egypt", "ES": "Spain", "FI": "Finland", "FR": "France", "GB": "United Kingdom", "GE": "Georgia",
    "GR": "Greece", "HK": "Hong Kong", "HR": "Croatia", "HU": "Hungary", "ID": "Indonesia", "IE": "Ireland",
    "IL": "Israel", "IN": "India", "IQ": "Iraq", "IR": "Iran", "IS": "Iceland", "IT": "Italy", "JO": "Jordan",
    "JP": "Japan", "KE": "Kenya", "KH": "Cambodia", "KR": "South Korea", "KW": "Kuwait", "KZ": "Kazakhstan",
    "LB": "Lebanon", "LT": "Lithuania", "LU": "Luxembourg", "LV": "Latvia", "MA": "Morocco", "MX": "Mexico",
    "MY": "Malaysia", "NG": "Nigeria", "NL": "Netherlands", "NO": "Norway", "NZ": "New Zealand", "OM": "Oman",
    "PA": "Panama", "PE": "Peru", "PH": "Philippines", "PK": "Pakistan", "PL": "Poland", "PT": "Portugal",
    "PY": "Paraguay", "QA": "Qatar", "RO": "Romania", "RS": "Serbia", "RU": "Russia", "SA": "Saudi Arabia",
    "SE": "Sweden", "SG": "Singapore", "SI": "Slovenia", "SK": "Slovakia", "TH": "Thailand", "TN": "Tunisia",
    "TR": "Turkey", "TW": "Taiwan", "UA": "Ukraine", "US": "United States", "UY": "Uruguay", "UZ": "Uzbekistan",
    "VN": "Vietnam", "ZA": "South Africa",
}


async def _proxy_test_connect_once(proxy: dict) -> dict:
    """Probe one explicit proxy protocol through an actual HTTP request."""
    protocol = str(proxy.get("protocol") or "").lower()
    host = str(proxy.get("host") or "").strip()
    try:
        port = int(proxy.get("port") or 0)
    except (TypeError, ValueError):
        port = 0
    username = str(proxy.get("username") or "")
    password = str(proxy.get("password") or "")
    result = {"protocol": protocol, "ping_ms": None, "egress_ip": "", "working": False, "error": "",
              "tls_hostname_verified": None}
    if not host or not (1 <= port <= 65535):
        result["error"] = "host/port نامعتبر"
        return result
    if protocol not in ("socks4", "socks5", "http", "https"):
        result["error"] = "protocol نامعتبر"
        return result
    if protocol == "https":
        tls_host = host.strip().strip("[]").split("%", 1)[0]
        try:
            ipaddress.ip_address(tls_host)
            result["tls_hostname_verified"] = False
        except ValueError:
            result["tls_hostname_verified"] = True
    started = time.monotonic()
    writer = None
    try:
        proxy_dict = {"protocol": protocol, "hostname": host, "port": port,
                      "username": username, "password": password}
        async def open_tunnel():
            if protocol == "socks4":
                return await _socks4_connect(proxy_dict, "api.ipify.org", 80)
            if protocol == "socks5":
                return await _socks5_connect(proxy_dict, "api.ipify.org", 80)
            return await _http_connect(proxy_dict, "api.ipify.org", 80, tls=(protocol == "https"))
        reader, writer = await asyncio.wait_for(open_tunnel(), timeout=5.0)
        result["ping_ms"] = round((time.monotonic() - started) * 1000, 1)
        writer.write(b"GET /?format=json HTTP/1.1\r\nHost: api.ipify.org\r\nConnection: close\r\n\r\n")
        await writer.drain()
        status = await asyncio.wait_for(reader.readline(), timeout=3.0)
        match = re.match(rb"HTTP/\d(?:\.\d)?\s+(\d{3})", status)
        if not match:
            raise ConnectionError("پاسخ HTTP معتبر از مقصد دریافت نشد")
        status_code = int(match.group(1))
        if status_code < 200 or status_code >= 400:
            raise ConnectionError(f"مقصد پاسخ HTTP {status_code} داد")
        headers_raw = await asyncio.wait_for(reader.readuntil(b"\r\n\r\n"), timeout=3.0)
        body_raw = b""
        length_match = re.search(rb"(?im)^content-length:\s*(\d+)", headers_raw)
        try:
            if length_match:
                body_raw = await asyncio.wait_for(reader.readexactly(min(int(length_match.group(1)), 512)), timeout=2.0)
            else:
                body_raw = await asyncio.wait_for(reader.read(512), timeout=2.0)
        except Exception:
            pass
        body = body_raw.decode("utf-8", errors="ignore")
        candidates = re.findall(r'"ip"\s*:\s*"([^" ]+)"', body)
        candidates.extend(re.findall(r"(?<![0-9])(?:\d{1,3}\.){3}\d{1,3}(?![0-9])", body))
        candidates.extend(re.findall(r"(?<![A-Fa-f0-9:])[A-Fa-f0-9:]{3,}(?![A-Fa-f0-9:])", body))
        for candidate_ip in candidates:
            try:
                parsed_ip = ipaddress.ip_address(candidate_ip.strip())
                if parsed_ip.is_global:
                    result["egress_ip"] = str(parsed_ip)
                    break
            except Exception:
                continue
        result["working"] = True
    except Exception as exc:
        result["error"] = str(exc)[:200] or type(exc).__name__
    finally:
        if writer is not None:
            await _close_writer_safely(writer)
    return result


async def _proxy_test_connect(proxy: dict) -> dict:
    """Detect SOCKS4/5 and HTTP/HTTPS, selecting the fastest working tunnel."""
    protocols = ("socks4", "socks5", "http", "https")
    host = str(proxy.get("host") or "").strip()
    try:
        port = int(proxy.get("port") or 0)
    except (TypeError, ValueError):
        port = 0
    if not host or not (1 <= port <= 65535):
        return {"protocol": "", "ping_ms": None, "egress_ip": "", "working": False, "error": "host/port نامعتبر"}

    async def probe(protocol: str):
        candidate = {**proxy, "protocol": protocol}
        try:
            return await asyncio.wait_for(_proxy_test_connect_once(candidate), timeout=6.0)
        except Exception as exc:
            return {"protocol": protocol, "ping_ms": None, "egress_ip": "", "working": False, "error": str(exc)[:160] or type(exc).__name__}

    results = await asyncio.gather(*(probe(proto) for proto in protocols))
    successful = [r for r in results if r.get("working")]
    retry_count = 0
    if not successful:
        # Some proxy daemons reject the first connection while starting their
        # listener; repeat the protocol sweep once so the first UI test behaves
        # like subsequent tests without pinning a guessed protocol.
        await asyncio.sleep(0.25)
        results = await asyncio.gather(*(probe(proto) for proto in protocols))
        successful = [r for r in results if r.get("working")]
        retry_count = 1
    if successful:
        best = min(successful, key=lambda item: float(item.get("ping_ms") or float("inf")))
        best["tested_protocols"] = protocols
        if retry_count:
            best["retry_count"] = retry_count
        return best
    errors = []
    for result in results:
        detail = str(result.get("error") or "failed")
        if detail not in errors:
            errors.append(detail)
    return {"protocol": "", "ping_ms": None, "egress_ip": "", "working": False,
            "tested_protocols": protocols, "error": "؛ ".join(errors)[:200]}

async def _migrate_proxy_protocols() -> None:
    """Auto-detect protocol for proxy records saved before protocol probing."""
    pending = [(pid, dict(proxy)) for pid, proxy in PROXIES.items()
               if not proxy.get("protocol_detected")]
    if not pending:
        return
    semaphore = asyncio.Semaphore(4)

    async def detect(pid: str, proxy: dict):
        async with semaphore:
            try:
                result = await _proxy_test_connect(proxy)
            except Exception as exc:
                logger.info("proxy protocol migration failed for %s: %s", pid, exc)
                return pid, None
        return pid, result

    results = await asyncio.gather(*(detect(pid, proxy) for pid, proxy in pending))
    changed = False
    async with PROXIES_LOCK:
        for pid, result in results:
            if not result or not result.get("working") or pid not in PROXIES:
                continue
            PROXIES[pid].update({
                "protocol": result.get("protocol") or PROXIES[pid].get("protocol", "http"),
                "protocol_detected": True,
                "ping_ms": result.get("ping_ms"),
                "egress_ip": result.get("egress_ip") or "",
                "working": True,
                "last_test_at": now_ir().isoformat(timespec="seconds"),
                "error": "",
            })
            changed = True
    if changed:
        await save_state()
        log_activity("proxy", "پروتکل پروکسی‌های ذخیره‌شده خودکار شناسایی شد", "ok")


async def _ensure_proxy_inbound(proxy: dict) -> str:
    """Create/refresh the TLS+WS inbound that owns a proxy's path namespace.

    The inbound is a plain VLESS/WS/TLS transport on the panel domain (the same
    listener as the default TLS+WS inbound); only its ws path differs:
    /px/{proxy_id}/{uuid}. Keeping it a real inbound means every existing config
    endpoint (subscription, QR, per-user config, groups) picks proxy configs up
    with no special-casing.
    """
    proxy_id = str(proxy.get("id") or "")
    if not proxy_id:
        return ""
    panel_domain = _safe_host(SETTINGS.get("domain"), get_host())
    pxiid = proxy_inbound_id(proxy_id)
    name = f"Proxy · {proxy.get('country_flag') or ''} {proxy.get('country') or proxy_id}".strip()
    async with INBOUNDS_LOCK:
        ib = INBOUNDS.get(pxiid)
        if ib is None:
            ib = {"created_at": datetime.now().isoformat()}
            INBOUNDS[pxiid] = ib
        ib.update({
            "name": name,
            "protocol": "vless",
            "inbound_type": "transport",
            "proxy_id": proxy_id,
            "proxy_managed": True,
            "port": 443,
            "network": "ws",
            "security": "tls",
            "domain": panel_domain,
            "external_domain": panel_domain,
            "sni": "",
            "external_port": 443,
            "fingerprint": "chrome",
            "ws_settings": {"path": f"/px/{proxy_id}/{{uuid}}"},
            "path": f"/px/{proxy_id}/{{uuid}}",
            "reality_settings": {},
            "xhttp_settings": {},
            "grpc_settings": {},
        })
    return pxiid


def _proxy_config_link(user: dict, uid: str, proxy: dict, cfg_uuid: str, pxiid: str) -> dict:
    """Build the extra LINK that backs a user's proxy-bound config."""
    country = str(proxy.get("country") or "Proxy")
    flag = str(proxy.get("country_flag") or "")
    return {
        "label": f"{user.get('username', uid)} {flag} {country}".strip(),
        "limit_bytes": int(user.get("traffic_limit_bytes") or 0),
        "used_bytes": 0,
        "created_at": now_ir().isoformat(timespec="seconds"),
        "active": user.get("status") == "active",
        "expires_at": user.get("expire_at"),
        "note": f"External proxy {country}",
        "is_default": False,
        "sub_id": None,
        "protocol": "vless-ws",
        "path": f"/px/{proxy['id']}/{cfg_uuid}",
        "user_id": uid,
        "proxy_id": proxy["id"],
        "inbound_id": pxiid,
        "relay_enabled": True,
        "relay_inbound_id": find_default_tls_ws_inbound_id(),
        "relay_inbound_ids": [i for i in [find_default_tls_ws_inbound_id()] if i],
        "shared_quota": True,
    }


# ══════════════════════════════════════════════════════════════════════════════
# IP SCANNER endpoints — live-saved scanned IPs + DNS resolve for the TCP tab
# ══════════════════════════════════════════════════════════════════════════════


# ══════════════════════════════════════════════════════════════════════════════
# SNI SCANNER endpoints — scan SNI list and find fastest for Reality
# ══════════════════════════════════════════════════════════════════════════════


# ══════════════════════════════════════════════════════════════════════════════
# TELEGRAM BOT AUTOMATION
# ══════════════════════════════════════════════════════════════════════════════


# ══════════════════════════════════════════════════════════════════════════════
# PROXY IP endpoints
# ══════════════════════════════════════════════════════════════════════════════

# (removed dead proxy-ips endpoints — proxy source is now the daily GitHub list)


if __name__ == "__main__":
    uvicorn.run("main:app", host="0.0.0.0", port=CONFIG["port"], log_level="info", workers=1)
