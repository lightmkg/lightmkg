"""Diagnostic launcher for the protected SpiderPanel backend.

The compiled backend remains unchanged. This module loads it under its required
module name (``main``), adds explicit startup/configuration diagnostics, and
keeps the original FastAPI app and routes intact.
"""
from __future__ import annotations

import importlib.util
import logging
import os
import platform
import sys
from contextlib import asynccontextmanager
from pathlib import Path
from types import ModuleType
from typing import Any, AsyncIterator

LOG_FORMAT = "%(asctime)s [%(levelname)s] %(name)s: %(message)s"
logging.basicConfig(
    level=os.getenv("LOG_LEVEL", "INFO").upper(),
    format=LOG_FORMAT,
    stream=sys.stdout,
    force=True,
)
logger = logging.getLogger("spiderpanel")

BASE_DIR = Path(__file__).resolve().parent
NATIVE_BACKEND = BASE_DIR / "backend.cpython-313-x86_64-linux-gnu.so"


def _load_native_backend() -> ModuleType:
    """Load the Cython extension as module 'main' (required by PyInit_main)."""
    if not NATIVE_BACKEND.is_file():
        raise RuntimeError(
            "Compiled SpiderPanel backend is missing: "
            f"{NATIVE_BACKEND}. Check that the backend .so file is included in the image."
        )

    spec = importlib.util.spec_from_file_location("main", NATIVE_BACKEND)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"Could not create an import loader for {NATIVE_BACKEND}")

    module = importlib.util.module_from_spec(spec)
    sys.modules["main"] = module
    try:
        spec.loader.exec_module(module)
    except BaseException:
        sys.modules.pop("main", None)
        logger.exception("[SPIDER][BACKEND_IMPORT_ERROR] Compiled backend failed to import")
        raise

    logger.info(
        "[SPIDER][BACKEND_LOADED] Compiled backend loaded; Python=%s; platform=%s",
        platform.python_version(),
        platform.platform(),
    )
    return module


native = _load_native_backend()
app = native.app


def _log_runtime_environment() -> None:
    """Log useful deployment settings without exposing credentials."""
    public_url = getattr(native, "PUBLIC_URL", os.getenv("PUBLIC_URL", ""))
    admin_password = getattr(native, "PASSWORD", os.getenv("ADMIN_PASSWORD", ""))
    data_dir = os.getenv("DATA_DIR", "<not set>")

    logger.info("[SPIDER][ENV] PUBLIC_URL received by backend: %r", public_url)
    logger.info(
        "[SPIDER][ENV] ADMIN_PASSWORD configured=%s length=%d (value hidden)",
        bool(admin_password),
        len(admin_password or ""),
    )
    logger.info("[SPIDER][ENV] DATA_DIR=%r", data_dir)
    logger.info("[SPIDER][ENV] PORT=%r", os.getenv("PORT", "<not set>"))
    logger.info("[SPIDER][ENV] Railway service=%r", os.getenv("RAILWAY_SERVICE_NAME", "<not set>"))
    logger.info("[SPIDER][ENV] Database path=%s", getattr(native, "DB", "<unknown>"))


def _log_configuration_error(exc: Exception) -> None:
    message = str(exc)
    logger.exception("[SPIDER][CONFIG_ERROR] Startup configuration validation failed: %s", message)

    if "PUBLIC_URL" in message:
        actual = getattr(native, "PUBLIC_URL", os.getenv("PUBLIC_URL", ""))
        logger.error("[SPIDER][CONFIG_HINT] Current PUBLIC_URL=%r", actual)
        logger.error(
            "[SPIDER][CONFIG_HINT] Set PUBLIC_URL to the exact public origin, "
            "for example https://your-service.up.railway.app; do not include a path, "
            "query string, fragment, or trailing slash. Include https://."
        )
    elif "ADMIN_PASSWORD" in message:
        logger.error(
            "[SPIDER][CONFIG_HINT] Set ADMIN_PASSWORD in Railway Variables. "
            "Use at least 12 characters; the password value is never printed."
        )
    else:
        logger.error(
            "[SPIDER][CONFIG_HINT] Review the environment variables and persistent-volume "
            "settings in Railway. See the traceback above for the exact failing line."
        )


@asynccontextmanager
async def diagnostic_lifespan(application: Any) -> AsyncIterator[None]:
    """Validate settings first, then run the original backend lifespan."""
    logger.info("[SPIDER][STARTUP] Starting SpiderPanel")
    _log_runtime_environment()

    try:
        parsed_url = native.settings()
        logger.info(
            "[SPIDER][CONFIG_OK] Configuration accepted; public origin=%s://%s",
            parsed_url.scheme,
            parsed_url.netloc,
        )
    except Exception as exc:
        _log_configuration_error(exc)
        raise

    try:
        async with native.lifespan(application):
            logger.info("[SPIDER][STARTUP_OK] Original application startup completed")
            yield
    except Exception:
        logger.exception(
            "[SPIDER][STARTUP_OR_LIFESPAN_ERROR] Backend failed during startup or shutdown. "
            "Full traceback follows."
        )
        raise
    finally:
        logger.info("[SPIDER][SHUTDOWN] SpiderPanel lifespan ended")


# Replace only the lifespan wrapper; all original routes and backend logic remain intact.
app.router.lifespan_context = diagnostic_lifespan


@app.middleware("http")
async def log_http_failures(request: Any, call_next: Any) -> Any:
    """Write request paths and tracebacks for unexpected server-side failures."""
    try:
        response = await call_next(request)
    except Exception:
        logger.exception(
            "[SPIDER][HTTP_EXCEPTION] Unhandled error for %s %s",
            request.method,
            request.url.path,
        )
        raise

    if response.status_code >= 500:
        logger.error(
            "[SPIDER][HTTP_5XX] %s %s returned HTTP %s",
            request.method,
            request.url.path,
            response.status_code,
        )
    return response


logger.info("[SPIDER][APP_READY] Diagnostic entrypoint imported; app=%s", type(app).__name__)
