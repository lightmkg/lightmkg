"""Inert replacements for the advanced modules removed from Scorpion."""
from types import SimpleNamespace


def _none(*a, **k):
    return None


async def _anone(*a, **k):
    return None


class CloudflareWorkerError(Exception):
    pass


async def cf_disabled(*a, **k):
    raise CloudflareWorkerError("this feature was removed")


tm = SimpleNamespace(
    TM_PROTOCOL="tm", load_state=_none, dump_state=lambda: {},
    is_tm_inbound=lambda ib: False, find_tm_inbound_id=_none,
    tm_client_configs=lambda u: [], tm_client_config=lambda u: "",
)
relays = SimpleNamespace(is_relay_inbound=lambda ib: False, relay_kind_of=_none, RELAYS={})
