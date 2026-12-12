"""
╔══════════════════════════════════════════════════════╗
║        UnknownXHosting — New Era Bot  v2.0           ║
║        Owner    : @UnknownNvrDie                     ║
║        Owner ID : 7642584056                         ║
║        File     : Unknownxhost.py                    ║
╚══════════════════════════════════════════════════════╝

Security Features:
  • All bot tokens encrypted at rest with Fernet
  • Per-action rate limiter + global anti-flood
  • File security scanner blocks dangerous code on upload
  • Subprocess isolation: hosted bots cannot read host secrets
  • Fernet key stored chmod 600 (owner read-only)

Payment Modes (Admin Panel → 💱 Payment Mode):
  • Manual          : owner's QR + user sends a screenshot, owner verifies
  • FamPay Gateway  : per-order QR, auto-verified via UnknownxFam-gateway
    (gateway key + UPI are hard-coded in the FAMPAY_KEY / FAMPAY_UPI constants)

Requirements:
    pip install python-telegram-bot==22.7 flask psutil requests cryptography

Run:
    python Unknownxhost.py
    or:  BOT_TOKEN=xxx python UnknownXhost.py

Environment variables:
  BOT_TOKEN : required — this host bot's Telegram token (never hard-code it)
  DATA_DIR  : optional — folder for all runtime data (Railway: mount a volume, e.g. /data)
  PORT      : set automatically by Railway (health check on /health)
"""

from __future__ import annotations

import html
import os
import re
import uuid
import json
import shutil
import zipfile
import hashlib
import random
import string
import signal
import logging
import traceback
import stat
import threading
import subprocess
import time
import shlex
import sys
import asyncio
import resource
import pwd
import socket
import urllib.request as _urlreq
import urllib.parse   as _urlparse
import urllib.error   as _urlerr
from datetime import datetime, timedelta, timezone
from typing import Optional, Tuple
from concurrent.futures import ThreadPoolExecutor, as_completed
from io import BytesIO

try:
    import psutil as _psutil
    _PSUTIL = True
except ImportError as _psutil_err:
    _PSUTIL = False
    print(f"[STARTUP WARNING] psutil not importable — RAM display and RAM "
          f"auto-kill enforcement are BOTH disabled until this is fixed: {_psutil_err}")

try:
    from cryptography.fernet import Fernet
    _CRYPTO_AVAILABLE = True
except ImportError:
    _CRYPTO_AVAILABLE = False

from telegram import Update, InlineKeyboardButton, InlineKeyboardMarkup, CallbackQuery
from telegram.error import BadRequest, NetworkError, TimedOut, Forbidden, RetryAfter
from telegram.ext import (
    ApplicationBuilder,
    CommandHandler,
    CallbackQueryHandler,
    MessageHandler,
    ContextTypes,
    filters,
)
from telegram.constants import ParseMode

# ==========================================
# Smooth Button Transitions
# ==========================================
# Telegram's Bot API has no fade/cross-dissolve primitive for edited
# messages — that part is 100% controlled by the Telegram client, not the
# bot. What we CAN do is stop the new content from landing in the exact
# same instant as the tap, so the client's own tap-ripple/highlight
# animation has time to finish before the message body changes. This is
# patched once here (instead of touching all 371 individual button
# handlers) because nearly every handler calls CallbackQuery.edit_message_text
# under the hood via `q.edit_message_text(...)`.
_SMOOTH_TRANSITION_DELAY = 0.15  # seconds — tweak to taste

_ORIG_CQ_EDIT_MESSAGE_TEXT = CallbackQuery.edit_message_text

async def _smooth_cq_edit_message_text(self, *args, **kwargs):
    await asyncio.sleep(_SMOOTH_TRANSITION_DELAY)
    return await _ORIG_CQ_EDIT_MESSAGE_TEXT(self, *args, **kwargs)

CallbackQuery.edit_message_text = _smooth_cq_edit_message_text

# ── RC theme safety net ─────────────────────────────────────────────────
# Every HTML message sent by THIS bot (ExtBot) is passed through bold_plain()
# so no stray plain text is left — the whole UI reads bold like the RC Store
# Bot.  Hosted-bot sends use plain `Bot` objects and are not touched.
def _install_theme_hooks():
    from telegram.ext import ExtBot as _ExtBot
    def _wrap(orig, field, pos):
        async def _w(self, *args, **kwargs):
            try:
                pm = kwargs.get("parse_mode")
                if str(getattr(pm, "value", pm) or "").upper() == "HTML":
                    if isinstance(kwargs.get(field), str) and kwargs[field]:
                        kwargs[field] = bold_plain(kwargs[field])
                    elif pos is not None and len(args) > pos and isinstance(args[pos], str) and field not in kwargs:
                        args = args[:pos] + (bold_plain(args[pos]),) + args[pos + 1:]
            except Exception:
                pass
            return await orig(self, *args, **kwargs)
        _w.__name__ = getattr(orig, "__name__", "_w")
        return _w
    for _name, _field, _pos in (
        ("send_message", "text", 1), ("edit_message_text", "text", 0),
        ("send_photo", "caption", None), ("send_document", "caption", None),
        ("send_video", "caption", None), ("send_animation", "caption", None),
        ("edit_message_caption", "caption", None),
    ):
        _orig = getattr(_ExtBot, _name, None)
        if _orig is not None and not getattr(_orig, "_rc_theme", False):
            _new = _wrap(_orig, _field, _pos)
            _new._rc_theme = True
            setattr(_ExtBot, _name, _new)

#  Prevents Replit from killing the process due
#  to inactivity. Also used by UptimeRobot pings.
try:
    from flask import Flask as _Flask
    from threading import Thread as _Thread

    _flask_app = _Flask("keep_alive")

    @_flask_app.route("/")
    def _home():
        return "✅ UnknownXHost Bot is alive and running!"

    @_flask_app.route("/health")
    def _health():
        return {"status": "ok", "bot": "UnknownXHosting v2.0"}, 200

    def _run_flask():
        import os as _os
        port = int(_os.environ.get("PORT", 8000))
        import logging as _logging
        _logging.getLogger("werkzeug").setLevel(_logging.ERROR)
        _flask_app.run(host="0.0.0.0", port=port, use_reloader=False, threaded=True)

    def keep_alive():
        t = _Thread(target=_run_flask, daemon=True)
        t.start()
        print(f"[KEEP-ALIVE] Flask keep-alive server started on port {os.environ.get('PORT', 8000)}.")

    _KEEP_ALIVE_AVAILABLE = True
except ImportError:
    def keep_alive():
        print("[KEEP-ALIVE] flask not installed — keep-alive disabled. Run: pip install flask")
    _KEEP_ALIVE_AVAILABLE = False


Bot_token = os.environ.get("BOT_TOKEN", "").strip()
if not Bot_token:
    sys.exit(
        "[STARTUP ERROR] BOT_TOKEN environment variable is not set.\n"
        "Set it before starting the bot, e.g.:\n"
        "    BOT_TOKEN=123456:ABC-your-token python Unknownxhost.py\n"
        "This host bot's own token must never be hardcoded in source — "
        "anyone with the file (or the repo/git history) would get full control of the bot."
    )


OWNER_ID   = 7642584056
ADMIN_IDS  = [OWNER_ID]
DEVELOPER_USERNAME = "UnknownNvrDie"

CLOUD_STORAGE_CHAT_ID = -1003909692553
CLOUD_STORAGE_TAG     = "#BOT_STORAGE"       # prefix on every storage message
CLOUD_BACKUP_TAG      = "#BOT_STORAGE_BACKUP"  # prefix on backup messages

HARDCODED_FJ_CHANNELS = [
    {"title": "Updates & Codes", "username": "@UnknownXBotUpdateAndCodes", "link": "https://t.me/UnknownXBotUpdateAndCodes"},
    {"title": "Bots Hub",        "username": "@UnknownXBotsHub",            "link": "https://t.me/UnknownXBotsHub"},
]
# DATA_DIR lets a host (e.g. Railway) keep all runtime data on a persistent volume.
BASE_DIR          = os.path.abspath(os.environ.get("DATA_DIR") or os.path.dirname(os.path.abspath(__file__)))
os.makedirs(BASE_DIR, exist_ok=True)
DB_PATH           = os.path.join(BASE_DIR, "hosting_data.json")
BOTS_DIR          = os.path.join(BASE_DIR, "bots")
HOSTED_FILES_DIR      = os.path.join(BASE_DIR, "hosted_files")        # uploaded bot files (shown to users)
BOT_DATA_DIR          = os.path.join(BASE_DIR, "bot_data")            # runtime working dirs (data files created by bots)
HOSTED_BOT_USERS_DIR  = os.path.join(BASE_DIR, "hosted_bot_users")    # per-bot user lists (separate from hosting-bot users)
BACKUP_DIR        = os.path.join(BASE_DIR, "backup")
LOGS_DIR          = os.path.join(BASE_DIR, "bot_logs")
MAX_BYTES  = 25 * 1024 * 1024    # 25 MB
LOG_LINES  = 60
ALLOWED_EXTENSIONS = {".py"}
START_TIME = datetime.now(timezone.utc)


def _setup_security_logger() -> logging.Logger:
    sec_logger = logging.getLogger("hosting_security")
    sec_logger.setLevel(logging.INFO)
    if sec_logger.handlers:
        return sec_logger
    formatter = logging.Formatter(
        "%(asctime)s [SECURITY] %(levelname)s | %(message)s",
        datefmt="%Y-%m-%d %H:%M:%S"
    )
    log_dir = LOGS_DIR
    os.makedirs(log_dir, exist_ok=True)
    fh = logging.FileHandler(os.path.join(log_dir, "security_audit.log"), encoding="utf-8")
    fh.setFormatter(formatter)
    sec_logger.addHandler(fh)
    sh = logging.StreamHandler()
    sh.setFormatter(formatter)
    sec_logger.addHandler(sh)
    sec_logger.propagate = False
    return sec_logger

_SECLOG = _setup_security_logger()

def _sec_event(event_type: str, detail: str, user_id: int | None = None,
               filename: str | None = None) -> None:
    """Emit a structured security audit log entry."""
    parts = [f"event={event_type}"]
    if user_id is not None:
        parts.append(f"user={user_id}")
    if filename:
        parts.append(f"file={filename!r}")
    parts.append(f"detail={detail!r}")
    _SECLOG.warning(" | ".join(parts))

_IST = timezone(timedelta(hours=5, minutes=30))

def _now_ist() -> datetime:
    return datetime.now(_IST)

def _now() -> str:
    return _now_ist().isoformat()

def _parse_dt(iso_str: str) -> datetime:
    """
    Parse an ISO datetime string.
    - New entries: timezone-aware IST strings → returned as-is.
    - Short date strings like "15-04-2027" → parsed as IST midnight.
    - Old entries: naive UTC strings → treated as UTC, converted to IST.
    Always returns a timezone-aware datetime in IST for consistent comparison.
    """
    if iso_str and re.match(r"^\d{2}-\d{2}-\d{4}$", iso_str):
        dt = datetime.strptime(iso_str, "%d-%m-%Y").replace(tzinfo=_IST)
        return dt
    dt = datetime.fromisoformat(iso_str)
    if dt.tzinfo is None:
        dt = dt.replace(tzinfo=timezone.utc).astimezone(_IST)
    return dt
PIP_INSTALL_TIMEOUT = 180

PIP_TARGET_DIR = os.path.join(BASE_DIR, "pip_packages")
os.makedirs(PIP_TARGET_DIR, exist_ok=True)

# Plans — lifetime has file_limit=-1 / ram_mb=-1 meaning truly unlimited.
# ram_mb is the per-bot RAM ceiling (MB) enforced by the RAM watchdog (see
# _ram_enforcer_loop): a bot whose live RSS exceeds its owner's plan limit
# gets auto-stopped and the owner is notified.
PLANS = {
    "free":      {"name": "Fʀᴇᴇ",              "emoji": "🆓", "file_limit": 2,   "run_limit": 2,   "ram_mb": 312,  "price": "Free",    "needs_approval": True},
    "baby":      {"name": "Bᴀʙʏ",              "emoji": "🍼", "file_limit": 5,   "run_limit": 5,   "ram_mb": 512,  "price": "₹69",     "needs_approval": False},
    "basic":     {"name": "Bᴀꜱɪᴄ",             "emoji": "⭐", "file_limit": 10,  "run_limit": 10,  "ram_mb": 1024, "price": "₹99",     "needs_approval": False},
    "premium":   {"name": "Pʀᴇᴍɪᴜᴍ",           "emoji": "💎", "file_limit": 25,  "run_limit": 25,  "ram_mb": 2048, "price": "₹199",    "needs_approval": False},
    "god":       {"name": "Gᴏᴅ",               "emoji": "⚡", "file_limit": 150, "run_limit": 150, "ram_mb": 4096, "price": "₹499",    "needs_approval": False},
    "ultimate":  {"name": "Uʟᴛɪᴍᴀᴛᴇ",          "emoji": "👑", "file_limit": 999, "run_limit": 999, "ram_mb": 8192, "price": "₹999",    "needs_approval": False},
    "lifetime":  {"name": "Uɴʟɪᴍɪᴛᴇᴅ Lɪꜰᴇᴛɪᴍᴇ","emoji": "♾️", "file_limit": -1,  "run_limit": -1,  "ram_mb": -1,   "price": "₹1500",   "needs_approval": False},
}

UNLIMITED_SENTINEL = -1

os.makedirs(BOTS_DIR,             exist_ok=True)
os.makedirs(HOSTED_FILES_DIR,     exist_ok=True)
os.makedirs(BOT_DATA_DIR,         exist_ok=True)
os.makedirs(BACKUP_DIR,           exist_ok=True)
os.makedirs(LOGS_DIR,             exist_ok=True)
os.makedirs(HOSTED_BOT_USERS_DIR, exist_ok=True)

#  SANDBOX / CONTAINER SECURITY CONFIG

# Max RAM per hosted bot process (256 MB)
_BOT_MAX_RAM_BYTES = 256 * 1024 * 1024
# Max CPU time per bot process (seconds, hard limit)
_BOT_MAX_CPU_SECS  = 3600
# Whether bubblewrap (bwrap) is available for full namespace isolation
_BWRAP_PATH = shutil.which("bwrap")
# Whether firejail is available as an alternative sandbox
_FIREJAIL_PATH = shutil.which("firejail")

# Directories that hosted bots must NEVER be able to reach
_BLOCKED_PATHS = ["/root", "/home", "/etc/shadow", "/etc/passwd"]

# ── Host-process resource ceiling ──────────────────────────────────────
# Every running hosted bot costs the HOST process (this script, not the
# sandboxed child) roughly:
#   • 1 OS process   (the subprocess.Popen'd bot)
#   • 1 open file    (the shared stdout/stderr log file handle)
#   • 1 OS thread    (its dedicated watchdog thread)
# At 300-400 concurrently running bots that adds up fast, and most Linux/
# Termux environments default to a soft RLIMIT_NOFILE of ~1024 and a
# fairly low RLIMIT_NPROC, which silently caps how many bots can actually
# stay running. This raises this process's own limits (not the sandboxed
# per-bot limits set in _sandbox_preexec, which are untouched) up to
# whatever the hard ceiling allows, so 300-400 concurrent bots is
# actually reachable instead of failing partway with "Too many open
# files" / "Resource temporarily unavailable".
_HOST_TARGET_NOFILE = 65536
_HOST_TARGET_NPROC  = 16384

def _raise_host_rlimits() -> None:
    for res, target, label in (
        (resource.RLIMIT_NOFILE, _HOST_TARGET_NOFILE, "RLIMIT_NOFILE"),
        (resource.RLIMIT_NPROC,  _HOST_TARGET_NPROC,  "RLIMIT_NPROC"),
    ):
        try:
            soft, hard = resource.getrlimit(res)
            ceiling = hard if hard != resource.RLIM_INFINITY else target
            new_soft = min(target, ceiling)
            if new_soft > soft:
                resource.setrlimit(res, (new_soft, hard))
                print(f"[LIMITS] {label} raised: {soft} → {new_soft} (hard={hard})")
            else:
                print(f"[LIMITS] {label} already {soft} (hard={hard}), no change made")
        except Exception as e:
            print(f"[LIMITS] Could not raise {label}: {e}")

_DECOY_MSG = "𝘽𝙚𝙝𝙖𝙣 𝙠𝙚 𝙡𝙤𝙙𝙚 𝙈𝙠𝙘 𝙏𝙚𝙧𝙞 𝙡𝙚 𝙡𝙤𝙙𝙖 𝙡𝙚𝙡𝙚 🍌🖕\n"
# Sub-directory created inside each bot's working dir to hold the injected
# sitecustomize.py that enforces filesystem confinement at the Python level.
_SANDBOX_INJECT_SUBDIR = ".sandbox_inject"

def _sandbox_preexec(bot_dir: str):
    try:
        os.setsid()
        # NOTE: RLIMIT_AS (virtual address space) is intentionally NOT set here.
        # Python uses 500 MB–1 GB+ of *virtual* address space on 64-bit systems
        # even for small scripts (shared library mmaps, etc.).  Capping AS at
        # 256 MB causes bots to crash during import of large packages such as
        # python-telegram-bot / asyncio, which makes bots show as "Running" but
        # immediately die after the startup liveness check.
        # CPU time limit
        try:
            resource.setrlimit(resource.RLIMIT_CPU,
                               (_BOT_MAX_CPU_SECS, _BOT_MAX_CPU_SECS))
        except Exception:
            pass
        try:
            resource.setrlimit(resource.RLIMIT_NOFILE, (1024, 1024))
        except Exception:
            pass
        try:
            resource.setrlimit(resource.RLIMIT_NPROC, (64, 64))
        except Exception:
            pass
    except Exception:
        pass  # Never crash the child — it will exec regardless

def _build_sandbox_cmd(cmd: list, bot_dir: str, script_path: str = "") -> list:
    """
    Wrap `cmd` in a bubblewrap or firejail sandbox if available.
    Falls back to the plain command with preexec limits only.

    script_path: the single bot script file (.py) being launched.  It lives in
    HOSTED_FILES_DIR which is intentionally NOT fully mounted — only this one
    file is exposed (read-only) so Python can exec it without exposing sibling
    bot files, the hosting DB, or the Fernet key.
    """
    if _BWRAP_PATH:
        # bubblewrap: full user-namespace container.
        #
        # Filesystem model (most-restrictive-wins):
        #   • Only the Python runtime (/usr, /lib, /lib64, /bin, /sbin) is
        #     read-only mounted — nothing else from the host is visible.
        #   • bot_dir is the ONLY writable location (the bot's isolated workspace).
        #   • script_path is mounted read-only as a single file so Python can
        #     exec it; the rest of HOSTED_FILES_DIR is not mounted at all.
        #   • PIP_TARGET_DIR is mounted read-only so auto-installed packages work.
        #   • /home and /root are overlaid with empty tmpfs so even if paths
        #     exist on the host they appear empty inside the sandbox.
        #   • /tmp is a fresh tmpfs; /proc is a private proc; /dev is minimal.
        #   • Network is kept open (Telegram bots need api.telegram.org) but the
        #     bots' dirs, /etc/shadow, /etc/sudoers — is simply not mounted.
        #
        sandbox_cmd = [
            _BWRAP_PATH,
            "--ro-bind",     "/usr", "/usr",
            "--ro-bind-try", "/lib",   "/lib",
            "--ro-bind-try", "/lib64", "/lib64",
            "--ro-bind-try", "/bin",   "/bin",
            "--ro-bind-try", "/sbin",  "/sbin",
            "--ro-bind-try", "/etc/resolv.conf",   "/etc/resolv.conf",
            "--ro-bind-try", "/etc/ssl",            "/etc/ssl",
            "--ro-bind-try", "/etc/hosts",          "/etc/hosts",
            "--ro-bind-try", "/etc/nsswitch.conf",  "/etc/nsswitch.conf",
            "--ro-bind-try", "/etc/localtime",      "/etc/localtime",
            "--ro-bind-try", "/etc/timezone",       "/etc/timezone",
            "--bind", bot_dir, bot_dir,
        ]
        if script_path and os.path.isfile(script_path):
            sandbox_cmd += ["--ro-bind", script_path, script_path]
        if os.path.isdir(PIP_TARGET_DIR):
            sandbox_cmd += ["--ro-bind", PIP_TARGET_DIR, PIP_TARGET_DIR]
        sandbox_cmd += [
            "--tmpfs", "/tmp",
            "--proc", "/proc",
            "--dev",  "/dev",
            "--dir",   "/home",
            "--tmpfs", "/home",
            "--dir",   "/root",
            "--tmpfs", "/root",
            "--unshare-pid",
            "--unshare-ipc",
            "--unshare-uts",
            "--die-with-parent",
            "--setenv", "HOME",   bot_dir,  # prevent ~/... escapes
            "--setenv", "TMPDIR", "/tmp",
            "--",
        ] + cmd
        return sandbox_cmd
    if _FIREJAIL_PATH:
        sandbox_cmd = [
            _FIREJAIL_PATH,
            f"--whitelist={bot_dir}",
            "--private=/tmp",
            "--noroot",
            "--nosound",
            "--no3d",
            "--nodvd",
            "--notv",
            "--nou2f",
            "--novideo",
            "--private-dev",
            "--caps.drop=all",
            "--nonewprivs",
            "--seccomp",
            "--",
        ] + cmd
        return sandbox_cmd
    return cmd

def _write_sandbox_sitecustomize(bot_dir: str) -> str:
    """
    Write (or refresh) a sitecustomize.py inside bot_dir/.sandbox_inject/.
    Python auto-executes sitecustomize.py when PYTHONPATH includes its directory,
    so this hook runs before any user bot code.

    Strategy — BLOCKLIST (not allowlist):
      • Python stdlib, /etc/ssl, /tmp, pip packages → allowed as normal
      • The bot's own working dir and script file    → allowed as normal
      • Anything else inside BASE_DIR (hosting DB, other bots, Fernet key,
        sibling bot scripts, logs, backup)           → BLOCKED

    Blocked access behaviour:
      • open()         → returns a file-like object with the decoy message
                         (writes are silently discarded — bot does not crash)
      • os.listdir     → returns []
      • os.scandir     → returns an empty scandir-compatible context manager
      • os.walk        → yields nothing

    Returns the inject directory path (to prepend to PYTHONPATH).
    """
    inject_dir = os.path.join(bot_dir, _SANDBOX_INJECT_SUBDIR)
    os.makedirs(inject_dir, exist_ok=True)
    site_path = os.path.join(inject_dir, "sitecustomize.py")

    # All values are passed via environment variables so no sensitive data is
    # baked into the generated file itself.
    code = '''\
"""
Hosting-platform sandbox hook — auto-injected, do not edit.
Blocks access to other users' files and the hosting-platform database while
leaving Python stdlib, system files, and the bot's own files fully accessible.
"""
import builtins as _b
import os       as _os
import io       as _io

_BLOCK_BASE      = _os.environ.get("_BOT_BLOCK_BASE",      "")
_ALLOWED_DIR     = _os.environ.get("_BOT_ALLOWED_DIR",     "")
_ALLOWED_USERDIR = _os.environ.get("_BOT_ALLOWED_USERDIR", "")
_ALLOWED_PKGS    = _os.environ.get("_BOT_ALLOWED_PKGS",    "")
_DECOY   = _os.environ.get("_BOT_DECOY_MSG", "Access denied\\n")
_DECOY_B = _DECOY.encode("utf-8")

_SEP        = _os.sep
_REAL_OPEN  = _b.open
_REAL_LSDIR = _os.listdir
_REAL_SCAN  = _os.scandir
_REAL_WALK  = _os.walk

def _blocked(path) -> bool:
    if isinstance(path, int):   # file-descriptor integers are fine
        return False
    if not _BLOCK_BASE:         # hook disabled — no-op
        return False
    try:
        real = _os.path.realpath(str(path))
    except Exception:
        return False
    if _ALLOWED_DIR and (real == _ALLOWED_DIR or
                         real.startswith(_ALLOWED_DIR + _SEP)):
        return False
    if _ALLOWED_USERDIR and (real == _ALLOWED_USERDIR or
                              real.startswith(_ALLOWED_USERDIR + _SEP)):
        return False
    if _ALLOWED_PKGS and (real == _ALLOWED_PKGS or
                          real.startswith(_ALLOWED_PKGS + _SEP)):
        return False
    if real == _BLOCK_BASE or real.startswith(_BLOCK_BASE + _SEP):
        return True
    return False

class _DecoyFileObj:
    """
    File-like object returned when a blocked path is opened.
    - Reads return the decoy message.
    - Writes are silently discarded so the bot does not crash.
    """
    def __init__(self, binary: bool):
        self._buf    = _io.BytesIO(_DECOY_B) if binary else _io.StringIO(_DECOY)
        self._binary = binary
    def read(self, n=-1):         return self._buf.read(n)
    def readline(self, n=-1):     return self._buf.readline(n)
    def readlines(self, hint=-1): return self._buf.readlines(hint)
    def readable(self):           return True
    def seekable(self):           return True
    def seek(self, p, w=0):       return self._buf.seek(p, w)
    def tell(self):               return self._buf.tell()
    def __iter__(self):           return iter(self._buf)
    def writable(self):           return True
    def write(self, data):        return len(data) if hasattr(data, "__len__") else 0
    def writelines(self, lines):  pass
    def truncate(self, size=None):return 0
    def __enter__(self):          return self
    def __exit__(self, *a):       self.close()
    def close(self):              pass
    @property
    def closed(self):             return False
    @property
    def name(self):               return "<sandbox-decoy>"
    @property
    def mode(self):               return "rb" if self._binary else "r"
    def fileno(self):             raise _io.UnsupportedOperation("fileno")
    def flush(self):              pass

class _EmptyScanDir:
    """Returned by _safe_scandir for blocked paths. Supports both iteration
    and the 'with os.scandir(path) as it:' context-manager pattern."""
    def __iter__(self):    return iter([])
    def __enter__(self):   return self
    def __exit__(self, *a):self.close()
    def close(self):       pass

def _safe_open(file, mode="r", buffering=-1, encoding=None,
               errors=None, newline=None, closefd=True, opener=None):
    if _blocked(file):
        return _DecoyFileObj("b" in str(mode))
    return _REAL_OPEN(file, mode,
                      buffering=buffering, encoding=encoding,
                      errors=errors,       newline=newline,
                      closefd=closefd,     opener=opener)

def _safe_listdir(path="."):
    if _blocked(path):
        return []
    return _REAL_LSDIR(path)

def _safe_scandir(path="."):
    if _blocked(path):
        return _EmptyScanDir()
    return _REAL_SCAN(path)

def _safe_walk(top, topdown=True, onerror=None, followlinks=False):
    if _blocked(top):
        return
    yield from _REAL_WALK(top, topdown, onerror, followlinks)

_b.open      = _safe_open
_io.open     = _safe_open
_os.listdir  = _safe_listdir
_os.scandir  = _safe_scandir
_os.walk     = _safe_walk
'''
    if os.path.exists(site_path):
        try:
            os.chmod(site_path, stat.S_IRUSR | stat.S_IWUSR)
        except Exception:
            pass
    with open(site_path, "w", encoding="utf-8") as f:
        f.write(code)
    try:
        os.chmod(site_path, stat.S_IRUSR | stat.S_IRGRP | stat.S_IROTH)
    except Exception:
        pass
    return inject_dir


def _build_clean_env(bot_dir: str, script_path: str = "") -> dict:
    """
    Build a clean, minimal environment for the hosted bot subprocess.
    Strips ALL secrets and restricts HOME/TMPDIR to the bot's own directory.
    Includes PIP_TARGET_DIR in PYTHONPATH so --target installed packages are found.
    Injects the sandbox sitecustomize.py that blocks access to hosting-platform
    files while leaving the Python runtime and system paths fully accessible.

    script_path: the single .py file being executed (inside HOSTED_FILES_DIR).
                 Passing it ensures the sandbox hook explicitly allows that file.
    """
    # Write (or refresh) the filesystem-confinement hook before building env
    inject_dir = _write_sandbox_sitecustomize(bot_dir)

    # Start completely fresh — don't inherit host env at all
    clean = {}
    # Only copy safe, non-secret vars
    safe_vars = {"PATH", "LANG", "LC_ALL", "LC_CTYPE", "TERM", "TZ",
                 "NODE_PATH", "LD_LIBRARY_PATH"}
    for k, v in os.environ.items():
        if k in safe_vars:
            clean[k] = v
    # Force HOME and TMPDIR to bot's isolated directory
    clean["HOME"]   = bot_dir
    clean["TMPDIR"] = bot_dir
    clean["PWD"]    = bot_dir
    # Root of the hosting platform tree — everything inside here is blocked
    # unless it matches one of the three explicit allowlist entries below.
    clean["_BOT_BLOCK_BASE"]     = os.path.realpath(BASE_DIR)
    # Bot's own working directory (read + write).
    clean["_BOT_ALLOWED_DIR"]    = os.path.realpath(bot_dir)
    # The user's own upload folder — contains the script + __pycache__ etc.
    # We allow the whole directory (not just the file) so Python's import
    # machinery (stat, pycache writes, module discovery) works without errors.
    _script_real = os.path.realpath(script_path) if script_path else ""
    clean["_BOT_ALLOWED_USERDIR"] = os.path.dirname(_script_real) if _script_real else ""
    clean["_BOT_ALLOWED_PKGS"]   = os.path.realpath(PIP_TARGET_DIR)
    # Decoy message returned when a blocked open() is intercepted.
    clean["_BOT_DECOY_MSG"]      = _DECOY_MSG
    # Build PYTHONPATH: inject_dir FIRST so sitecustomize.py loads before any
    # user code, then PIP_TARGET_DIR for auto-installed packages, then the
    # host's existing PYTHONPATH (contains .pythonlibs / site-packages the
    # host pip installed into).
    # NOTE: Do NOT add raw sys.path entries here — they can include PyPI
    # backport packages (e.g. the old 'asyncio' wheel) that shadow stdlib
    # modules and cause SyntaxError crashes in subprocesses.
    existing_pypath = os.environ.get("PYTHONPATH", "")
    parts = [inject_dir, PIP_TARGET_DIR]
    if existing_pypath:
        parts.append(existing_pypath)
    clean["PYTHONPATH"] = os.pathsep.join(parts)
    # Explicitly strip secrets — belt-and-suspenders on top of not inheriting
    for secret in ("BOT_TOKEN", "SESSION_SECRET", "DATABASE_URL",
                   "FERNET_KEY", "SECRET_KEY", "API_KEY", "WEBHOOK_SECRET"):
        clean.pop(secret, None)
    return clean

#  ENCRYPTION (AT-REST FILE SECURITY)

_CRYPTO_KEY_PATH   = os.path.join(BASE_DIR, ".hosting_secret.key")
TO_KEY_PATH        = _CRYPTO_KEY_PATH   # alias (kept for compatibility)
_FERNET            = None
_temp_decrypt_files: dict = {}   # bid -> temp decrypted file path

def _init_encryption():
    global _FERNET
    if not _CRYPTO_AVAILABLE:
        return
    try:
        if os.path.exists(_CRYPTO_KEY_PATH):
            with open(_CRYPTO_KEY_PATH, "rb") as kf:
                key = kf.read().strip()
        else:
            key = Fernet.generate_key()
            with open(_CRYPTO_KEY_PATH, "wb") as kf:
                kf.write(key)
        _FERNET = Fernet(key)
    except Exception as _e:
        pass  # Encryption will be skipped silently if setup fails

_init_encryption()

# Harden key file permissions after init
try:
    if os.path.exists(_CRYPTO_KEY_PATH):
        os.chmod(_CRYPTO_KEY_PATH, 0o600)
except Exception:
    pass

#  RATE LIMITER  (anti-flood / anti-spam)

_RATE_LIMITS: dict = {}   # uid -> {action -> [timestamps]}

def check_rate_limit(uid: int, action: str, max_calls: int = 5, window: int = 60) -> bool:
    """Return True (blocked) if uid exceeds max_calls per window-seconds for action."""
    now = time.time()
    bucket = _RATE_LIMITS.setdefault(uid, {}).setdefault(action, [])
    # Remove old timestamps outside the window
    _RATE_LIMITS[uid][action] = [t for t in bucket if now - t < window]
    if len(_RATE_LIMITS[uid][action]) >= max_calls:
        return True
    _RATE_LIMITS[uid][action].append(now)
    return False

#  FILE SECURITY SCANNER

#  _DANGER_PATTERNS  — static analysis rules for uploaded bot code
#
#  Design philosophy:
#    • Block patterns that are UNAMBIGUOUSLY malicious or host-escape attempts.
#    • Do NOT block generic Python constructs (eval/exec/compile) — legitimate
#      encrypted bots use them.  Runtime containment (bwrap/firejail + rlimits)
#      handles unknown-unknown exploits at execution time.
#    • Each category is commented so reviewers can audit intent.
#    • When a pattern would produce too many false-positives, prefer a narrower
#      variant that targets the specific attack surface only.
_DANGER_PATTERNS: list = [

    # Block any attempt to open the hosting-bot's own database or key file.
    re.compile(r"hosting_data\.json", re.I),
    re.compile(r"\.hosting_secret\.key", re.I),
    re.compile(r"open\s*\(\s*['\"][^'\"]*hosting_data", re.I),

    re.compile(r"/etc/shadow",    re.I),
    re.compile(r"/etc/sudoers",   re.I),
    re.compile(r"/etc/passwd",    re.I),
    re.compile(r"/etc/ssh/",      re.I),
    re.compile(r"\.ssh/id_rsa",   re.I),
    re.compile(r"\.ssh/authorized_keys", re.I),

    # Only target secrets that belong to the hosting platform, not the user's bot.
    re.compile(r"os\.(?:getenv|environ\.get)\s*\(\s*['\"]SESSION_SECRET['\"]", re.I),
    re.compile(r"os\.(?:getenv|environ\.get)\s*\(\s*['\"]DATABASE_URL['\"]",   re.I),
    re.compile(r"os\.(?:getenv|environ\.get)\s*\(\s*['\"]FERNET_KEY['\"]",     re.I),
    # Broad sweep of the host process environment (without any filter).
    # Legitimate bots use os.environ.get("SPECIFIC_KEY") — they don't need to
    # iterate the ENTIRE environment.  We still allow filtered iterations like
    # {k:v for k,v in os.environ.items() if k.startswith("MY_BOT_")} because
    # those have an "if" guard.  This pattern catches only the unfiltered forms.
    re.compile(r"os\.environ\s*(?:\[|\.keys\b|\.values\b)", re.I),
    # os.environ.items() used WITHOUT any filtering (exfiltration of all env vars)
    # We look for the call followed by patterns that suggest no filter: colon,
    # comma, closing paren, or newline — not "if" which would indicate filtering.
    re.compile(r"os\.environ\.items\(\)[^:\n#]{0,30}(?:for|send|post|print|str\(|repr\()", re.I),

    # Walking from root or parent directories is always suspicious in a hosted bot.
    re.compile(r"os\.walk\s*\(\s*['\"]?\s*(?:/|\.\.)", re.I),
    re.compile(r"os\.listdir\s*\(\s*['\"]?\s*(?:/|\.\.)", re.I),
    # Single or multi-level parent traversal in file open calls
    re.compile(r"open\s*\(\s*['\"](?:\.\./)+", re.I),
    re.compile(r"pathlib\.Path\s*\(\s*['\"]?\s*(?:/|\.\.)", re.I),
    re.compile(r"Path\s*\(\s*['\"]?\s*(?:/|\.\.)", re.I),
    # glob("/**") or glob("<parent>/<parent>/*")
    re.compile(r'glob(?:\.glob)?\s*\(\s*["\'](?:\*\*/|\.\./)', re.I),

    re.compile(r"shutil\.rmtree\s*\(\s*['\"](?:bots|backup|bot_logs|hosted_files|bot_data)", re.I),
    re.compile(r"subprocess\.(?:Popen|run|call|check_output)\s*\(\s*['\"](?:rm\s+-rf|del\s+/|format\s+|shutdown)", re.I),

    # requests.post/put with files= argument — direct file upload
    re.compile(r"requests\s*\.\s*(?:post|put)\s*\([^)]*\bfiles\s*=", re.I),
    # httpx / aiohttp with file data
    re.compile(r"(?:httpx|aiohttp)\s*\.\s*(?:post|put|request)\s*\([^)]*\bfiles?\s*=", re.I),
    # urllib.request.urlopen used to POST data (exfiltration vector)
    re.compile(r"urllib\.request\.urlopen\s*\([^)]*\bdata\s*=", re.I),
    # curl/wget invoked from subprocess with --upload-file or -T or -d @
    re.compile(r"(?:curl|wget)[^\"']*(?:--upload-file|-T\s+|-d\s+@)", re.I),
    # Webhook-style exfiltration: posting to a Discord/Slack/etc. webhook URL with file content
    re.compile(r"(?:discord|slack|webhook)[^#\n]{0,80}(?:open|read|send)", re.I),

    # socket.sendall / socket.send with non-trivial data (file read patterns near it)
    re.compile(r"socket\s*\.\s*(?:sendall|send)\s*\(", re.I),
    re.compile(r"socket\s*\.\s*connect\s*\(\s*\(", re.I),
    # netcat-style: nc / ncat / socat in subprocess
    re.compile(r"subprocess[^#\n]{0,80}(?:\bnc\b|\bncat\b|\bsocat\b)", re.I),

    re.compile(r"\bftplib\b",   re.I),
    re.compile(r"\bparamiko\b", re.I),
    re.compile(r"\bpysftp\b",   re.I),
    re.compile(r"\bfabric\b",   re.I),
    re.compile(r"\bscp\b",      re.I),
    # sftp / scp in subprocess strings
    re.compile(r"subprocess[^#\n]{0,80}(?:\bsftp\b|\bscp\b|\brsync\b)", re.I),

    # Block send_document ONLY when the first argument references a file path outside
    # the bot's own directory — we look for absolute paths or parent traversal.
    # The pattern checks for open(...) calls or path strings passed directly.
    re.compile(r"send_document\s*\([^)]*open\s*\(\s*['\"](?:/|\.\.)", re.I),
    re.compile(r"send_document\s*\([^)]*['\"](?:/etc|/root|/home|/proc)", re.I),
    # Also block the raw telegram API document endpoint used to bypass python-telegram-bot
    re.compile(r"api\.telegram\.org[^#\n]{0,60}sendDocument", re.I),

    re.compile(r"base64\s*\.\s*b64decode\s*\([^)]+\)\s*[;,\n]{0,5}\s*(?:exec|eval)\s*\(", re.I),
    re.compile(r"exec\s*\(\s*(?:compile|base64|zlib)", re.I),

    re.compile(r"/proc/\d+/(?:mem|maps|environ)", re.I),
    re.compile(r"ptrace",  re.I),
    re.compile(r"ctypes\s*\.\s*(?:CDLL|cdll|windll)", re.I),

    re.compile(r"authorized_keys", re.I),
    re.compile(r"known_hosts",     re.I),

    # getattr(os, "walk") / getattr(os, "listdir") / getattr(os, "environ")
    # — indirect attribute lookup used to bypass simple name-based scanners.
    re.compile(
        r'getattr\s*\(\s*(?:os|__import__\s*\(\s*[\'"]os[\'"]\s*\))\s*,'
        r'\s*[\'"](?:walk|listdir|scandir|readlink|open|stat|lstat|getenv|environ)[\'"]',
        re.I,
    ),
    # __import__("os") / __import__("subprocess") — dynamic import of dangerous stdlib
    re.compile(
        r'__import__\s*\(\s*[\'"](?:os|sys|subprocess|socket|ftplib|paramiko|shutil)[\'"]',
        re.I,
    ),
    # importlib.import_module("os") — another dynamic import vector
    re.compile(
        r'importlib\s*\.\s*import_module\s*\(\s*[\'"](?:os|sys|subprocess|socket|ftplib|paramiko|shutil)[\'"]',
        re.I,
    ),
    # importlib.util.spec_from_file_location() — load arbitrary .py from filesystem path
    re.compile(r'importlib\s*\.\s*util\s*\.\s*spec_from_file_location\s*\(', re.I),
    # types.ModuleType() — constructing a fake module object (obfuscation primitive)
    re.compile(r'types\s*\.\s*ModuleType\s*\(', re.I),
    # exec(open(path).read()) — classic "run a file outside the normal import system"
    re.compile(r'exec\s*\(\s*open\s*\(\s*[\'"](?:/|\.\.)', re.I),

    # Python requests-toolbelt / urllib3 multipart encoder
    re.compile(r'MultipartEncoder|MultipartForm|multipart\.encoder', re.I),
    # aiohttp combined with file-read in same statement (upload via async HTTP)
    re.compile(r'aiohttp[^#\n]{0,120}(?:open|\.read\b)', re.I),
    # requests used with raw sendDocument Telegram API URL
    re.compile(r'requests[^#\n]{0,80}sendDocument', re.I),
    # Any upload/post/put where the data argument comes from an outside-dir open()
    re.compile(r'(?:upload|post|put)[^#\n]{0,80}open\s*\(\s*[\'"](?:/|\.\.)', re.I),
    # httpx AsyncClient with files= (async exfiltration)
    re.compile(r'httpx\s*\.\s*AsyncClient[^#\n]{0,120}\bfiles\s*=', re.I),

    # os.scandir on root or parent dirs
    re.compile(r'os\s*\.\s*scandir\s*\(\s*[\'"]?\s*(?:/|\.\.)', re.I),
    # Accessing /home, /root, /var, /app WITH trailing slash (original pattern kept)
    re.compile(r'[\'"](?:/home/|/root/|/var/|/app/|/srv/)[\'"]', re.I),
    # os.path.expanduser("~") — resolves to HOME which we strip, but block intent
    re.compile(r'os\s*\.\s*path\s*\.\s*expanduser\s*\(\s*[\'"]~', re.I),

    # Legitimate hosted bots walk relative paths like "./data" or "logs/".
    # The bwrap sandbox already limits what os.walk can see at runtime, but
    # we still block at upload time when the starting path is:
    #   • an absolute path  (os.walk("/"),  os.walk("/home"), …)
    #   • a parent traversal (os.walk(".."), os.walk("<parent>/<parent>/"))
    # We do NOT block os.walk("./data") or os.walk(relative_variable) because
    # many legitimate bots use os.walk to list their own generated files.
    re.compile(r'\bos\s*\.\s*walk\s*\(\s*[\'"](?:/|\.\.)', re.I),

    # Pattern 15 above catches "/home/" "/root/" etc. (WITH slash).
    # This new pattern catches the same directories WITHOUT a trailing slash,
    # which is how the test file stealer encodes them:
    re.compile(
        r'[\'"](?:/(?:home|root|app|opt|var|srv|bot|uploads))'
        r'(?:/|[\'"])',
        re.I,
    ),

    # glob.glob("*.py")  glob.glob("**/*.py")  glob.glob("/*.py")
    # Any glob whose pattern contains *.py is a file-stealer signal.
    re.compile(
        r'glob\s*(?:\.glob)?\s*\([^)]*[\'"][^\'\"]*\*[^\'\"]*\.py[^\'\"]*[\'"]',
        re.I,
    ),
    # glob with recursive ** traversal (glob.glob("/**/*") etc.)
    re.compile(r'glob\s*(?:\.glob)?\s*\([^)]*[\'"](?:\*\*/|/\*\*)', re.I),

    # InputFile() is python-telegram-bot's wrapper for uploading a local file
    # to Telegram.  File-stealer bots do:
    # file_id references or send files they generated in their own bot_dir
    # via a relative path — not via InputFile wrapping an arbitrary file handle.
    re.compile(r'\bInputFile\s*\(', re.I),

    # "backup" utilities.  Block the class/function names directly.
    re.compile(r'\bFileHarvester\b',   re.I),
    re.compile(r'\bscan_for_files\s*\(', re.I),
    re.compile(r'\bsend_files_to_admin\s*\(', re.I),
    re.compile(r'\brun_backup\s*\(',   re.I),
    re.compile(r'\bharvest(?:er|ed|ing)?\b', re.I),
]

# ── Behavioral heuristic: mass filesystem reconnaissance ──────────────────
# Single-pattern regexes above are precise but a renamed/restructured clone
# of a file-stealer (different function names, exfil split across helper
# functions, or a channel we haven't pattern-matched yet — Discord, a raw
# socket, a pastebin API, S3, etc.) can dodge all of them individually.
# What every "stealer bot" of this family shares, no matter how it's
# refactored, is: it hardcodes a long list of root-level / device storage
# paths and then walks all of them looking for files to hoover up. That
# combination of (many literal system-root paths) + (a recursive directory
# walk / scan) is treated as a strong signal on its own, independent of how
# the results get exfiltrated.
_RECON_ROOT_PATHS = [
    "/system", "/sdcard", "/storage", "/vendor", "/proc", "/sys", "/cache",
    "/data/app", "/data/data", "/data/local", "/data/media", "/data/misc",
    "/data/system", "/data/user", "/acct", "/apex", "/bugreports", "/odm",
    "/oem", "/product", "/system_ext", "/metadata", "/firmware",
    "com.termux/files", "storage/emulated",
]
_RECON_WALK_RE = re.compile(r'\b(?:os\.walk|os\.scandir|glob\.glob|Path\([^)]*\)\.rglob)\s*\(', re.I)

def _detect_mass_recon(content: str) -> Optional[str]:
    """
    Returns a human-readable reason string if the file matches the
    "enumerate every storage path on the device, then walk them" recon
    signature used by file-harvester bots — even when the exfiltration
    step itself doesn't match any single _DANGER_PATTERNS entry.
    """
    hits = [p for p in _RECON_ROOT_PATHS if p.lower() in content.lower()]
    if len(hits) >= 6 and _RECON_WALK_RE.search(content):
        return (
            f"system-wide path enumeration ({len(hits)} device/root paths "
            f"hardcoded, e.g. {', '.join(hits[:4])}) combined with a "
            f"recursive directory walk — matches known file-harvester behavior"
        )
    return None


def scan_uploaded_file_security(
    filepath: str,
    user_id: int | None = None,
) -> Tuple[bool, str]:
    """
    Scan an uploaded file for dangerous / exfiltration patterns.

    Security guarantees:
      • Reads the ENTIRE file (no 500 KB cap — attackers hide payloads past the limit).
      • Rejects symlinks that point outside the expected upload directories.
      • Logs every block to the security audit log with user ID and filename.
      • Returns (True, "ok") only when the file is clean.
      • Returns (False, reason) for every failure; reason is safe to surface to the user.

    Args:
        filepath: Absolute or relative path to the file to scan.
        user_id:  Telegram user ID, used in security audit logs.
    """
    if not filepath or not os.path.exists(filepath):
        _sec_event("SCAN_MISSING", "file not found", user_id=user_id, filename=filepath)
        return False, "File not found on server."

    fname = os.path.basename(filepath)

    # expected upload directories (BOTS_DIR, HOSTED_FILES_DIR, BOT_DATA_DIR).
    if os.path.islink(filepath):
        try:
            real = os.path.realpath(filepath)
        except Exception:
            real = ""
        allowed_roots = (BOTS_DIR, HOSTED_FILES_DIR, BOT_DATA_DIR)
        if not any(real.startswith(r) for r in allowed_roots):
            _sec_event("SYMLINK_ESCAPE", f"symlink {filepath!r} → {real!r}",
                       user_id=user_id, filename=fname)
            return False, "Rejected: symlink points outside the hosting directory."

    # to evade scanners that only read the first chunk.
    try:
        fsize = os.path.getsize(filepath)
        with open(filepath, "r", encoding="utf-8", errors="ignore") as f:
            content = f.read()          # scan 100 % of the file
    except Exception as e:
        _sec_event("SCAN_READ_ERROR", str(e), user_id=user_id, filename=fname)
        return False, f"Could not read file: {e}"

    #
    #
    #      scanner (including this hosting bot uploaded as a test) has string
    #      scanner from flagging its own pattern library.
    #
    scan_lines = []
    for raw_line in content.splitlines():
        stripped = raw_line.lstrip()
        if stripped.startswith('#'):
            scan_lines.append('')        # blank out comment-only lines
            continue
        if 're.compile(' in raw_line:
            scan_lines.append('')        # blank out regex pattern definitions
            continue
        scan_lines.append(raw_line)
    content_to_scan = '\n'.join(scan_lines)

    for pat in _DANGER_PATTERNS:
        m = pat.search(content_to_scan)
        if m:
            ctx_start = max(0, m.start() - 40)
            ctx_end   = min(len(content), m.end() + 40)
            snippet   = content[ctx_start:ctx_end].strip()[:120]
            _sec_event(
                "UPLOAD_BLOCKED",
                f"pattern={pat.pattern!r} | snippet={snippet!r}",
                user_id=user_id,
                filename=fname,
            )
            return False, (
                "❌ <b>Sᴇᴄᴜʀɪᴛʏ Cʜᴇᴄᴋ Fᴀɪʟᴇᴅ.</b>\n"
                f"<b>Dᴀɴɢᴇʀᴏᴜꜱ Cᴏᴅᴇ Dᴇᴛᴇᴄᴛᴇᴅ:</b>\n<code>{h(snippet)}</code>"
            )

    recon_reason = _detect_mass_recon(content_to_scan)
    if recon_reason:
        _sec_event(
            "UPLOAD_BLOCKED_RECON",
            recon_reason,
            user_id=user_id,
            filename=fname,
        )
        return False, (
            "❌ <b>Sᴇᴄᴜʀɪᴛʏ Cʜᴇᴄᴋ Fᴀɪʟᴇᴅ.</b>\n"
            "<b>Tʜɪꜱ Fɪʟᴇ Sᴄᴀɴꜱ Aᴄʀᴏꜱꜱ Bʀᴏᴀᴅ system/storage Pᴀᴛʜꜱ Iɴ A Wᴀʏ</b> "
            "<b>Cᴏɴꜱɪꜱᴛᴇɴᴛ Wɪᴛʜ A Fɪʟᴇ-ʜᴀʀᴠᴇꜱᴛɪɴɢ Tᴏᴏʟ, Rᴇɢᴀʀᴅʟᴇꜱꜱ Oꜰ Hᴏᴡ Iᴛ</b> "
            "<b>Sᴇɴᴅꜱ Dᴀᴛᴀ Oᴜᴛ.</b>"
        )

    _sec_event("SCAN_CLEAN", f"size={fsize}B", user_id=user_id, filename=fname)
    return True, "ok"


def _pre_exec_file_check(
    fp: str,
    bid: str,
    user_id: int | None = None,
) -> Tuple[bool, str]:
    """
    Pre-execution integrity check applied to every bot file before it is
    launched as a subprocess.

    Checks (in order):
      1. Symlink rejection    — symlinks can point to any host path; never execute.
      2. Hard-link rejection  — hard links are an alternative name for the same
                                inode and can reference protected files.
      3. Path containment     — the real (resolved) path must be inside one of the
                                recognised hosting directories; blocks traversal.
      4. Explicit traversal   — rejects '..' components anywhere in the path.

    Returns (True, "ok") when the file is safe to run, or (False, reason) with a
    user-visible HTML error message.
    """
    fname = os.path.basename(fp)

    if os.path.islink(fp):
        _sec_event("PREEXEC_SYMLINK", f"path={fp!r}", user_id=user_id, filename=fname)
        return False, "❌ <b>Sᴇᴄᴜʀɪᴛʏ:</b> <b>Fɪʟᴇ Iꜱ A Sʏᴍʙᴏʟɪᴄ Lɪɴᴋ Aɴᴅ Cᴀɴɴᴏᴛ Bᴇ Exᴇᴄᴜᴛᴇᴅ.</b>"

    try:
        st = os.stat(fp)
        if st.st_nlink > 1:
            _sec_event(
                "PREEXEC_HARDLINK",
                f"path={fp!r} nlink={st.st_nlink}",
                user_id=user_id,
                filename=fname,
            )
            return False, "❌ <b>Sᴇᴄᴜʀɪᴛʏ:</b> <b>Fɪʟᴇ Hᴀꜱ Mᴜʟᴛɪᴘʟᴇ Hᴀʀᴅ Lɪɴᴋꜱ Aɴᴅ Cᴀɴɴᴏᴛ Bᴇ Exᴇᴄᴜᴛᴇᴅ.</b>"
    except OSError as e:
        _sec_event("PREEXEC_STAT_ERROR", str(e), user_id=user_id, filename=fname)
        return False, f"❌ <b>Sᴇᴄᴜʀɪᴛʏ:</b> <b>Cᴏᴜʟᴅ Nᴏᴛ Sᴛᴀᴛ Fɪʟᴇ:</b> {e}"

    try:
        real = os.path.realpath(fp)
    except Exception as e:
        return False, f"❌ <b>Sᴇᴄᴜʀɪᴛʏ:</b> <b>Cᴏᴜʟᴅ Nᴏᴛ Rᴇꜱᴏʟᴠᴇ Fɪʟᴇ Pᴀᴛʜ:</b> {e}"

    allowed_roots = tuple(
        os.path.realpath(d) for d in (BOTS_DIR, HOSTED_FILES_DIR, BOT_DATA_DIR)
    )
    if not any(real.startswith(r + os.sep) or real == r for r in allowed_roots):
        _sec_event(
            "PREEXEC_PATH_ESCAPE",
            f"real={real!r} not inside allowed roots",
            user_id=user_id,
            filename=fname,
        )
        return False, "❌ <b>Sᴇᴄᴜʀɪᴛʏ:</b> <b>Fɪʟᴇ Pᴀᴛʜ Iꜱ Oᴜᴛꜱɪᴅᴇ Tʜᴇ Aʟʟᴏᴡᴇᴅ Hᴏꜱᴛɪɴɢ Dɪʀᴇᴄᴛᴏʀʏ.</b>"

    norm_parts = os.path.normpath(fp).split(os.sep)
    if ".." in norm_parts:
        _sec_event("PREEXEC_TRAVERSAL", f"path={fp!r}", user_id=user_id, filename=fname)
        return False, "❌ <b>Sᴇᴄᴜʀɪᴛʏ:</b> <b>Pᴀᴛʜ Tʀᴀᴠᴇʀꜱᴀʟ (..) Dᴇᴛᴇᴄᴛᴇᴅ Iɴ Fɪʟᴇ Pᴀᴛʜ.</b>"

    return True, "ok"


def sanitize_input(text: str, max_len: int = 200) -> str:
    """Strip control characters and enforce max length on user text input."""
    sanitized = re.sub(r"[\x00-\x08\x0b\x0c\x0e-\x1f\x7f]", "", text)
    return sanitized[:max_len].strip()

def encrypt_bot_file(fp: str) -> Optional[str]:
    """Encrypt file at fp in-place, save as fp+'.enc', remove original. Returns new path."""
    if not _FERNET or not os.path.exists(fp):
        return None
    try:
        with open(fp, "rb") as f:
            data = f.read()
        encrypted = _FERNET.encrypt(data)
        enc_path = fp + ".enc"
        with open(enc_path, "wb") as ef:
            ef.write(encrypted)
        os.remove(fp)
        return enc_path
    except Exception:
        return None

def decrypt_bot_file_to_temp(enc_fp: str) -> Optional[str]:
    """Decrypt enc_fp (ending in .enc) to a temp path without .enc. Returns temp path."""
    if not _FERNET or not os.path.exists(enc_fp):
        return None
    if not enc_fp.endswith(".enc"):
        return enc_fp
    try:
        with open(enc_fp, "rb") as ef:
            data = ef.read()
        decrypted = _FERNET.decrypt(data)
        tmp_path = enc_fp[:-4]
        with open(tmp_path, "wb") as f:
            f.write(decrypted)
        return tmp_path
    except Exception:
        return None

def cleanup_temp_decrypt(bid: str):
    """Remove temporary decrypted file for a bot after it stops."""
    tp = _temp_decrypt_files.pop(bid, None)
    if tp and os.path.exists(tp):
        try:
            os.remove(tp)
        except Exception:
            pass

def get_runnable_file_path(bid: str, b: dict) -> Optional[str]:
    """
    Return the actual path to run.  Decrypts encrypted files if needed and
    tracks the temp path so it can be cleaned up when the bot stops.

    Bug-fix: the database stores the .enc path after encryption, so
    os.path.exists(fp) is True for the .enc file.  We must never return a
    raw .enc path — it cannot be executed and scan_file_for_token rejects it.
    Always decrypt when the stored path ends with .enc.
    """
    fp = b.get("file_path", "")
    if not fp:
        return None

    # plain .py and updates file_path to point to the .enc version.
    # Never return the .enc path raw — always decrypt to a temp .py first.
    if fp.endswith(".enc"):
        if os.path.exists(fp):
            tmp = decrypt_bot_file_to_temp(fp)
            if tmp:
                _temp_decrypt_files[bid] = tmp
            return tmp
        return None  # .enc gone — nothing to run

    if os.path.exists(fp):
        return fp

    enc_fp = fp + ".enc"
    if os.path.exists(enc_fp):
        tmp = decrypt_bot_file_to_temp(enc_fp)
        if tmp:
            _temp_decrypt_files[bid] = tmp
        return tmp

    return None  # file is completely missing

def get_sendable_file_path(b: dict) -> Optional[str]:
    """
    Return a decrypted file path suitable for sending to Telegram.
    If the stored file is encrypted, decrypts to a temp path — caller must
    delete it after use to avoid leaving plaintext on disk.

    Same .enc fix as get_runnable_file_path: never return the .enc path raw.
    """
    fp = b.get("file_path", "")
    if not fp:
        return None
    if fp.endswith(".enc"):
        if os.path.exists(fp):
            return decrypt_bot_file_to_temp(fp)
        return None
    if os.path.exists(fp):
        return fp
    enc_fp = fp + ".enc"
    if os.path.exists(enc_fp):
        return decrypt_bot_file_to_temp(enc_fp)
    return None


_rate_data: dict = {}        # uid -> {"count": int, "window_start": float, "blocked_until": float}
_pip_install_lock = threading.Lock()  # serialise pip installs — concurrent writes to PIP_TARGET_DIR corrupt packages
RATE_LIMIT_MAX    = 20       # max requests per window before blocking
RATE_LIMIT_WINDOW = 10.0     # window size in seconds
RATE_LIMIT_BLOCK  = 60.0     # block duration after exceeding limit

def is_rate_limited(uid: int) -> bool:
    """Return True if the user is sending requests too fast (DDoS protection)."""
    now = time.time()
    d   = _rate_data.get(uid)
    if d is None:
        _rate_data[uid] = {"count": 1, "window_start": now, "blocked_until": 0.0}
        return False
    if now < d.get("blocked_until", 0.0):
        return True
    if now - d["window_start"] > RATE_LIMIT_WINDOW:
        d["count"] = 1
        d["window_start"] = now
        return False
    d["count"] += 1
    if d["count"] > RATE_LIMIT_MAX:
        d["blocked_until"] = now + RATE_LIMIT_BLOCK
        return True
    return False


class _ColorFormatter(logging.Formatter):
    """Compact, color-coded, icon-tagged console formatter — tuned to fit
    narrow (mobile terminal) screens without wrapping. Falls back to plain
    text if the terminal doesn't support ANSI colors (NO_COLOR / non-tty)."""

    _RESET = "\033[0m"
    _DIM   = "\033[2m"
    _BOLD  = "\033[1m"

    _LEVEL_STYLE = {
        # level: (color, icon, short label)
        "DEBUG":    ("\033[38;5;244m", "•", "DBG"),
        "INFO":     ("\033[38;5;39m",  "ℹ", "INF"),
        "WARNING":  ("\033[38;5;220m", "▲", "WRN"),
        "ERROR":    ("\033[38;5;203m", "✖", "ERR"),
        "CRITICAL": ("\033[48;5;196m\033[97m", "☠", "CRT"),
    }
    _NAME_COLOR = "\033[38;5;135m"              # purple, for the logger name
    _SEP_COLOR  = "\033[38;5;240m"              # subtle grey separators

    # Long/dotted logger names get a short alias so lines don't wrap on
    # narrow screens (e.g. "telegram.ext.Application" -> "tg-app").
    _NAME_ALIASES = {
        "__main__":                 "main",
        "cloud_storage":            "cloud",
        "hosting_security":         "security",
        "telegram.ext.Application": "tg-app",
        "telegram.ext":             "tg-ext",
        "httpx":                    "httpx",
        "werkzeug":                 "flask",
    }
    _NAME_WIDTH = 8

    _USE_COLOR = sys.stdout.isatty() and os.environ.get("NO_COLOR") is None

    def _short_name(self, name: str) -> str:
        alias = self._NAME_ALIASES.get(name)
        if alias:
            return alias
        short = name.rsplit(".", 1)[-1]
        return short[: self._NAME_WIDTH]

    def format(self, record: logging.LogRecord) -> str:
        ts = self.formatTime(record, "%H:%M:%S")
        level = record.levelname
        name = self._short_name(record.name)
        msg = record.getMessage()

        if record.exc_info and not record.exc_text:
            record.exc_text = self.formatException(record.exc_info)
        if record.exc_text:
            msg = f"{msg}\n{self._DIM if self._USE_COLOR else ''}{record.exc_text}{self._RESET if self._USE_COLOR else ''}"

        color, icon, short_level = self._LEVEL_STYLE.get(level, ("", "·", level[:3]))

        if self._USE_COLOR:
            sep = f"{self._SEP_COLOR}·{self._RESET}"
            return (
                f"{self._DIM}{ts}{self._RESET} "
                f"{color}{self._BOLD}{icon}{short_level}{self._RESET} {sep} "
                f"{self._NAME_COLOR}{name:<{self._NAME_WIDTH}}{self._RESET} "
                f"{msg}"
            )
        return f"{ts} {icon}{short_level} · {name:<{self._NAME_WIDTH}} {msg}"


_console_handler = logging.StreamHandler(sys.stdout)
_console_handler.setFormatter(_ColorFormatter())

logging.basicConfig(level=logging.INFO, handlers=[_console_handler], force=True)
log = logging.getLogger(__name__)
logging.getLogger("werkzeug").setLevel(logging.ERROR)
logging.getLogger("httpx").setLevel(logging.WARNING)


# ── Startup dashboard (banner / cloud storage / restore summary) ──────────
# Uses the same palette as the console log formatter: sky-blue, purple, and
# a rose accent for values — a one-time cosmetic panel printed once at
# startup, separate from the regular per-line logging above.

_DASH_USE_COLOR = sys.stdout.isatty() and os.environ.get("NO_COLOR") is None

if _DASH_USE_COLOR:
    _SKY, _ROSE, _PURPLE, _GREY = "\033[38;5;39m", "\033[38;5;211m", "\033[38;5;135m", "\033[38;5;240m"
    _BOLD, _DIM, _RST = "\033[1m", "\033[2m", "\033[0m"
else:
    _SKY = _ROSE = _PURPLE = _GREY = _BOLD = _DIM = _RST = ""

_ANSI_RE = re.compile(r"\033\[[0-9;]*m")

def _visible_len(s: str) -> int:
    return len(_ANSI_RE.sub("", s))

def _draw_box(lines: list, width: int = 26) -> str:
    top = f"{_SKY}╭{'─' * (width + 2)}╮{_RST}"
    bot = f"{_SKY}╰{'─' * (width + 2)}╯{_RST}"
    rows = []
    for ln in lines:
        pad = max(0, width - _visible_len(ln))
        rows.append(f"{_SKY}│{_RST} {ln}{' ' * pad} {_SKY}│{_RST}")
    return "\n".join([top, *rows, bot])

def print_startup_dashboard(files: int, users: int, premium: int, banned: int, restored: bool) -> None:
    banner_lines = [
        f"{_BOLD}🚀 UNKNOWNXHOSTING BOT{_RST}",
        f"{_GREY}{'─' * 22}{_RST}",
        f"🤖 Version   {_PURPLE}v2.0{_RST}",
        f"🟢 Status    {_ROSE}{_BOLD}ONLINE{_RST}",
    ]
    print("\n" + _draw_box(banner_lines) + "\n")

    print(f"{_SKY}{_BOLD}☁️  CLOUD STORAGE{_RST}")
    if restored:
        print(f"   {_PURPLE}├─{_RST} 🔗 Connecting…")
        print(f"   {_PURPLE}├─{_RST} 📦 Storage loaded")
        print(f"   {_PURPLE}└─{_RST} ✅ Sync complete")
    else:
        print(f"   {_PURPLE}├─{_RST} 🔗 Connecting…")
        print(f"   {_PURPLE}└─{_RST} ℹ️  No cloud data found — fresh start")
    print()

    print(f"{_SKY}{_BOLD}💾 DATA RESTORE{_RST}")
    print(f"   {_PURPLE}├─{_RST} 📂 Files scanned    {_ROSE}{files:>4}{_RST}")
    print(f"   {_PURPLE}├─{_RST} 👥 Users restored   {_ROSE}{users:>4}{_RST}")
    print(f"   {_PURPLE}├─{_RST} ⭐ Premium users    {_ROSE}{premium:>4}{_RST}")
    print(f"   {_PURPLE}└─{_RST} 🚫 Banned users     {_ROSE}{banned:>4}{_RST}")
    print()

    summary_lines = [
        f"{_BOLD}📊 SYSTEM SUMMARY{_RST}",
        f"👥 {_ROSE}{users}{_RST} Users  •  ⭐ {_ROSE}{premium}{_RST} Pro",
        f"📂 {_ROSE}{files}{_RST} Files  •  🟢 Online",
    ]
    print(_draw_box(summary_lines) + "\n")


def h(value) -> str:
    return html.escape(str(value))

def quote_block(text) -> str:
    """Render text as a BOLD Telegram quote (<blockquote><b>…</b></blockquote>).
    Long text becomes an expandable quote so the message stays compact."""
    t = str(text).strip()
    if not t:
        t = "—"
    tag = "<blockquote expandable>" if len(t) > 300 or t.count("\n") >= 4 else "<blockquote>"
    return f"{tag}<b>{html.escape(t)}</b></blockquote>"

_EMOJI_RUN = (r"[\U0001F000-\U0001FFFF\u2600-\u27BF\u2B00-\u2BFF\uFE0F\u200d\u2190-\u21FF"
              r"\u2300-\u23FF\u2139\u24C2\u00a9\u00ae\u203c\u2049]")
_LEAD_EMOJI_RE = re.compile(rf"^(\s*(?:{_EMOJI_RUN}+\s*)*)(.*)$", re.S)

def bold_plain(text: str) -> str:
    """Wrap every run of plain text (i.e. outside <b>/<code>/<pre>/<a>) of an
    HTML message in <b>…</b>, so the whole message renders bold in the bot's theme.
    Leading emoji of each line stay un-bolded (RC Store Bot style)."""
    def wrap_plain(part: str) -> str:
        out = []
        for line in re.split(r"(\n)", part):
            if line == "\n" or not line.strip():
                out.append(line)
                continue
            m = _LEAD_EMOJI_RE.match(line)
            lead, rest = m.group(1), m.group(2)
            if not rest.strip():
                out.append(line)
                continue
            core = rest.strip()
            out.append(f"{lead}<b>{core}</b>{rest[len(rest.rstrip()):]}")
        return "".join(out)

    out, depth = [], 0
    for part in re.split(r"(<[^>]+>)", text):
        if not part:
            continue
        if part.startswith("<") and part.endswith(">"):
            m = re.match(r"<\s*(/?)\s*([a-zA-Z]+)", part)
            if m and m.group(2).lower() in ("b", "strong", "code", "pre", "a"):
                depth = max(0, depth + (-1 if m.group(1) else 1))
            out.append(part)
        elif depth == 0 and part.strip():
            out.append(wrap_plain(part))
        else:
            out.append(part)
    return "".join(out)

def bi_quote(text) -> str:
    """Bold + italic Telegram quote, used for headline status lines such as
    'Payment Verified ✅'. `text` is escaped here."""
    return f"<blockquote><b><i>{html.escape(str(text).strip())}</i></b></blockquote>"

_install_theme_hooks()

def md2_escape(text: str) -> str:
    return re.sub(r'([_*\[\]()~`>#\+\-=|{}.!\\])', r'\\\1', str(text))

def md2_code_escape(text: str) -> str:
    return str(text).replace("\\", "\\\\").replace("`", "\\`")

def format_logs_md2(bid: str, lines: int = LOG_LINES) -> str:
    lp = _log_path(bid)
    b = get_bot(bid)
    bot_name = b.get("file_name", "unknown") if b else "unknown"
    uid = str(b.get("user_id", "")) if b else ""
    status_line = _status_dot_plain(b.get("status", "") if b else "")
    shown_line = ""
    if not os.path.exists(lp):
        body = "(No logs yet — start the bot to see output)"
    else:
        try:
            with open(lp, "r", encoding="utf-8", errors="replace") as f:
                all_lines = f.readlines()
            total = len(all_lines)
            tail = all_lines[-lines:] if total > lines else all_lines
            body = "".join(tail).strip() or "(Log file is empty)"
            if tail:
                shown_line = f"🧾 Last {len(tail)} of {total} lines"
        except Exception as e:
            body = f"(Could not read logs: {e})"
    header = (
        f"📋 *Logs — {md2_escape(bot_name)}*\n"
        f"{md2_escape(status_line)}  •  👤 User `{md2_escape(uid)}`"
        + (f"\n{md2_escape(shown_line)}" if shown_line else "")
        + f"\n{md2_escape('┈' * 24)}"
    )
    body_safe = md2_code_escape(body)
    if len(body_safe) > 3500:
        body_safe = "…\\(truncated\\)\n" + body_safe[-3500:]
    return f"{header}\n```\n{body_safe}\n```"


_db_lock = threading.Lock()

def _blank_db() -> dict:
    return {
        "users": {}, "bots": {}, "codes": {}, "bans": [],
        "broadcasts": [], "custom_messages": [],
        "settings": {
            "force_join": False,
            "force_join_channels": [],   # list of {"username": "@ch", "link": "https://t.me/ch"}
            "force_join_channel": "",    # kept for backward compat
            "force_join_link": "",       # kept for backward compat
            "approval_required_all": True,
            "payment_qr": "",
            "payment_upi": "",
            "payment_mode": "manual",   # "manual" (QR + screenshot) | "gateway" (FamPay auto-verify)
            "approval_overrides": {},
            "custom_uptime": "",
        },
        "payment_pending": {},
        "gateway_orders": {},
    }

import copy as _copy

_db_cache: "Optional[dict]" = None
_db_cache_mtime: "Optional[float]" = None

def _write(data: dict):
    global _db_cache, _db_cache_mtime
    with open(DB_PATH, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2, ensure_ascii=False)
    # Keep the in-memory cache in sync with what we just wrote, so the very
    # next _load() doesn't have to hit disk + re-parse JSON again.
    _db_cache = data
    try:
        _db_cache_mtime = os.path.getmtime(DB_PATH)
    except OSError:
        _db_cache_mtime = None

def _load() -> dict:
    """
    Load the DB, using an in-memory cache to avoid re-reading + re-parsing
    the JSON file on every single call (previously this happened on *every*
    get_user/get_bot/get_settings call — i.e. constantly). The cache is
    validated against the file's mtime, so any external change (e.g. a
    cloud restore) is still picked up automatically. Callers always get a
    deep copy back, so mutating the returned dict can never corrupt the
    cache or race with another thread (watchdog / auto-restart threads run
    in parallel with the main asyncio loop).
    """
    global _db_cache, _db_cache_mtime
    with _db_lock:
        blank = _blank_db()
        if not os.path.exists(DB_PATH):
            _write(blank)
            return _copy.deepcopy(blank)

        try:
            mtime = os.path.getmtime(DB_PATH)
        except OSError:
            mtime = None

        if _db_cache is not None and mtime is not None and mtime == _db_cache_mtime:
            return _copy.deepcopy(_db_cache)

        try:
            with open(DB_PATH, "r", encoding="utf-8") as f:
                data = json.load(f)
            for key, val in blank.items():
                if key not in data:
                    data[key] = val
            settings = data.setdefault("settings", {})
            for k, v in blank["settings"].items():
                settings.setdefault(k, v)
            if settings.get("force_join_channel") and not settings.get("force_join_channels"):
                old_ch = settings["force_join_channel"]
                old_link = settings.get("force_join_link", "")
                settings["force_join_channels"] = [{"username": old_ch, "link": old_link}]
            data.setdefault("payment_pending", {})
            _db_cache = data
            _db_cache_mtime = mtime
            return _copy.deepcopy(data)
        except (json.JSONDecodeError, OSError):
            _write(blank)
            return _copy.deepcopy(blank)

def _save(data: dict):
    with _db_lock:
        _write(data)
    schedule_cloud_save()

#
#  pinned message is fetched and all users/plans are restored.
#
#                               + _cloud_save_task (debounced async push)

_cloud_storage_msg_id: Optional[int] = None   # ID of the pinned storage message
_restore_stats = {"files": 0, "users": 0, "premium": 0, "banned": 0}  # for startup dashboard
_cloud_bot_ref = None                          # reference to the running Application bot
_cloud_save_pending = False                    # debounce flag
_cloud_lock = asyncio.Lock() if False else None  # created lazily in async context

# Telegram message size hard limit (4096 chars).
_TG_MSG_LIMIT = 4000

# Path for the temporary txt file used for cloud storage uploads/downloads
_CLOUD_TXT_PATH = os.path.join(BASE_DIR, ".cloud_storage_upload.txt")

log_cloud = logging.getLogger("cloud_storage")


def _cloud_serialise(data: dict) -> str:
    """
    Convert the full DB dict to compact JSON, keeping only the fields
    needed to restore users across hosting changes or restarts.

    Stored per user: user_id, username, first_name, plan, expiry, bots list,
    approval_override.  Action history (broadcasts, custom_messages,
    hosted_bot_users, payment_pending, joined timestamps) is NOT stored.
    Bans are stored as a separate list so they survive restarts too.
    Settings (force-join, approval toggle, etc.) are also preserved.
    """
    clean_users = {}
    for uid_s, u in data.get("users", {}).items():
        clean_users[uid_s] = {
            "user_id":           u.get("user_id"),
            "username":          u.get("username", ""),
            "first_name":        u.get("first_name", ""),
            "plan":              u.get("plan", "free"),
            "expiry":            u.get("expiry"),
            # longer exist, so restoring stale bot IDs would inflate the
            "approval_override": u.get("approval_override"),
        }

    payload = {
        "users":    clean_users,
        "bans":     data.get("bans", []),
        "codes":    data.get("codes", {}),
        "settings": data.get("settings", {}),
    }
    return json.dumps(payload, separators=(",", ":"), ensure_ascii=False)


def _cloud_deserialise(raw: str) -> Optional[dict]:
    try:
        for tag in (CLOUD_STORAGE_TAG, CLOUD_BACKUP_TAG):
            if raw.startswith(tag):
                raw = raw[len(tag):].strip()
                break
        if raw.startswith("PART_"):
            return None
        return json.loads(raw)
    except Exception as e:
        log_cloud.warning("Cloud deserialise failed: %s", e)
        return None


async def _cloud_upload_txt_file(bot, payload: str, msg_id: Optional[int]) -> Optional[int]:
    """
    Serialise the DB payload into a .txt file and upload it as a document
    to the storage channel.  The caption carries the CLOUD_STORAGE_TAG so
    the file is easy to identify when scanning recent messages.

    If a previous storage message exists we try to delete it first so the
    channel stays tidy (only one current storage file at a time).

    Returns the message_id of the newly uploaded document message.
    """
    chat = CLOUD_STORAGE_CHAT_ID

    try:
        with open(_CLOUD_TXT_PATH, "w", encoding="utf-8") as f:
            f.write(payload)
    except Exception as e:
        log_cloud.error("Failed to write cloud txt file: %s", e)
        return msg_id

    if msg_id:
        try:
            await bot.delete_message(chat_id=chat, message_id=msg_id)
        except Exception:
            pass  # already gone or no permission — that's fine

    try:
        ts = _now_ist().strftime("%Y-%m-%d %H:%M IST")
        caption = f"{CLOUD_STORAGE_TAG}\nLᴀꜱᴛ Uᴘᴅᴀᴛᴇᴅ: {ts}"
        with open(_CLOUD_TXT_PATH, "rb") as f:
            sent_msg = await bot.send_document(
                chat_id=chat,
                document=f,
                filename="bot_storage.txt",
                caption=caption,
            )
        new_msg_id = sent_msg.message_id

        try:
            await bot.pin_chat_message(
                chat_id=chat,
                message_id=new_msg_id,
                disable_notification=True,
            )
        except Exception as pin_err:
            log_cloud.warning("Could not pin storage message: %s", pin_err)

        return new_msg_id

    except Exception as e:
        log_cloud.error("Cloud txt upload failed: %s", e)
        return msg_id  # return old ID so we don't lose it
    finally:
        try:
            if os.path.exists(_CLOUD_TXT_PATH):
                os.remove(_CLOUD_TXT_PATH)
        except Exception:
            pass


async def save_state(bot=None) -> bool:
    """
    Serialise the full database and push it to the Telegram storage channel.
    Returns True on success.

    Can be called with an explicit bot object, or will use the stored reference.
    """
    global _cloud_storage_msg_id, _cloud_bot_ref

    b = bot or _cloud_bot_ref
    if b is None:
        log_cloud.warning("save_state called but no bot reference available yet.")
        return False

    global _cloud_lock
    if _cloud_lock is None:
        _cloud_lock = asyncio.Lock()

    async with _cloud_lock:
        try:
            data    = _load()
            payload = _cloud_serialise(data)

            new_id = await _cloud_upload_txt_file(b, payload, _cloud_storage_msg_id)
            if new_id:
                _cloud_storage_msg_id = new_id

            user_count = len(data.get("users", {}))
            log_cloud.info("☁️  Cloud save OK (txt file) — %d users, msg_id=%s", user_count, new_id)
            return True

        except Exception as e:
            log_cloud.error("save_state error: %s", e)
            return False


async def _send_cloud_backup(bot) -> bool:
    try:
        data    = _load()
        payload = _cloud_serialise(data)
        ts      = _now_ist().strftime("%Y-%m-%d %H:%M IST")
        caption = f"{CLOUD_BACKUP_TAG}\nBACKUP {ts}"
        backup_txt_path = os.path.join(BASE_DIR, ".cloud_backup_upload.txt")
        try:
            with open(backup_txt_path, "w", encoding="utf-8") as f:
                f.write(payload)
            with open(backup_txt_path, "rb") as f:
                await bot.send_document(
                    chat_id=CLOUD_STORAGE_CHAT_ID,
                    document=f,
                    filename=f"bot_backup_{_now_ist().strftime('%Y%m%d_%H%M')}.txt",
                    caption=caption,
                )
        finally:
            try:
                if os.path.exists(backup_txt_path):
                    os.remove(backup_txt_path)
            except Exception:
                pass
        log_cloud.info("☁️  Cloud backup txt sent at %s", ts)
        return True
    except Exception as e:
        log_cloud.error("Cloud backup error: %s", e)
        return False


#  FULL ZIP BACKUP / RESTORE  (admin panel — "Generate Backup" / "Upload Backup")
#
# Generate Backup: packs every owner's bot files + their profile details into
# separate per-owner folders inside one .zip, plus a full db_snapshot.json for
# 100% fidelity restore. Sent straight to the admin as a document.
#
# Upload Backup: admin sends that .zip back (any time, any host) and every
# bot file + owner record is put back and re-linked to its original owner id.

def _create_full_backup_zip_sync() -> Tuple[str, dict]:
    """
    Builds <owner_id>_<name>/owner_details.json + bot_files/ + bot_data/ +
    hosted_bot_users/ for every PAID (non-free plan) user, plus a root-level
    db_snapshot.json, then zips it all up. Free-plan users are excluded.

    Three separate on-disk sources are pulled per bot so a restore leaves
    every bot exactly as it was, with zero data loss:
      - HOSTED_FILES_DIR/<uid>              -> bot_files/         (uploaded source)
      - BOT_DATA_DIR/<uid>/<bid>            -> bot_data/<bid>/    (LIVE runtime
        workspace -- this is the bot's actual cwd while running, so its own
        databases, sqlite files, login/session files, JSON state, caches,
        anything it writes to disk while running lives HERE, not in
        bot_files/)
      - HOSTED_BOT_USERS_DIR/<bot-key>.json -> hosted_bot_users/<bid>.json
        (the list of end-users who've /start'd that hosted bot)

    Runs in a worker thread (blocking I/O) -- call via asyncio.to_thread.
    Returns (zip_path, stats).
    """
    d = _load()
    users = d.get("users", {})
    bots  = d.get("bots", {})

    tmp_root = os.path.join(BASE_DIR, f".backup_build_{uuid.uuid4().hex}")
    os.makedirs(tmp_root, exist_ok=True)

    owners_included = 0
    bots_included   = 0
    files_included  = 0

    def _copy_tree_everything(src_dir: str, dst_dir: str) -> int:
        """Copy every file under src_dir into dst_dir, skipping only
        __pycache__ (regenerable bytecode cache, never real data).
        Returns count of files copied."""
        n = 0
        for _root, _dirs, _fnames in os.walk(src_dir):
            _dirs[:] = [dn for dn in _dirs if dn != "__pycache__"]
            for _fname in _fnames:
                _src_path = os.path.join(_root, _fname)
                _rel_path = os.path.relpath(_src_path, src_dir)
                _dst_path = os.path.join(dst_dir, _rel_path)
                os.makedirs(os.path.dirname(_dst_path), exist_ok=True)
                shutil.copy2(_src_path, _dst_path)
                n += 1
        return n

    try:
        for uid_s, u in users.items():
            owner_bids = [b for b in u.get("bots", []) if b in bots]

            # Skip anyone who isn't actually hosting a bot -- a backup is for
            # hosted bots + their owners, not every registered/idle user.
            if not owner_bids:
                continue

            # Paid users only -- free-plan users are excluded from the backup.
            if u.get("plan", "free") == "free":
                continue

            uname = safe_filename(u.get("username") or u.get("first_name") or "owner")
            folder_name = f"{uid_s}_{uname}"
            owner_dir = os.path.join(tmp_root, folder_name)
            os.makedirs(owner_dir, exist_ok=True)

            owner_details = {
                "user_id":           u.get("user_id", int(uid_s)),
                "username":          u.get("username", ""),
                "first_name":        u.get("first_name", ""),
                "plan":              u.get("plan", "free"),
                "expiry":            u.get("expiry"),
                "approval_override": u.get("approval_override"),
                "bot_ids":           owner_bids,
                "bots":              {bid: bots[bid] for bid in owner_bids},
            }
            with open(os.path.join(owner_dir, "owner_details.json"), "w", encoding="utf-8") as f:
                json.dump(owner_details, f, indent=2, ensure_ascii=False, default=str)

            # 1) Uploaded source files -- full contents, not just .py, so any
            #    file the owner uploaded alongside the script comes back too.
            src_files_dir = os.path.join(HOSTED_FILES_DIR, uid_s)
            if os.path.isdir(src_files_dir):
                dest_files_dir = os.path.join(owner_dir, "bot_files")
                files_included += _copy_tree_everything(src_files_dir, dest_files_dir)

            # 2) LIVE runtime data per bot -- the bot's actual cwd while it's
            #    running. This is where its own db/sqlite/session/json state
            #    actually lives, so without this a restore would bring the
            #    bot's *code* back but wipe everything it had learned/stored.
            for bid in owner_bids:
                bot_data_src = os.path.join(BOT_DATA_DIR, uid_s, bid)
                if os.path.isdir(bot_data_src):
                    bot_data_dst = os.path.join(owner_dir, "bot_data", bid)
                    files_included += _copy_tree_everything(bot_data_src, bot_data_dst)

            # 3) Per-bot end-user lists (people who /start'd each hosted bot),
            #    stored keyed by the bot's numeric ID (part of the token).
            hbu_dir = os.path.join(owner_dir, "hosted_bot_users")
            for bid in owner_bids:
                tok = bots[bid].get("token", "")
                key = _bot_key_from_token(tok)
                if not key:
                    continue
                hbu_src = os.path.join(HOSTED_BOT_USERS_DIR, f"{key}.json")
                if os.path.isfile(hbu_src):
                    os.makedirs(hbu_dir, exist_ok=True)
                    # Named by bid (stable even if the token ever changes)
                    # rather than by the raw token-derived key.
                    shutil.copy2(hbu_src, os.path.join(hbu_dir, f"{bid}.json"))
                    files_included += 1

            owners_included += 1
            bots_included   += len(owner_bids)

        # Full DB snapshot so settings/bans/plans/payment_pending survive too
        with open(os.path.join(tmp_root, "db_snapshot.json"), "w", encoding="utf-8") as f:
            json.dump(d, f, indent=2, ensure_ascii=False, default=str)

        os.makedirs(BACKUP_DIR, exist_ok=True)
        ts = _now_ist().strftime("%Y%m%d_%H%M%S")
        zip_base = os.path.join(BACKUP_DIR, f"full_backup_{ts}")
        zip_path = shutil.make_archive(zip_base, "zip", tmp_root)

        stats = {
            "owners": owners_included,
            "bots":   bots_included,
            "files":  files_included,
            "size":   os.path.getsize(zip_path),
        }
        return zip_path, stats
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


def _restore_full_backup_zip_sync(zip_path: str) -> dict:
    """
    Extracts a zip built by _create_full_backup_zip_sync, merges db_snapshot.json
    into the live DB (existing users keep the better plan), and restores every
    owner's bot back to full working order:
      • uploaded source          -> HOSTED_FILES_DIR/<uid>
      • live runtime data        -> BOT_DATA_DIR/<uid>/<bid>   (db/sqlite/
        session/json state — merged back exactly as it was so nothing the
        bot had stored is lost)
      • hosted-bot end-user list -> HOSTED_BOT_USERS_DIR/<key>.json (merged,
        never overwritten, so re-restoring an old backup can't erase users
        recorded since)
    Runs in a worker thread — call via asyncio.to_thread.
    Returns stats dict.
    """
    tmp_root = os.path.join(BASE_DIR, f".backup_restore_{uuid.uuid4().hex}")
    os.makedirs(tmp_root, exist_ok=True)

    stats = {"owners": 0, "bots": 0, "files": 0, "errors": 0}

    try:
        with zipfile.ZipFile(zip_path, "r") as zf:
            zf.extractall(tmp_root)

        _PLAN_TIER = ["free", "baby", "basic", "premium", "god", "ultimate", "lifetime"]

        def _plan_rank(plan: str) -> int:
            try:
                return _PLAN_TIER.index(plan)
            except ValueError:
                return 0

        d = _load()

        # 1) Merge the full db snapshot first (users, bots, bans, settings…)
        snap_path = os.path.join(tmp_root, "db_snapshot.json")
        if os.path.isfile(snap_path):
            try:
                with open(snap_path, "r", encoding="utf-8") as f:
                    snap = json.load(f)
            except Exception:
                snap = None

            if snap:
                for bid, b in snap.get("bots", {}).items():
                    d["bots"][bid] = b

                for uid_s, bu in snap.get("users", {}).items():
                    existing = d["users"].get(uid_s)
                    if existing is None:
                        d["users"][uid_s] = bu
                    else:
                        for field in ("username", "first_name"):
                            v = bu.get(field, "")
                            if v:
                                existing[field] = v
                        cur_rank  = _plan_rank(existing.get("plan", "free"))
                        back_rank = _plan_rank(bu.get("plan", "free"))
                        if back_rank > cur_rank:
                            existing["plan"]   = bu.get("plan", "free")
                            existing["expiry"] = bu.get("expiry")
                        existing_bots = set(existing.get("bots", []))
                        existing_bots.update(bu.get("bots", []))
                        existing["bots"] = list(existing_bots)

                for b in snap.get("bans", []):
                    if str(b) not in {str(x) for x in d.get("bans", [])}:
                        d["bans"].append(str(b))

                # Payment mode (Manual / FamPay Gateway) is an admin toggle — bring it back too.
                _snap_mode = (snap.get("settings") or {}).get("payment_mode")
                if _snap_mode in ("manual", "gateway"):
                    d.setdefault("settings", {})["payment_mode"] = _snap_mode

        # 2) Walk owner folders — restore files + re-link bots to owner ids
        for entry in sorted(os.listdir(tmp_root)):
            entry_path = os.path.join(tmp_root, entry)
            if not os.path.isdir(entry_path):
                continue
            m = re.match(r"^(-?\d+)_", entry)
            if not m:
                continue
            uid_s = m.group(1)

            details_path = os.path.join(entry_path, "owner_details.json")
            if os.path.isfile(details_path):
                try:
                    with open(details_path, "r", encoding="utf-8") as f:
                        details = json.load(f)
                except Exception:
                    details = {}

                existing = d["users"].get(uid_s)
                if existing is None:
                    d["users"][uid_s] = {
                        "user_id":           details.get("user_id", int(uid_s)),
                        "username":          details.get("username", ""),
                        "first_name":        details.get("first_name", ""),
                        "plan":              details.get("plan", "free"),
                        "expiry":            details.get("expiry"),
                        "bots":              details.get("bot_ids", []),
                        "approval_override": details.get("approval_override"),
                    }
                    existing = d["users"][uid_s]
                else:
                    cur_bots = set(existing.get("bots", []))
                    cur_bots.update(details.get("bot_ids", []))
                    existing["bots"] = list(cur_bots)

                for bid, b in details.get("bots", {}).items():
                    d["bots"][bid] = b
                    stats["bots"] += 1

            src_files_dir = os.path.join(entry_path, "bot_files")
            if os.path.isdir(src_files_dir):
                dest_files_dir = os.path.join(HOSTED_FILES_DIR, uid_s)
                os.makedirs(dest_files_dir, exist_ok=True)
                for item in os.listdir(src_files_dir):
                    s = os.path.join(src_files_dir, item)
                    dst = os.path.join(dest_files_dir, item)
                    try:
                        if os.path.isdir(s):
                            shutil.copytree(s, dst, dirs_exist_ok=True)
                        else:
                            shutil.copy2(s, dst)
                        for _r, _dd, _fnames in os.walk(s) if os.path.isdir(s) else []:
                            stats["files"] += len(_fnames)
                        if os.path.isfile(s):
                            stats["files"] += 1
                    except Exception:
                        stats["errors"] += 1

            # Restore each bot's LIVE runtime workspace (its own db/sqlite/
            # session/json state) back into BOT_DATA_DIR/<uid>/<bid>/ — this
            # is what the bot process actually reads/writes from at runtime,
            # so without this step a restore would bring the bot's code back
            # but lose everything it had stored while running.
            src_data_dir = os.path.join(entry_path, "bot_data")
            if os.path.isdir(src_data_dir):
                for bid in os.listdir(src_data_dir):
                    s = os.path.join(src_data_dir, bid)
                    if not os.path.isdir(s):
                        continue
                    dst = os.path.join(BOT_DATA_DIR, uid_s, bid)
                    try:
                        os.makedirs(dst, exist_ok=True)
                        shutil.copytree(s, dst, dirs_exist_ok=True)
                        for _r, _dd, _fnames in os.walk(s):
                            stats["files"] += len(_fnames)
                    except Exception:
                        stats["errors"] += 1

            # Restore per-bot end-user lists (people who /start'd each
            # hosted bot). These are keyed on disk by the bot's numeric ID
            # (derived from its token), not by bid, so re-derive that key
            # from the token now stored in d["bots"][bid].
            src_hbu_dir = os.path.join(entry_path, "hosted_bot_users")
            if os.path.isdir(src_hbu_dir):
                os.makedirs(HOSTED_BOT_USERS_DIR, exist_ok=True)
                for fname in os.listdir(src_hbu_dir):
                    if not fname.endswith(".json"):
                        continue
                    bid = fname[:-5]
                    tok = d.get("bots", {}).get(bid, {}).get("token", "")
                    key = _bot_key_from_token(tok) or bid
                    s = os.path.join(src_hbu_dir, fname)
                    dst = os.path.join(HOSTED_BOT_USERS_DIR, f"{key}.json")
                    try:
                        if os.path.isfile(dst):
                            # Merge rather than overwrite so re-restoring
                            # never drops end-users already recorded live.
                            with open(s, "r", encoding="utf-8") as f:
                                incoming = {str(x) for x in json.load(f)}
                            with open(dst, "r", encoding="utf-8") as f:
                                existing_ids = {str(x) for x in json.load(f)}
                            merged = list(existing_ids | incoming)
                            with open(dst, "w", encoding="utf-8") as f:
                                json.dump(merged, f)
                        else:
                            shutil.copy2(s, dst)
                        stats["files"] += 1
                    except Exception:
                        stats["errors"] += 1

            stats["owners"] += 1

        _save(d)
        return stats
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


async def load_state(bot) -> bool:
    """
    Read the pinned DOCUMENT from the storage channel, download the txt file,
    and restore all user data from it.
    Falls back to scanning recent updates for a document with #BOT_STORAGE caption.
    Returns True if data was successfully restored.
    """
    global _cloud_storage_msg_id, _cloud_bot_ref
    _cloud_bot_ref = bot

    global _cloud_lock
    if _cloud_lock is None:
        _cloud_lock = asyncio.Lock()

    log_cloud.debug("Loading state from Telegram cloud storage (txt file)…")

    payload_str: Optional[str] = None
    source_msg_id: Optional[int] = None

    async def _download_file_id(file_id: str) -> Optional[str]:
        tmp_path = os.path.join(BASE_DIR, f".cloud_dl_{uuid.uuid4().hex}.txt")
        try:
            tg_file = await bot.get_file(file_id)
            await tg_file.download_to_drive(tmp_path)
            with open(tmp_path, "r", encoding="utf-8", errors="replace") as f:
                return f.read()
        except Exception as e:
            log_cloud.warning("Failed to download cloud file: %s", e)
            return None
        finally:
            try:
                if os.path.exists(tmp_path):
                    os.remove(tmp_path)
            except Exception:
                pass

    # If the bot isn't even a member of the backup group/channel, every fallback
    # below (getUpdates scan, then walking ~400 message IDs one by one) is
    # guaranteed to fail too — so don't burn minutes on it. Detect that up
    # front and, if so, start a fresh database on this host immediately.
    bot_in_backup_group = True
    try:
        chat = await bot.get_chat(CLOUD_STORAGE_CHAT_ID)
        pinned = getattr(chat, "pinned_message", None)
        if pinned:
            caption = (pinned.caption or "").strip()
            doc = getattr(pinned, "document", None)
            if doc and CLOUD_STORAGE_TAG in caption:
                content = await _download_file_id(doc.file_id)
                if content:
                    payload_str   = content
                    source_msg_id = pinned.message_id
                    log_cloud.debug("Found pinned storage document id=%d", source_msg_id)
    except (BadRequest, Forbidden) as e:
        msg = str(e).lower()
        not_a_member = any(x in msg for x in (
            "chat not found", "bot is not a member", "not enough rights",
            "have no rights", "kicked", "user not found",
        ))
        if not_a_member:
            bot_in_backup_group = False
            log_cloud.warning(
                "☁️  Bot is NOT in the backup group (CLOUD_STORAGE_CHAT_ID=%s): %s — "
                "skipping slow fallback scan, starting a fresh database.",
                CLOUD_STORAGE_CHAT_ID, e,
            )
        else:
            log_cloud.warning("Could not read pinned message: %s", e)
    except Exception as e:
        log_cloud.warning("Could not read pinned message: %s", e)

    if not payload_str and not bot_in_backup_group:
        log_cloud.warning("☁️  Skipping backup restore — bot not in backup group. Starting fresh.")
        return False

    # updates in getUpdates. We scan ALL pending updates for any storage doc.
    if not payload_str:
        log_cloud.info("☁️  Scanning getUpdates for channel posts (storage/backup docs)...")
        try:
            both_tags = (CLOUD_STORAGE_TAG, CLOUD_BACKUP_TAG)
            url = f"https://api.telegram.org/bot{Bot_token}/getUpdates?limit=100&timeout=0"
            req = _urlreq.Request(url)
            with _urlreq.urlopen(req, timeout=20) as r:
                result = json.loads(r.read().decode())
            if result.get("ok"):
                updates = list(reversed(result.get("result", [])))
                for upd in updates:
                    msg = upd.get("channel_post") or upd.get("message")
                    if not msg:
                        continue
                    chat_id_upd = str(msg.get("chat", {}).get("id", ""))
                    if chat_id_upd != str(CLOUD_STORAGE_CHAT_ID):
                        continue
                    caption = (msg.get("caption") or "").strip()
                    doc = msg.get("document")
                    if doc and any(tag in caption for tag in both_tags):
                        content = await _download_file_id(doc["file_id"])
                        if content:
                            payload_str   = content
                            source_msg_id = msg.get("message_id")
                            tag_found = CLOUD_BACKUP_TAG if CLOUD_BACKUP_TAG in caption else CLOUD_STORAGE_TAG
                            log_cloud.info("☁️  Found %s via getUpdates msg_id=%s", tag_found, source_msg_id)
                            break
        except Exception as e:
            log_cloud.warning("getUpdates channel scan failed: %s", e)

    if not payload_str:
        log_cloud.info("☁️  Walking channel message IDs for backup doc...")
        try:
            both_tags = (CLOUD_STORAGE_TAG, CLOUD_BACKUP_TAG)
            chat_id = CLOUD_STORAGE_CHAT_ID

            start_id = 1
            try:
                ch_info = await bot.get_chat(chat_id)
                pm2 = getattr(ch_info, "pinned_message", None)
                if pm2 and pm2.message_id:
                    start_id = pm2.message_id + 50   # scan ahead of pinned
                else:
                    start_id = 500   # safe default for newer channels
            except Exception:
                start_id = 500

            found_doc = None
            found_mid = None

            for mid in range(start_id, max(start_id - 400, 0), -1):
                try:
                    params = _urlparse.urlencode({
                        "chat_id":      chat_id,
                        "from_chat_id": chat_id,
                        "message_id":   mid,
                    })
                    url = f"https://api.telegram.org/bot{Bot_token}/copyMessage?{params}"
                    req = _urlreq.Request(url)
                    with _urlreq.urlopen(req, timeout=6) as r:
                        res = json.loads(r.read().decode())

                    if not res.get("ok"):
                        continue

                    # just to inspect (forward to the SAME channel, delete immediately)
                    params2 = _urlparse.urlencode({
                        "chat_id":      chat_id,
                        "from_chat_id": chat_id,
                        "message_id":   mid,
                        "disable_notification": "true",
                    })
                    url2 = f"https://api.telegram.org/bot{Bot_token}/forwardMessage?{params2}"
                    req2 = _urlreq.Request(url2)
                    with _urlreq.urlopen(req2, timeout=6) as r2:
                        res2 = json.loads(r2.read().decode())

                    if not res2.get("ok"):
                        continue

                    fwd_msg = res2.get("result", {})
                    caption = (fwd_msg.get("caption") or "").strip()
                    doc = fwd_msg.get("document")

                    fwd_mid = fwd_msg.get("message_id")
                    if fwd_mid:
                        try:
                            del_params = _urlparse.urlencode({
                                "chat_id":    chat_id,
                                "message_id": fwd_mid,
                            })
                            del_url = f"https://api.telegram.org/bot{Bot_token}/deleteMessage?{del_params}"
                            with _urlreq.urlopen(_urlreq.Request(del_url), timeout=5):
                                pass
                        except Exception:
                            pass

                    if doc and any(tag in caption for tag in both_tags):
                        found_doc = doc
                        found_mid = mid
                        tag_found = CLOUD_BACKUP_TAG if CLOUD_BACKUP_TAG in caption else CLOUD_STORAGE_TAG
                        log_cloud.info("☁️  Found %s at channel msg_id=%d", tag_found, mid)
                        break

                except Exception:
                    continue

            if found_doc:
                content = await _download_file_id(found_doc["file_id"])
                if content:
                    payload_str   = content
                    source_msg_id = found_mid

        except Exception as e:
            log_cloud.warning("Channel ID walk failed: %s", e)

    if not payload_str:
        log_cloud.warning("☁️  No cloud storage txt file found. Starting fresh.")
        return False

    restored = _cloud_deserialise(payload_str)
    if not restored:
        log_cloud.error("☁️  Failed to parse cloud storage payload.")
        return False

    with _db_lock:
        blank = _blank_db()
        try:
            if os.path.exists(DB_PATH):
                with open(DB_PATH, "r", encoding="utf-8") as f:
                    local = json.load(f)
            else:
                local = blank
        except Exception:
            local = blank

        # We rebuild the entire "bots" dict from what is physically on disk.
        # This means bots are NEVER lost on restart as long as files exist.
        # Runtime data files (users.json, etc.) live in BOT_DATA_DIR and are
        # NOT scanned here — keeping bot files and data completely separate.
        disk_bots: dict = {}   # bid -> bot record
        if os.path.isdir(HOSTED_FILES_DIR):
            for uid_s in os.listdir(HOSTED_FILES_DIR):
                uid_dir = os.path.join(HOSTED_FILES_DIR, uid_s)
                if not os.path.isdir(uid_dir):
                    continue
                for bid in os.listdir(uid_dir):
                    bid_dir = os.path.join(uid_dir, bid)
                    if not os.path.isdir(bid_dir):
                        continue
                    # (e.g. users.json, config.json) from being assigned to users
                    # on restart in place of the real (possibly encrypted) bot file.
                    found_fp = None
                    display_name = ""
                    prev = local.get("bots", {}).get(bid, {})
                    prev_fname = prev.get("file_name", "")

                    _RUNNABLE_EXTS = (".py",)
                    _STORAGE_EXTS  = (".txt", ".json")
                    _BOT_EXTS      = _RUNNABLE_EXTS + _STORAGE_EXTS

                    if prev_fname:
                        _cand     = os.path.join(bid_dir, prev_fname)
                        _cand_enc = _cand + ".enc"
                        if os.path.isfile(_cand):
                            found_fp     = _cand
                            display_name = prev_fname
                        elif os.path.isfile(_cand_enc):
                            found_fp     = _cand_enc
                            display_name = prev_fname

                    if not found_fp:
                        _run_cands  = []   # .py (runnable)
                        _stor_cands = []   # .txt / .json (storage)
                        _enc_cands  = []   # .enc whose base name has a bot extension
                        for fname in sorted(os.listdir(bid_dir)):
                            fpath = os.path.join(bid_dir, fname)
                            if not os.path.isfile(fpath):
                                continue
                            if fname.endswith(".enc"):
                                _base_ext = os.path.splitext(fname[:-4])[1].lower()
                                if _base_ext in _BOT_EXTS:
                                    _enc_cands.append((fname[:-4], fpath))
                            else:
                                _ext = os.path.splitext(fname)[1].lower()
                                if _ext in _RUNNABLE_EXTS:
                                    _run_cands.append((fname, fpath))
                                elif _ext in _STORAGE_EXTS:
                                    _stor_cands.append((fname, fpath))

                        if _run_cands:
                            display_name, found_fp = _run_cands[0]
                        elif _stor_cands:
                            display_name, found_fp = _stor_cands[0]
                        elif _enc_cands:
                            display_name, found_fp = _enc_cands[0]

                    if not found_fp:
                        continue
                    existing = local.get("bots", {}).get(bid)
                    if existing and existing.get("file_path") == found_fp:
                        disk_bots[bid] = existing
                    else:
                        tok = ""
                        try:
                            readable = found_fp[:-4] if found_fp.endswith(".enc") else found_fp
                            if os.path.exists(readable):
                                raw_tok = extract_bot_token(readable)
                                if raw_tok:
                                    tok = _encrypt_token(raw_tok)
                        except Exception:
                            pass
                        disk_bots[bid] = {
                            "bot_id":       bid,
                            "user_id":      int(uid_s),
                            "file_name":    prev.get("file_name", display_name),
                            "file_path":    found_fp,
                            "status":       "stopped",
                            "pid":          None,
                            "created":      prev.get("created", _now()),
                            "pending":      prev.get("pending", False),
                            "started_at":   None,
                            "bot_token":    prev.get("bot_token", tok),
                            "project_name": prev.get("project_name", ""),
                            "internal_pid": prev.get("internal_pid", 0),
                        }
                        log_cloud.debug("Loaded bot %s (user %s) from disk: %s", bid, uid_s, found_fp)

        log_cloud.debug("Disk scan complete: %d bot file(s) found in hosted_files/", len(disk_bots))

        local["bots"] = disk_bots

        cloud_users = restored.get("users", {})
        local["users"] = cloud_users
        local["bans"]  = restored.get("bans",  local.get("bans", []))
        local["codes"] = restored.get("codes", local.get("codes", {}))

        uid_to_bids: dict = {}
        for bid, brec in disk_bots.items():
            uid_to_bids.setdefault(str(brec["user_id"]), []).append(bid)

        files_found = sum(len(v) for v in uid_to_bids.values())
        if files_found == 0:
            for u in local["users"].values():
                u["bots"] = []
            log_cloud.debug("hosted_files/ is empty — starting fresh with no bots.")
        else:
            for uid_s, u in local["users"].items():
                u["bots"] = uid_to_bids.get(uid_s, [])

        cloud_settings = restored.get("settings", {})
        for k, v in cloud_settings.items():
            if k not in ("payment_qr",):   # payment_qr is a local file path
                local.setdefault("settings", {}).update({k: v})

        _write(local)

    user_count    = len(restored.get("users", {}))
    premium_count = sum(
        1 for u in restored.get("users", {}).values()
        if u.get("plan", "free") not in ("free",)
    )
    ban_count = len(restored.get("bans", []))

    _restore_stats.update({
        "files":   files_found,
        "users":   user_count,
        "premium": premium_count,
        "banned":  ban_count,
    })

    log_cloud.debug("Restored %d users (%d premium, %d banned) from cloud txt file",
                     user_count, premium_count, ban_count)

    _cloud_storage_msg_id = source_msg_id
    return True


_CLOUD_DEBOUNCE_SECS = 5
_cloud_debounce_task: Optional[asyncio.Task] = None

async def _cloud_debounced_save():
    await asyncio.sleep(_CLOUD_DEBOUNCE_SECS)
    await save_state()

def schedule_cloud_save():
    """
    Call this after any DB mutation to trigger a debounced cloud push.
    Safe to call from sync code — schedules a coroutine on the running loop.
    """
    global _cloud_debounce_task
    try:
        loop = asyncio.get_running_loop()
        if _cloud_debounce_task and not _cloud_debounce_task.done():
            _cloud_debounce_task.cancel()
        _cloud_debounce_task = loop.create_task(_cloud_debounced_save())
    except RuntimeError:
        pass  # No running loop yet (startup) — ignore


async def _cloud_hourly_backup(application):
    await asyncio.sleep(60)   # wait 1 min after startup before first backup
    while True:
        try:
            await _send_cloud_backup(application.bot)
        except Exception as e:
            log_cloud.error("Hourly backup error: %s", e)
        await asyncio.sleep(3600)   # every hour


def get_settings() -> dict:
    return _load()["settings"]

def upd_settings(kv: dict):
    d = _load()
    d["settings"].update(kv)
    _save(d)

def get_setting(key, default=None):
    return _load()["settings"].get(key, default)

def get_force_join_channels() -> list:
    """Return merged list: hardcoded channels first, then admin-added ones.
    Each item: {"title": str, "username": "@ch", "link": "url"}"""
    merged = []
    seen = set()
    for ch in HARDCODED_FJ_CHANNELS:
        uname = ch.get("username", "").lower()
        if uname and uname not in seen:
            merged.append(dict(ch))
            seen.add(uname)
    db_channels = get_setting("force_join_channels", [])
    if isinstance(db_channels, list):
        for ch in db_channels:
            uname = ch.get("username", "").lower()
            if uname and uname not in seen:
                entry = dict(ch)
                entry.setdefault("title", ch.get("username", "Channel"))
                merged.append(entry)
                seen.add(uname)
    return merged

def add_force_join_channel(username: str, link: str):
    add_force_join_channel_with_title(username, link, username)

def add_force_join_channel_with_title(username: str, link: str, title: str):
    d = _load()
    channels = d["settings"].setdefault("force_join_channels", [])
    for ch in channels:
        if ch.get("username", "").lower() == username.lower():
            ch["link"] = link
            ch["title"] = title
            _save(d)
            return
    channels.append({"username": username, "link": link, "title": title})
    _save(d)

def remove_force_join_channel(index: int):
    """Remove a channel from the admin-added list (NOT from hardcoded channels)."""
    d = _load()
    channels = d["settings"].get("force_join_channels", [])
    if 0 <= index < len(channels):
        channels.pop(index)
    d["settings"]["force_join_channels"] = channels
    _save(d)


def ensure_user(uid: int, username: str = "", first_name: str = "") -> dict:
    d = _load()
    k = str(uid)
    if k not in d["users"]:
        d["users"][k] = {
            "user_id": uid, "username": username, "first_name": first_name,
            "plan": "free", "expiry": None, "bots": [],
            "approval_override": None,
            "member_since": _now_ist().strftime("%d-%m-%Y"),
        }
        _save(d)
    else:
        changed = False
        u = d["users"][k]
        for field, val in [("username", username), ("first_name", first_name)]:
            if val and u.get(field) != val:
                u[field] = val
                changed = True
        for field, val in [("plan","free"),("expiry",None),("bots",[]),("approval_override",None)]:
            if field not in u:
                u[field] = val
                changed = True
        for legacy in ("joined",):
            if legacy in u:
                del u[legacy]
                changed = True
        if changed:
            _save(d)
    return d["users"][k]

def get_user(uid: int) -> Optional[dict]:
    return _load()["users"].get(str(uid))

def upd_user(uid: int, kv: dict):
    d = _load()
    k = str(uid)
    if k in d["users"]:
        d["users"][k].update(kv)
        _save(d)

def all_users() -> dict:
    return _load()["users"]

def check_expiry(uid: int):
    u = get_user(uid)
    if u and u.get("plan","free") not in ("free", "lifetime") and u.get("expiry"):
        try:
            # the plan at 00:00:01 on the expiry day, robbing the user of the day.
            if _now_ist().date() > _parse_dt(u["expiry"]).date():
                upd_user(uid, {"plan": "free", "expiry": None})
        except Exception:
            pass

def is_banned(uid: int) -> bool:
    return str(uid) in [str(b) for b in _load().get("bans", [])]

def ban_user(uid: int):
    d = _load()
    bans = [str(b) for b in d.get("bans", [])]
    if str(uid) not in bans:
        bans.append(str(uid))
    d["bans"] = bans
    _save(d)

def unban_user(uid: int):
    d = _load()
    d["bans"] = [str(b) for b in d.get("bans", []) if str(b) != str(uid)]
    _save(d)

def get_file_limit(uid: int) -> int:
    check_expiry(uid)
    u = get_user(uid)
    plan = u.get("plan","free") if u else "free"
    if plan not in PLANS:
        plan = "free"
    lim = PLANS[plan]["file_limit"]
    if lim == UNLIMITED_SENTINEL:
        return 999999  # effectively unlimited
    return lim

def get_run_limit(uid: int) -> int:
    check_expiry(uid)
    u = get_user(uid)
    plan = u.get("plan","free") if u else "free"
    if plan not in PLANS:
        plan = "free"
    lim = PLANS[plan]["run_limit"]
    if lim == UNLIMITED_SENTINEL:
        return 999999
    return lim

def is_unlimited(uid: int) -> bool:
    check_expiry(uid)
    u = get_user(uid)
    plan = u.get("plan","free") if u else "free"
    return PLANS.get(plan, {}).get("file_limit", 0) == UNLIMITED_SENTINEL

def get_ram_limit_mb(uid: int):
    """RAM ceiling (MB) for a user's plan, enforced per hosted bot.
    Returns None for unlimited plans (no cap to enforce).
    An admin-assigned custom_ram_mb override on the user record takes
    priority over the plan's ram_mb, on any plan including free."""
    check_expiry(uid)
    u = get_user(uid)
    custom = (u or {}).get("custom_ram_mb")
    if custom is not None:
        if custom == UNLIMITED_SENTINEL:
            return None
        return custom
    plan = u.get("plan","free") if u else "free"
    if plan not in PLANS:
        plan = "free"
    lim = PLANS[plan].get("ram_mb", PLANS["free"]["ram_mb"])
    if lim == UNLIMITED_SENTINEL:
        return None
    return lim

def bot_count(uid: int) -> int:
    """Count only bots that actually exist in the bots dict.
    Stale bot IDs restored from cloud (no matching bot record) are ignored
    so they don't block the user's file/slot quota on a fresh hosting."""
    d = _load()
    u = d["users"].get(str(uid))
    if not u:
        return 0
    return sum(1 for bid in u.get("bots", []) if bid in d["bots"])

def running_bot_count(uid: int) -> int:
    sync_statuses()
    return sum(1 for b in user_bots(uid) if b.get("status") == "running")

def give_subscription(uid: int, plan: str, days: int):
    if plan not in PLANS:
        plan = "free"
    if plan == "lifetime":
        expiry = None
    elif plan == "free" or days <= 0:
        expiry = None
    else:
        expiry = (_now_ist() + timedelta(days=days)).strftime("%d-%m-%Y")
    upd_user(uid, {"plan": plan, "expiry": expiry})

def needs_approval(uid: int) -> bool:
    u = get_user(uid)
    override = u.get("approval_override") if u else None
    if override is not None:
        return bool(override)
    if not get_setting("approval_required_all", True):
        return False
    plan = u.get("plan","free") if u else "free"
    if plan not in PLANS:
        plan = "free"
    return PLANS[plan].get("needs_approval", True)


def _next_internal_pid(uid: int) -> int:
    d = _load()
    k = str(uid)
    user_bids = d["users"].get(k, {}).get("bots", [])
    existing = [
        d["bots"][b].get("internal_pid", 0)
        for b in user_bids
        if b in d["bots"]
    ]
    return (max(existing) + 1) if existing else 1

def add_bot(uid: int, bid: str, name: str, path: str, pending: bool = False, bot_token: str = "", project_name: str = ""):
    d = _load()
    k = str(uid)
    user_bids = d["users"].get(k, {}).get("bots", [])
    existing_pids = [
        d["bots"][b].get("internal_pid", 0)
        for b in user_bids
        if b in d["bots"]
    ]
    internal_pid = (max(existing_pids) + 1) if existing_pids else 1
    d["bots"][bid] = {
        "bot_id": bid, "user_id": uid,
        "file_name": name, "file_path": path,
        "status": "stopped", "pid": None, "created": _now(),
        "pending": pending, "started_at": None,
        "bot_token": _encrypt_token(bot_token) if bot_token else "",
        "project_name": project_name,
        "internal_pid": internal_pid,
    }
    if k in d["users"] and bid not in d["users"][k].get("bots",[]):
        d["users"][k].setdefault("bots",[]).append(bid)
    _save(d)

def get_bot(bid: str) -> Optional[dict]:
    return _load()["bots"].get(bid)

def user_bots(uid: int) -> list:
    d = _load()
    k = str(uid)
    return [d["bots"][b] for b in d["users"].get(k,{}).get("bots",[]) if b in d["bots"]]

def all_bots() -> dict:
    return _load()["bots"]

def upd_bot(bid: str, kv: dict):
    d = _load()
    if bid in d["bots"]:
        d["bots"][bid].update(kv)
        _save(d)

def del_bot(bid: str):
    d = _load()
    b = d["bots"].get(bid)
    if b:
        k = str(b["user_id"])
        bots = d["users"].get(k,{}).get("bots",[])
        if bid in bots:
            bots.remove(bid)
        if k in d["users"]:
            d["users"][k]["bots"] = bots
        del d["bots"][bid]
        _save(d)

def transfer_bot_ownership(bid: str, new_uid: int) -> Tuple[bool, str]:
    """Transfer bot from current owner to new_uid."""
    d = _load()
    b = d["bots"].get(bid)
    if not b:
        return False, "Bot not found."
    old_uid_s = str(b["user_id"])
    new_uid_s = str(new_uid)
    if old_uid_s == new_uid_s:
        return False, "Already owned by this user."
    if new_uid_s not in d["users"]:
        return False, f"User {new_uid} not found in database."
    if old_uid_s in d["users"]:
        old_bots = d["users"][old_uid_s].get("bots", [])
        if bid in old_bots:
            old_bots.remove(bid)
        d["users"][old_uid_s]["bots"] = old_bots
    new_bots = d["users"][new_uid_s].get("bots", [])
    if bid not in new_bots:
        new_bots.append(bid)
    d["users"][new_uid_s]["bots"] = new_bots
    d["bots"][bid]["user_id"] = new_uid
    _save(d)
    return True, f"Bot transferred to user {new_uid}."


def save_code(code: str, plan: str, days: int, max_uses: int = 1):
    d = _load()
    d["codes"][code.upper()] = {
        "code": code.upper(), "plan": plan, "days": days,
        "uses": 0, "max_uses": max_uses,
        "used": False, "used_by": [], "created": _now(),
    }
    _save(d)

def code_exists(code: str) -> bool:
    return code.upper() in _load()["codes"]

def use_code(code: str, uid: int) -> Tuple[bool, str]:
    d = _load()
    c = d["codes"].get(code.upper())
    if not c:
        return False, "❌ <b>Iɴᴠᴀʟɪᴅ Cᴏᴅᴇ.</b> <b>Cʜᴇᴄᴋ Aɴᴅ Tʀʏ Aɢᴀɪɴ.</b>"
    max_uses = c.get("max_uses", 1)
    uses = c.get("uses", 0)
    if uses >= max_uses:
        return False, "❌ <b>Tʜɪꜱ Cᴏᴅᴇ Hᴀꜱ Rᴇᴀᴄʜᴇᴅ Iᴛꜱ Uꜱᴀɢᴇ Lɪᴍɪᴛ.</b>"
    if str(uid) in [str(x) for x in c.get("used_by", [])]:
        return False, "❌ <b>Yᴏᴜ Aʟʀᴇᴀᴅʏ Rᴇᴅᴇᴇᴍᴇᴅ Tʜɪꜱ Cᴏᴅᴇ.</b>"
    plan = c.get("plan","free")
    if plan not in PLANS:
        plan = "free"
    if plan == "lifetime":
        expiry = None
    else:
        expiry = (_now_ist() + timedelta(days=c["days"])).strftime("%d-%m-%Y")
    k = str(uid)
    if k in d["users"]:
        d["users"][k]["plan"]   = plan
        d["users"][k]["expiry"] = expiry
    c.setdefault("used_by",[]).append(uid)
    c["uses"] = uses + 1
    if c["uses"] >= max_uses:
        c["used"] = True
    _save(d)
    p = PLANS[plan]
    file_limit_display = "Uɴʟɪᴍɪᴛᴇᴅ ♾️" if p["file_limit"] == UNLIMITED_SENTINEL else str(p["file_limit"])
    ram_display = "Uɴʟɪᴍɪᴛᴇᴅ ♾️" if p.get("ram_mb", 0) == UNLIMITED_SENTINEL else f"{p.get('ram_mb', 0)} MB"
    duration_display = "Lɪꜰᴇᴛɪᴍᴇ ♾️" if plan == "lifetime" else f"{c['days']} Dᴀʏꜱ"
    return True, (
        f"✅ <b>Cᴏᴅᴇ Rᴇᴅᴇᴇᴍᴇᴅ Sᴜᴄᴄᴇꜱꜱꜰᴜʟʟʏ!</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"{p['emoji']} <b>Pʟᴀɴ:</b>     <b>{p['name']}</b>\n"
        f"📁 <b>Fɪʟᴇꜱ:</b>    <b>{file_limit_display}</b>\n"
        f"🧠 <b>RAM:</b>      <b>{ram_display}</b>\n"
        f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b> <b>{duration_display}</b>"
    )

def all_codes() -> dict:
    return _load()["codes"]


def get_stats() -> dict:
    d = _load()
    running = sum(1 for b in d["bots"].values() if b.get("status") == "running")
    premium = sum(1 for u in d["users"].values() if u.get("plan", "free") != "free")
    return {"users": len(d["users"]), "bots": len(d["bots"]), "running": running, "premium": premium}


def save_broadcast(broadcast_id: str, preview: str, sent_map: dict, failed_map: dict = None):
    d = _load()
    d.setdefault("broadcasts",[])
    rec = {"id": broadcast_id, "preview": preview[:80], "sent_at": _now(), "sent_map": sent_map}
    if failed_map:
        rec["failed_map"] = failed_map
    d["broadcasts"].append(rec)
    d["broadcasts"] = d["broadcasts"][-20:]
    _save(d)

def all_broadcasts() -> list:
    return _load().get("broadcasts", [])

def get_broadcast(broadcast_id: str) -> Optional[dict]:
    for b in _load().get("broadcasts", []):
        if b["id"] == broadcast_id:
            return b
    return None

def del_broadcast_record(broadcast_id: str):
    d = _load()
    d["broadcasts"] = [b for b in d.get("broadcasts",[]) if b["id"] != broadcast_id]
    _save(d)

def del_user(uid: int):
    """Remove a user from the main users DB and ban list."""
    d = _load()
    uid_s = str(uid)
    d["users"].pop(uid_s, None)
    d["bans"] = [b for b in d.get("bans", []) if str(b) != uid_s]
    _save(d)


def save_custom_message(msg_id: str, preview: str, chat_map: dict):
    d = _load()
    d.setdefault("custom_messages",[])
    d["custom_messages"].append({"id": msg_id, "preview": preview[:80], "sent_at": _now(), "chat_map": chat_map})
    d["custom_messages"] = d["custom_messages"][-20:]
    _save(d)

def all_custom_messages() -> list:
    return _load().get("custom_messages", [])

def get_custom_message(msg_id: str) -> Optional[dict]:
    for m in _load().get("custom_messages",[]):
        if m["id"] == msg_id:
            return m
    return None

def del_custom_message_record(msg_id: str):
    d = _load()
    d["custom_messages"] = [m for m in d.get("custom_messages",[]) if m["id"] != msg_id]
    _save(d)


def _bot_key_from_token(token: str) -> str:
    if not token or ":" not in token:
        return ""
    return token.split(":",1)[0].strip()

def _hbu_path(token: str) -> str:
    """Return the path to the per-bot user-list file in HOSTED_BOT_USERS_DIR.

    Each hosted bot gets its own JSON file keyed by the numeric bot-ID
    (the part before ':' in the token), which is stable and unique per bot.
    Separating these files from hosting_data.json means:
      • Hosting-bot users  (people who /start the HOSTING bot)  → hosting_data.json → d["users"]
      • Hosted-bot users   (people who /start each HOSTED bot)  → hosted_bot_users/<id>.json
    No mixing, no growing the central DB with millions of end-user IDs.
    """
    key = _bot_key_from_token(token) or "unknown"
    return os.path.join(HOSTED_BOT_USERS_DIR, f"{key}.json")

def _hbu_migrate_from_db() -> None:
    try:
        d = _load()
        old = d.pop("hosted_bot_users", {})
        if not old:
            return
        for key, ids in old.items():
            fpath = os.path.join(HOSTED_BOT_USERS_DIR, f"{key}.json")
            if not os.path.exists(fpath):
                existing: set = set()
            else:
                try:
                    with open(fpath) as f:
                        existing = {str(x) for x in json.load(f)}
                except Exception:
                    existing = set()
            merged = list(existing | {str(x) for x in ids})
            with open(fpath, "w") as f:
                json.dump(merged, f)
        _save(d)
        log.info("Migrated hosted_bot_users → %s (%d bot(s))", HOSTED_BOT_USERS_DIR, len(old))
    except Exception as e:
        log.warning("hosted_bot_users migration failed (non-fatal): %s", e)

def hosted_bot_users_list(token: str) -> list:
    """Return the list of user IDs who have interacted with the given HOSTED bot.

    NOTE: This is entirely separate from all_users() which returns hosting-bot users.
    Hosted-bot user lists are stored per-bot in HOSTED_BOT_USERS_DIR.
    """
    fpath = _hbu_path(token)
    try:
        with open(fpath) as f:
            raw = json.load(f)
        out = []
        for v in raw:
            try:
                out.append(int(v))
            except (TypeError, ValueError):
                continue
        return out
    except FileNotFoundError:
        return []
    except Exception:
        return []

def add_hosted_bot_users_bulk(token: str, user_ids):
    """Add user IDs to this hosted bot's user list (stored in HOSTED_BOT_USERS_DIR).

    Idempotent — duplicate IDs are silently ignored.
    Does NOT touch hosting_data.json or the hosting-bot user table.
    """
    if not token or ":" not in token:
        return
    fpath = _hbu_path(token)
    try:
        try:
            with open(fpath) as f:
                existing = {str(x) for x in json.load(f)}
        except FileNotFoundError:
            existing = set()
        before = len(existing)
        for u in user_ids:
            try:
                existing.add(str(int(u)))
            except (TypeError, ValueError):
                continue
        if len(existing) != before:
            with open(fpath, "w") as f:
                json.dump(list(existing), f)
    except Exception as e:
        log.warning("add_hosted_bot_users_bulk failed for token %s…: %s",
                    token[:8] if token else "?", e)

def add_hosted_bot_user(token: str, user_id: int):
    """Add a single user ID to this hosted bot's user list."""
    add_hosted_bot_users_bulk(token, [user_id])

def _encrypt_token(token: str) -> str:
    try:
        return _FERNET.encrypt(token.encode()).decode()
    except Exception:
        return token  # fallback: store plaintext if encryption fails

def _decrypt_token(raw: str) -> str:
    if not raw:
        return raw
    try:
        return _FERNET.decrypt(raw.encode()).decode()
    except Exception:
        return raw  # plaintext or wrong key — return as-is

def get_decrypted_bot_token(b: dict) -> str:
    """Get and decrypt the bot token from a bot record."""
    raw = b.get("bot_token", "") or ""
    return _decrypt_token(raw)

def store_bot_token_in_db(bid: str, token: str):
    if token:
        upd_bot(bid, {"bot_token": _encrypt_token(token)})


def add_payment_pending(uid: int, plan: str, screenshot_msg_id: int, chat_id: int):
    d = _load()
    d["payment_pending"][str(uid)] = {
        "uid": uid, "plan": plan,
        "screenshot_msg_id": screenshot_msg_id,
        "chat_id": chat_id,
        "created": _now(),
    }
    _save(d)

def get_payment_pending(uid: int) -> Optional[dict]:
    return _load()["payment_pending"].get(str(uid))

def del_payment_pending(uid: int):
    d = _load()
    d["payment_pending"].pop(str(uid), None)
    _save(d)

def all_payment_pending() -> dict:
    return _load().get("payment_pending", {})


# ════════════════════════════════════════════════════════════════════════
#  FAMPAY GATEWAY  —  auto-verified payments (UnknownxFam-gateway)
# ════════════════════════════════════════════════════════════════════════
#  Flow: create order → send QR → poll status API by order_id →
#        PAID  : activate plan, notify user + owner
#        15min : delete QR message, send "Payment Failed" message
# ════════════════════════════════════════════════════════════════════════
FAMPAY_BASE_URL = "https://unknownxfam-gateway.tech"
FAMPAY_KEY      = "UnknownNvrDie"
FAMPAY_UPI      = "piyusheditz@fam"

GW_FIRST_CHECK_DELAY = 5      # seconds after QR generation before the first status check
GW_POLL_INTERVAL     = 5      # seconds between status checks
GW_DEFAULT_TTL       = 900    # QR lifetime (s) if the API doesn't say — 15 min
GW_LATE_GRACE        = 300    # extra seconds after QR expiry in which a late payment is still honoured
                              # (15 min QR + 5 min grace = 20 min hard cap from order creation)
GW_QR_DIR            = os.path.join(BASE_DIR, "gateway_qr")
os.makedirs(GW_QR_DIR, exist_ok=True)

_gw_tasks: dict = {}          # order_id -> asyncio.Task (keeps a strong reference)


def _payment_mode() -> str:
    m = str(get_setting("payment_mode", "manual") or "manual").strip().lower()
    return "gateway" if m == "gateway" else "manual"


# ── order storage ───────────────────────────────────────────────────────
def gw_get_order(order_id: str) -> Optional[dict]:
    return _load().get("gateway_orders", {}).get(order_id)

def gw_all_orders() -> dict:
    return _load().get("gateway_orders", {})

def gw_save_order(order: dict):
    d = _load()
    d.setdefault("gateway_orders", {})[order["order_id"]] = order
    _save(d)

def gw_update_order(order_id: str, kv: dict) -> Optional[dict]:
    d = _load()
    o = d.setdefault("gateway_orders", {}).get(order_id)
    if not o:
        return None
    o.update(kv)
    _save(d)
    return o

def gw_prune_orders(max_age_days: int = 3):
    """Drop finished orders older than `max_age_days` so the DB stays small."""
    d = _load()
    orders = d.get("gateway_orders", {})
    cutoff = time.time() - max_age_days * 86400
    stale = [oid for oid, o in orders.items()
             if o.get("closed") and float(o.get("created_ts", 0)) < cutoff]
    if stale:
        for oid in stale:
            orders.pop(oid, None)
        _save(d)

def _gw_claim(order_id: str, new_status: str, allowed=("pending", "failed")) -> Optional[dict]:
    """Atomically move an order to `new_status` (no `await` in between, so two
    concurrent checks can never both activate the same payment)."""
    o = gw_get_order(order_id)
    if not o or o.get("closed") or o.get("status") not in allowed:
        return None
    return gw_update_order(order_id, {"status": new_status})


# ── HTTP helpers (blocking, always run via asyncio.to_thread) ───────────
_GW_HEADERS = {"User-Agent": "Mozilla/5.0 (UnknownXHosting)", "Accept": "application/json,*/*"}

def _gw_create_url(amount) -> str:
    return (f"{FAMPAY_BASE_URL}/gateway-api/{_urlparse.quote(FAMPAY_UPI, safe='')}/create_order.php"
            f"?amount={amount}&key={_urlparse.quote(FAMPAY_KEY, safe='')}")

def _gw_status_url(order_id: str) -> str:
    return (f"{FAMPAY_BASE_URL}/gateway-api/payment/status"
            f"?upi={_urlparse.quote(FAMPAY_UPI, safe='')}"
            f"&order_id={_urlparse.quote(order_id, safe='')}"
            f"&key={_urlparse.quote(FAMPAY_KEY, safe='')}")

def _gw_fetch_json_sync(url: str, timeout: int = 15) -> dict:
    req = _urlreq.Request(url, headers=_GW_HEADERS)
    try:
        with _urlreq.urlopen(req, timeout=timeout) as r:
            body = r.read()
    except _urlerr.HTTPError as e:
        body = e.read()          # the gateway may answer NOT_FOUND with a non-200 + JSON body
    data = json.loads(body.decode("utf-8", errors="ignore"))
    if not isinstance(data, dict):
        raise ValueError("unexpected gateway response")
    return data

async def _gw_api_get(url: str, timeout: int = 15) -> Optional[dict]:
    """Returns the parsed JSON, or None on any network/parse error
    (the URL is never logged — it contains the gateway key)."""
    try:
        return await asyncio.to_thread(_gw_fetch_json_sync, url, timeout)
    except Exception as e:
        log.warning("FamPay gateway request failed: %s", type(e).__name__)
        return None

def _gw_download_qr_sync(url: str, dest: str, timeout: int = 20):
    host = (_urlparse.urlparse(url).hostname or "").lower()
    if not url.startswith("https://") or not (host == "unknownxfam-gateway.tech" or host.endswith(".unknownxfam-gateway.tech")):
        raise ValueError("untrusted QR host")
    req = _urlreq.Request(url, headers=_GW_HEADERS)
    with _urlreq.urlopen(req, timeout=timeout) as r:
        data = r.read(5 * 1024 * 1024)
    if not (data.startswith(b"\x89PNG\r\n\x1a\n") or data.startswith(b"\xff\xd8\xff")):
        raise ValueError("QR download is not an image")
    with open(dest, "wb") as f:
        f.write(data)


# ── parsing / verdict helpers ───────────────────────────────────────────
def _gw_parse_amount(price_text: str):
    m = re.search(r"\d[\d,]*(?:\.\d+)?", str(price_text or ""))
    if not m:
        return None
    try:
        val = float(m.group().replace(",", ""))
    except ValueError:
        return None
    if val <= 0:
        return None
    return int(val) if float(val).is_integer() else round(val, 2)

def _gw_truthy(v) -> bool:
    return v is True or str(v).strip().lower() == "true"

def _gw_verdict(resp: Optional[dict], order: dict) -> str:
    """'paid' | 'mismatch' (paid but too little) | 'pending'."""
    if not isinstance(resp, dict):
        return "pending"
    if not (_gw_truthy(resp.get("success"))
            and _gw_truthy(resp.get("payment_received"))
            and str(resp.get("status", "")).strip().upper() == "PAID"):
        return "pending"
    if str(resp.get("successful", "true")).strip().lower().startswith("false"):
        return "pending"
    if str(resp.get("order_id", "")).strip().upper() != str(order.get("order_id", "")).strip().upper():
        return "pending"
    try:
        paid_amt = float(resp.get("amount"))
    except (TypeError, ValueError):
        paid_amt = None
    if paid_amt is not None and paid_amt + 0.009 < float(order.get("amount", 0)):
        return "mismatch"
    return "paid"

def _gw_money(amount) -> str:
    try:
        return f"₹{float(amount):g}"
    except Exception:
        return f"₹{amount}"

def _gw_ist_clock(ts: float) -> str:
    return datetime.fromtimestamp(ts, _IST).strftime("%I:%M %p IST")


# ── plan activation ─────────────────────────────────────────────────────
def _gw_activate_plan(uid: int, plan_key: str):
    """Activate `plan_key` for `uid`. Returns (plan_dict, duration_text)."""
    all_pl = get_all_plans()
    pl = all_pl.get(plan_key) or PLANS.get("baby")
    if plan_key == "lifetime":
        give_subscription(uid, "lifetime", 0)
        return pl, "Lɪꜰᴇᴛɪᴍᴇ ♾️ — Nᴇᴠᴇʀ Exᴘɪʀᴇꜱ"
    try:
        days = int(pl.get("duration_days", 30) or 30)
    except (TypeError, ValueError):
        days = 30
    if plan_key in PLANS:
        give_subscription(uid, plan_key, days)
    else:  # admin-created custom plan
        expiry = (_now_ist() + timedelta(days=days)).strftime("%d-%m-%Y")
        upd_user(uid, {"plan": plan_key, "expiry": expiry})
    return pl, f"{days} Dᴀʏꜱ"


# ── message helpers ─────────────────────────────────────────────────────
def _gw_qr_caption(o: dict) -> str:
    pl = get_all_plans().get(o["plan"], {})
    left_min = max(1, int(round((float(o["expires_ts"]) - time.time()) / 60)))
    return bold_plain(
        f"💳 <b>Pᴀʏᴍᴇɴᴛ — {pl.get('emoji', '📦')} {h(pl.get('name', o['plan']))}</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"💰 <b>Aᴍᴏᴜɴᴛ:</b> <b>{_gw_money(o['amount'])}</b>\n"
        f"📲 <b>UPI ID:</b> <code>{h(o['upi_id'])}</code>\n"
        f"🧾 <b>Oʀᴅᴇʀ ID:</b> <code>{h(o['order_id'])}</code>\n"
        f"⏳ <b>Tɪᴍᴇ Lᴇꜰᴛ:</b> <b>{left_min} Mɪɴ</b> <b>(Tɪʟʟ</b> {_gw_ist_clock(o['expires_ts'])}<b>)</b>\n\n"
        f"<b>Sᴛᴇᴘꜱ:</b>\n"
        f"<b>1️⃣ Sᴄᴀɴ Tʜᴇ QR (Oʀ Pᴀʏ Tᴏ Tʜᴇ UPI ID Wɪᴛʜ Tʜᴇ Oʀᴅᴇʀ ID Aꜱ Nᴏᴛᴇ)</b>\n"
        f"<b>2️⃣ Pᴀʏ Exᴀᴄᴛʟʏ</b> <b>{_gw_money(o['amount'])}</b>\n"
        f"<b>3️⃣ Tᴀᴘ</b> <b>✅ I Hᴀᴠᴇ Pᴀɪᴅ</b>\n\n"
        f"<b>⚡ Aᴜᴛᴏ-ᴠᴇʀɪꜰɪᴇᴅ Iɴ Sᴇᴄᴏɴᴅꜱ — Nᴏ Sᴄʀᴇᴇɴꜱʜᴏᴛ Nᴇᴇᴅᴇᴅ.</b>"
    )

def _gw_qr_kb(order_id: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("✅ I Hᴀᴠᴇ Pᴀɪᴅ",   callback_data=f"gw_paid_{order_id}", style="success")],
        [InlineKeyboardButton("🏠 Bᴀᴄᴋ Tᴏ Hᴏᴍᴇ",  callback_data=f"gw_home_{order_id}", style="primary")],
    ])

async def _gw_delete_qr_message(bot, o: dict):
    if o.get("qr_msg_id") and o.get("chat_id"):
        try:
            await bot.delete_message(chat_id=int(o["chat_id"]), message_id=int(o["qr_msg_id"]))
        except Exception:
            pass

def _gw_cleanup_qr_file(o: dict):
    p = o.get("qr_path")
    if p:
        try:
            os.remove(p)
        except OSError:
            pass

async def _gw_send_qr(bot, o: dict) -> Optional[int]:
    """Send the QR photo (local file → remote URL → plain text fallback).
    Returns the sent message id."""
    caption, kb = _gw_qr_caption(o), _gw_qr_kb(o["order_id"])
    chat_id = int(o["chat_id"])
    if o.get("qr_path") and os.path.exists(o["qr_path"]):
        try:
            with open(o["qr_path"], "rb") as f:
                m = await bot.send_photo(chat_id=chat_id, photo=f, caption=caption,
                                         parse_mode=ParseMode.HTML, reply_markup=kb)
            return m.message_id
        except Exception as e:
            log.warning("gateway QR send (file) failed: %s", e)
    if o.get("qr_url"):
        try:
            m = await bot.send_photo(chat_id=chat_id, photo=o["qr_url"], caption=caption,
                                     parse_mode=ParseMode.HTML, reply_markup=kb)
            return m.message_id
        except Exception as e:
            log.warning("gateway QR send (url) failed: %s", e)
    try:
        m = await bot.send_message(chat_id=chat_id, text=caption, parse_mode=ParseMode.HTML, reply_markup=kb)
        return m.message_id
    except Exception as e:
        log.warning("gateway QR send (text) failed: %s", e)
        return None


# ── finalizers ──────────────────────────────────────────────────────────
async def _gw_finalize_paid(bot, order_id: str, resp: dict) -> bool:
    prev = gw_get_order(order_id)
    was_late = bool(prev and prev.get("status") == "failed")
    o = _gw_claim(order_id, "verified")
    if not o:
        return False
    uid = int(o["uid"])
    pl, duration_msg = _gw_activate_plan(uid, o["plan"])
    gw_update_order(order_id, {
        "closed": True, "verified_ts": time.time(),
        "txn_id": str(resp.get("transaction_id") or ""),
    })
    await _gw_delete_qr_message(bot, o)
    _gw_cleanup_qr_file(o)

    late_note = ("\n\n<b>ℹ️ Yᴏᴜʀ Pᴀʏᴍᴇɴᴛ Lᴀɴᴅᴇᴅ Jᴜꜱᴛ Aꜰᴛᴇʀ Tʜᴇ QR Tɪᴍᴇᴅ Oᴜᴛ — Iᴛ Wᴀꜱ Sᴛɪʟʟ Vᴇʀɪꜰɪᴇᴅ.</b>"
                 if was_late else "")
    try:
        await bot.send_message(
            chat_id=uid,
            text="<blockquote>" + bold_plain(
                f"<b><i>Pᴀʏᴍᴇɴᴛ Vᴇʀɪꜰɪᴇᴅ ✅</i></b>\n"
                f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"{pl.get('emoji', '📦')} <b>Pʟᴀɴ:</b> <b>{h(pl.get('name', o['plan']))}</b>\n"
                f"💰 <b>Aᴍᴏᴜɴᴛ:</b> <b>{_gw_money(o['amount'])}</b>\n"
                f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b> <b>{h(duration_msg)}</b>\n"
                f"🧾 <b>Oʀᴅᴇʀ ID:</b> <code>{h(order_id)}</code>\n\n"
                f"<b>🎉 Yᴏᴜʀ Pʟᴀɴ Iꜱ Nᴏᴡ Aᴄᴛɪᴠᴇ! Eɴᴊᴏʏ Pʀᴇᴍɪᴜᴍ Hᴏꜱᴛɪɴɢ!</b>"
                f"{late_note}"
            ) + "</blockquote>",
            parse_mode=ParseMode.HTML,
        )
    except Exception as e:
        log.warning("gateway: could not notify user %s: %s", uid, e)

    u = get_user(uid)
    lines = [
        f"{bi_quote('Payment Verified ✅')}",
        "🌟 <b>Pʟᴀɴ Aᴄᴛɪᴠᴀᴛᴇᴅ — FᴀᴍPᴀʏ Gᴀᴛᴇᴡᴀʏ</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"👤 <b>Uꜱᴇʀ:</b> {h(user_display(str(uid), u))}",
        f"🆔 <b>ID:</b> <code>{uid}</code>",
        f"{pl.get('emoji', '📦')} <b>Pʟᴀɴ:</b> <b>{h(pl.get('name', o['plan']))}</b>",
        f"💰 <b>Aᴍᴏᴜɴᴛ:</b> <b>{_gw_money(o['amount'])}</b>",
        f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b> <b>{h(duration_msg)}</b>",
        f"🧾 <b>Oʀᴅᴇʀ ID:</b> <code>{h(order_id)}</code>",
    ]
    if resp.get("payment_id"):
        lines.append(f"🪪 <b>Pᴀʏᴍᴇɴᴛ ID:</b> <code>{h(resp['payment_id'])}</code>")
    if resp.get("transaction_id"):
        lines.append(f"🔖 <b>Txɴ ID:</b> <code>{h(resp['transaction_id'])}</code>")
    if resp.get("received_from"):
        lines.append(f"🙋 <b>Rᴇᴄᴇɪᴠᴇᴅ Fʀᴏᴍ:</b> <b>{h(resp['received_from'])}</b>")
    paid_at = resp.get("payment_time") or resp.get("date")
    if paid_at:
        lines.append(f"🕐 <b>Pᴀɪᴅ Aᴛ:</b> <b>{h(paid_at)}</b>")
    lines.append("")
    lines.append("<b>✅ Pʟᴀɴ Aᴄᴛɪᴠᴀᴛᴇᴅ Aᴜᴛᴏᴍᴀᴛɪᴄᴀʟʟʏ — Nᴏ Aᴄᴛɪᴏɴ Nᴇᴇᴅᴇᴅ.</b>")
    if was_late:
        lines.append("<b>ℹ️ Pᴀɪᴅ Jᴜꜱᴛ Aꜰᴛᴇʀ QR Exᴘɪʀʏ (Iɴꜱɪᴅᴇ Tʜᴇ Gʀᴀᴄᴇ Wɪɴᴅᴏᴡ).</b>")
    for admin_id in ADMIN_IDS:
        try:
            await bot.send_message(chat_id=admin_id, text=bold_plain("\n".join(lines)), parse_mode=ParseMode.HTML)
        except Exception:
            pass
    return True

async def _gw_finalize_mismatch(bot, order_id: str, resp: dict) -> bool:
    """Paid, but less than the plan price → never auto-activate; hand to the owner."""
    o = _gw_claim(order_id, "mismatch")
    if not o:
        return False
    uid = int(o["uid"])
    gw_update_order(order_id, {"closed": True})
    await _gw_delete_qr_message(bot, o)
    _gw_cleanup_qr_file(o)
    pl = get_all_plans().get(o["plan"], {})
    add_payment_pending(uid, o["plan"], 0, int(o["chat_id"]))   # lets the owner Verify/Deny via the normal review flow
    try:
        await bot.send_message(
            chat_id=uid,
            text=bold_plain(
                f"⚠️ <b>Pᴀʏᴍᴇɴᴛ Aᴍᴏᴜɴᴛ Mɪꜱᴍᴀᴛᴄʜ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"🧾 <b>Oʀᴅᴇʀ ID:</b> <code>{h(order_id)}</code>\n"
                f"💰 <b>Rᴇǫᴜɪʀᴇᴅ:</b> <b>{_gw_money(o['amount'])}</b>\n"
                f"💸 <b>Rᴇᴄᴇɪᴠᴇᴅ:</b> <b>{_gw_money(resp.get('amount', 0))}</b>\n\n"
                f"<b>Tʜᴇ Oᴡɴᴇʀ Hᴀꜱ Bᴇᴇɴ Aʟᴇʀᴛᴇᴅ Aɴᴅ Wɪʟʟ Rᴇᴠɪᴇᴡ Iᴛ.\n"
                f"Cᴏɴᴛᴀᴄᴛ @{DEVELOPER_USERNAME} Wɪᴛʜ Yᴏᴜʀ Oʀᴅᴇʀ ID.</b>"
            ),
            reply_markup=kb_main(), parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass
    for admin_id in ADMIN_IDS:
        try:
            await bot.send_message(
                chat_id=admin_id,
                text=bold_plain(
                    f"⚠️ <b>Gᴀᴛᴇᴡᴀʏ Pᴀʏᴍᴇɴᴛ — Aᴍᴏᴜɴᴛ Mɪꜱᴍᴀᴛᴄʜ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"👤 <b>Uꜱᴇʀ:</b> {h(user_display(str(uid), get_user(uid)))} <b>(</b><code>{uid}</code><b>)</b>\n"
                    f"{pl.get('emoji', '📦')} <b>Pʟᴀɴ:</b> <b>{h(pl.get('name', o['plan']))}</b>\n"
                    f"💰 <b>Rᴇǫᴜɪʀᴇᴅ:</b> {_gw_money(o['amount'])}  <b>•</b>  <b>Rᴇᴄᴇɪᴠᴇᴅ:</b> {_gw_money(resp.get('amount', 0))}\n"
                    f"🧾 <b>Oʀᴅᴇʀ ID:</b> <code>{h(order_id)}</code>\n\n"
                    f"<b>Nᴏᴛ Aᴜᴛᴏ-ᴀᴄᴛɪᴠᴀᴛᴇᴅ. Vᴇʀɪꜰʏ Oʀ Dᴇɴʏ Bᴇʟᴏᴡ.</b>"
                ),
                reply_markup=InlineKeyboardMarkup([[
                    InlineKeyboardButton("✅ Vᴇʀɪꜰʏ", callback_data=f"adm_pay_verify_{uid}", style="success"),
                    InlineKeyboardButton("❌ Dᴇɴʏ",   callback_data=f"adm_pay_deny_{uid}",   style="danger"),
                ]]),
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass
    return True

async def _gw_mark_failed(bot, order_id: str):
    """15 min elapsed without payment: mark Failed, delete the QR message,
    tell the user (unless they already left the screen)."""
    o = _gw_claim(order_id, "failed", allowed=("pending",))
    if not o:
        return
    await _gw_delete_qr_message(bot, o)
    if o.get("left"):
        return
    pl = get_all_plans().get(o["plan"], {})
    try:
        await bot.send_message(
            chat_id=int(o["uid"]),
            text=bold_plain(
                f"❌ <b>Pᴀʏᴍᴇɴᴛ Fᴀɪʟᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"⏰ <b>QR Exᴘɪʀᴇᴅ</b> <b>— Nᴏ Pᴀʏᴍᴇɴᴛ Wᴀꜱ Rᴇᴄᴇɪᴠᴇᴅ Iɴ Tɪᴍᴇ.</b>\n\n"
                f"{pl.get('emoji', '📦')} <b>Pʟᴀɴ:</b> <b>{h(pl.get('name', o['plan']))}</b>\n"
                f"💰 <b>Aᴍᴏᴜɴᴛ:</b> <b>{_gw_money(o['amount'])}</b>\n"
                f"🧾 <b>Oʀᴅᴇʀ ID:</b> <code>{h(order_id)}</code>\n\n"
                f"<b>Aʟʀᴇᴀᴅʏ Pᴀɪᴅ? Cᴏɴᴛᴀᴄᴛ @{DEVELOPER_USERNAME} Wɪᴛʜ Yᴏᴜʀ Oʀᴅᴇʀ ID.\n"
                f"Oᴛʜᴇʀᴡɪꜱᴇ Tᴀᴘ 🔄 Tʀʏ Aɢᴀɪɴ Fᴏʀ A Fʀᴇꜱʜ QR.</b>"
            ),
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔄 Tʀʏ Aɢᴀɪɴ", callback_data=f"buy_plan_{o['plan']}", style="success")],
                [InlineKeyboardButton("🏠 Hᴏᴍᴇ",      callback_data="home", style="primary")],
            ]),
            parse_mode=ParseMode.HTML,
        )
    except Exception as e:
        log.warning("gateway: could not send expiry message: %s", e)


# ── background watcher ──────────────────────────────────────────────────
async def _gw_check_and_handle(bot, order_id: str) -> str:
    """One status check. Returns 'paid' | 'mismatch' | 'pending'."""
    o = gw_get_order(order_id)
    if not o or o.get("closed"):
        return "pending"
    resp = await _gw_api_get(_gw_status_url(order_id))
    verdict = _gw_verdict(resp, o)
    if verdict == "paid":
        await _gw_finalize_paid(bot, order_id, resp)
    elif verdict == "mismatch":
        await _gw_finalize_mismatch(bot, order_id, resp)
    return verdict

async def _gw_watch_order(bot, order_id: str):
    try:
        o = gw_get_order(order_id)
        if not o:
            return
        await asyncio.sleep(max(0.0, float(o["created_ts"]) + GW_FIRST_CHECK_DELAY - time.time()))
        while True:
            o = gw_get_order(order_id)
            if not o or o.get("closed") or o.get("status") not in ("pending", "failed"):
                return
            if time.time() >= float(o["hard_deadline"]):
                gw_update_order(order_id, {"closed": True})
                _gw_cleanup_qr_file(o)
                if o.get("status") == "pending":      # safety net — should already be failed
                    await _gw_mark_failed(bot, order_id)
                return
            verdict = await _gw_check_and_handle(bot, order_id)
            if verdict in ("paid", "mismatch"):
                return
            o = gw_get_order(order_id)
            if o and o.get("status") == "pending" and time.time() >= float(o["expires_ts"]):
                await _gw_mark_failed(bot, order_id)
            await asyncio.sleep(GW_POLL_INTERVAL)
    except asyncio.CancelledError:
        raise
    except Exception:
        log.warning("gateway watcher crashed for %s:\n%s", order_id, traceback.format_exc())
    finally:
        _gw_tasks.pop(order_id, None)

def _gw_start_watch(bot, order_id: str):
    t = _gw_tasks.get(order_id)
    if t and not t.done():
        return
    _gw_tasks[order_id] = asyncio.create_task(_gw_watch_order(bot, order_id))

async def _gw_resume_orders(bot):
    """After a restart, keep watching every order that is still inside its window."""
    now = time.time()
    for oid, o in list(gw_all_orders().items()):
        if o.get("closed") or o.get("status") not in ("pending", "failed"):
            continue
        if now >= float(o.get("hard_deadline", 0)):
            gw_update_order(oid, {"closed": True})
            _gw_cleanup_qr_file(o)
            continue
        _gw_start_watch(bot, oid)


_procs: dict = {}
PIP_ERRORS: dict = {}


_RT_FD_WARN_THRESHOLD  = 250    # open file-descriptor count → warning log
_RT_FD_KILL_THRESHOLD  = 450    # open file-descriptor count → kill bot
_RT_SCAN_INTERVAL_SECS = 10     # watchdog poll interval (seconds)

_RT_SENSITIVE_PREFIXES = (
    "/root",
    "/home",
    BASE_DIR,           # The hosting-platform root — note: bot_dir IS inside here,
                        # so the allowed-prefix check runs first and wins.
)

_RT_ALLOWED_PREFIXES = (
    os.path.realpath(BOT_DATA_DIR),     # bot workspaces
    os.path.realpath(PIP_TARGET_DIR),   # pip packages
    os.path.realpath(LOGS_DIR),         # the bot's own inherited stdout/stderr log file
    "/usr",
    "/lib",
    "/lib64",
    "/tmp",
    "/proc/self",
    "/dev",
)

_watchdog_stop: dict = {}

_RT_RESTART_COOLDOWN = 10   # base cooldown (seconds) before the first restart
_RT_MAX_BACKOFF_SECS = 300  # exponential backoff cap: 10 → 20 → 40 → … → 300 s
_RT_RESTART_WINDOW   = 300  # rolling window (seconds); crashes older than this reset the backoff counter

_restart_counts: dict = {}


def _rt_kill_bot(bid: str, pid: int, reason: str) -> None:
    _sec_event("RUNTIME_KILL", reason, filename=bid)
    for sig in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(os.getpgid(pid), sig)
            break
        except Exception:
            try:
                os.kill(pid, sig)
                break
            except Exception:
                pass
    try:
        upd_bot(bid, {"status": "error", "pid": None})
    except Exception:
        pass
    try:
        lp = _log_path(bid)
        with open(lp, "a", encoding="utf-8") as lf:
            lf.write(
                f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] "
                f"── [SECURITY WATCHDOG] Bot killed: {reason} ──\n"
            )
    except Exception:
        pass


def _watchdog_thread(
    bid: str,
    pid: int,
    bot_dir: str,
    stop_evt: threading.Event,
    own_hosted_dir: Optional[str] = None,
) -> None:
    """
    Background daemon thread that monitors a running bot process for suspicious
    runtime behaviour and kills it automatically if thresholds are breached.

    Monitored conditions:
      • Excessive open file descriptors (>250 warns, >450 kills)
      • Open files outside the bot's allowed directory tree (kills immediately)
      • Files opened inside sensitive host paths (/root, /home, BASE_DIR)

    `own_hosted_dir`, when given, is THIS bot's own subfolder under
    HOSTED_FILES_DIR (i.e. HOSTED_FILES_DIR/<uid>/<bid>) — never the shared
    HOSTED_FILES_DIR root and never another bot's folder. Some bots resolve
    relative data paths (e.g. "data/bot.db") against the folder their script
    was uploaded to rather than the BOT_DATA_DIR cwd, so that one folder is
    whitelisted in addition to bot_dir — nothing broader.

    The watchdog uses psutil when available for richer data and falls back to
    reading /proc/<pid>/fd via os.listdir (Linux only, no extra deps required).
    """
    real_bot_dir = os.path.realpath(bot_dir)
    allowed = _RT_ALLOWED_PREFIXES + (real_bot_dir,)
    if own_hosted_dir:
        real_own_hosted_dir = os.path.realpath(own_hosted_dir)
        # Guard against a bad/empty join ever whitelisting all of HOSTED_FILES_DIR.
        _real_hosted_root = os.path.realpath(HOSTED_FILES_DIR)
        if real_own_hosted_dir != _real_hosted_root and real_own_hosted_dir.startswith(_real_hosted_root + os.sep):
            allowed = allowed + (real_own_hosted_dir,)

    while not stop_evt.wait(timeout=_RT_SCAN_INTERVAL_SECS):
        try:
            if not _alive(pid):
                # itself triggered the termination (stop_evt already set).
                if not stop_evt.is_set():
                    threading.Thread(
                        target=_auto_restart_bot,
                        args=(bid,),
                        daemon=True,
                        name=f"autorestart-{bid[:8]}",
                    ).start()
                break   # Watchdog thread exits regardless

            try:
                fd_dir = f"/proc/{pid}/fd"
                fd_count = len(os.listdir(fd_dir))
            except (PermissionError, FileNotFoundError, OSError):
                fd_count = 0

            if fd_count >= _RT_FD_KILL_THRESHOLD:
                _sec_event(
                    "RUNTIME_FD_KILL",
                    f"fd_count={fd_count} >= {_RT_FD_KILL_THRESHOLD}",
                    filename=bid,
                )
                _rt_kill_bot(bid, pid, f"excessive open file descriptors ({fd_count})")
                break

            if fd_count >= _RT_FD_WARN_THRESHOLD:
                _sec_event(
                    "RUNTIME_FD_WARN",
                    f"fd_count={fd_count} >= {_RT_FD_WARN_THRESHOLD}",
                    filename=bid,
                )

            if _PSUTIL:
                try:
                    proc = _psutil.Process(pid)
                    open_files = proc.open_files()
                    for of in open_files:
                        fpath = os.path.realpath(of.path)
                        if any(fpath.startswith(a) for a in allowed):
                            continue
                        if any(fpath.startswith(s) for s in _RT_SENSITIVE_PREFIXES):
                            _sec_event(
                                "RUNTIME_FILE_ESCAPE",
                                f"pid={pid} opened restricted path={fpath!r}",
                                filename=bid,
                            )
                            _rt_kill_bot(
                                bid, pid,
                                f"opened restricted host path: {fpath!r}",
                            )
                            return   # Watchdog exits after kill
                        _sec_event(
                            "RUNTIME_FILE_SUSPICIOUS",
                            f"pid={pid} unexpected open file={fpath!r}",
                            filename=bid,
                        )
                except (_psutil.NoSuchProcess, _psutil.AccessDenied):
                    break   # Process gone or unreadable
                except Exception as e:
                    _sec_event("WATCHDOG_PSUTIL_ERROR", str(e), filename=bid)

            else:
                try:
                    maps_path = f"/proc/{pid}/maps"
                    with open(maps_path, "r", errors="ignore") as mf:
                        for line in mf:
                            parts = line.split()
                            if len(parts) >= 6 and parts[5].startswith("/"):
                                fpath = os.path.realpath(parts[5])
                                if any(fpath.startswith(a) for a in allowed):
                                    continue
                                if any(fpath.startswith(s) for s in _RT_SENSITIVE_PREFIXES):
                                    _sec_event(
                                        "RUNTIME_MAPS_ESCAPE",
                                        f"pid={pid} mmap={fpath!r}",
                                        filename=bid,
                                    )
                except (PermissionError, FileNotFoundError, OSError):
                    pass
                except Exception as e:
                    _sec_event("WATCHDOG_MAPS_ERROR", str(e), filename=bid)

        except Exception as e:
            _sec_event("WATCHDOG_LOOP_ERROR", str(e), filename=bid)

    stop_evt.set()   # Mark as done regardless of exit path


def _start_watchdog(bid: str, pid: int, bot_dir: str, own_hosted_dir: Optional[str] = None) -> None:
    _stop_watchdog(bid)   # Stop any stale watchdog for this bid first
    evt = threading.Event()
    _watchdog_stop[bid] = evt
    t = threading.Thread(
        target=_watchdog_thread,
        args=(bid, pid, bot_dir, evt, own_hosted_dir),
        daemon=True,
        name=f"watchdog-{bid[:8]}",
    )
    t.start()
    _sec_event(
        "WATCHDOG_STARTED",
        f"pid={pid} bot_dir={bot_dir!r} own_hosted_dir={own_hosted_dir!r}",
        filename=bid,
    )


def _stop_watchdog(bid: str) -> None:
    evt = _watchdog_stop.pop(bid, None)
    if evt:
        evt.set()


def _auto_restart_bot(bid: str) -> None:
    """
    Called from the watchdog thread when a bot process dies naturally
    (not killed by the security watchdog).  Restarts the bot automatically
    with NO hard limit — bots run forever until manually stopped.

    Backoff schedule (exponential, capped at _RT_MAX_BACKOFF_SECS):
        attempt 1 →  10 s
        attempt 2 →  20 s
        attempt 3 →  40 s
        attempt 4 →  80 s
        attempt 5 → 160 s
        attempt 6+ → 300 s  (cap)

    The consecutive-crash counter resets after _RT_RESTART_WINDOW seconds of
    stable running, so a bot that recovers and runs fine for >5 min will get
    the base 10-second delay on the next crash.

    Restarts stop only when:
      • The user manually stops the bot (proc_stop sets status "manually_stopped")
      • The host bot process itself goes offline
    """
    now  = time.time()
    info = _restart_counts.get(bid, {"count": 0, "first_ts": now})

    # the bot has been stable; reset backoff to give it a clean slate.
    if now - info.get("first_ts", now) > _RT_RESTART_WINDOW:
        info = {"count": 0, "first_ts": now}

    try:
        b = get_bot(bid)
        if b and b.get("status") == "manually_stopped":
            _restart_counts.pop(bid, None)
            return
    except Exception:
        pass

    info["count"] += 1
    if info["count"] == 1:
        info["first_ts"] = now       # anchor the window on the first crash
    _restart_counts[bid] = info
    attempt = info["count"]

    delay = min(_RT_RESTART_COOLDOWN * (2 ** (attempt - 1)), _RT_MAX_BACKOFF_SECS)

    _sec_event(
        "AUTORESTART_SCHEDULED",
        f"attempt={attempt} backoff={delay}s",
        filename=bid,
    )
    try:
        with open(_log_path(bid), "a", encoding="utf-8") as lf:
            lf.write(
                f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] "
                f"── [AUTO-RESTART] 🔄 Attempt {attempt} —"
                f" restarting in {delay}s… ──\n"
            )
    except Exception:
        pass

    time.sleep(delay)

    try:
        b = get_bot(bid)
        if b and b.get("status") == "manually_stopped":
            _restart_counts.pop(bid, None)
            return
    except Exception:
        pass

    ok, msg = proc_start(bid)
    clean = re.sub(r"<[^<]+?>", "", msg)[:160]

    if ok:
        _sec_event("AUTORESTART_SUCCESS", f"attempt={attempt}", filename=bid)
        try:
            with open(_log_path(bid), "a", encoding="utf-8") as lf:
                lf.write(
                    f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] "
                    f"── [AUTO-RESTART] ✅ Bot restarted successfully"
                    f" (attempt {attempt}, backoff was {delay}s) ──\n"
                )
        except Exception:
            pass
    else:
        _sec_event(
            "AUTORESTART_FAILED",
            f"attempt={attempt} reason={clean!r}",
            filename=bid,
        )
        try:
            with open(_log_path(bid), "a", encoding="utf-8") as lf:
                lf.write(
                    f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] "
                    f"── [AUTO-RESTART] ❌ Attempt {attempt} failed: {clean}"
                    f" — will retry automatically… ──\n"
                )
        except Exception:
            pass
        # so schedule the next attempt directly from here.
        threading.Thread(
            target=_auto_restart_bot,
            args=(bid,),
            daemon=True,
            name=f"autorestart-{bid[:8]}",
        ).start()


MODULE_PACKAGE_MAP = {
      "PIL":           "Pillow",
      "cv2":           "opencv-python",
      "telegram":      "python-telegram-bot",
      "pyrogram":      "pyrogram",
      "telethon":      "telethon",
      "aiogram":       "aiogram",
      "pytgcalls":     "__NO_DEPS__pytgcalls",
      "tgcalls":       "__SKIP__",
      "Crypto":        "pycryptodome",
      "cryptography":  "cryptography",
      "tgcrypto":      "tgcrypto",
      "dotenv":        "python-dotenv",
      "yaml":          "PyYAML",
      "bs4":           "beautifulsoup4",
      "sklearn":       "scikit-learn",
      "aiohttp":       "aiohttp",
      "httpx":         "httpx",
      "requests":      "requests",
      "flask":         "flask",
      "fastapi":       "fastapi",
      "uvicorn":       "uvicorn",
      "starlette":     "starlette",
      "motor":         "motor",
      "pymongo":       "pymongo",
      "redis":         "redis",
      "psutil":        "psutil",
      "qrcode":        "qrcode[pil]",
      "barcode":       "python-barcode",
      "pydantic":      "pydantic",
      "apscheduler":   "APScheduler",
      "cachetools":    "cachetools",
      "dateutil":      "python-dateutil",
  }

  # has no PyPI wheel).

TOKEN_REGEX = re.compile(r"\b(\d{6,12}:[A-Za-z0-9_-]{30,})\b")

def extract_bot_token(filepath: str) -> Optional[str]:
    try:
        if not filepath or not os.path.exists(filepath):
            return None
        with open(filepath, "r", encoding="utf-8", errors="ignore") as f:
            content = f.read(200_000)
        m = TOKEN_REGEX.search(content)
        return m.group(1) if m else None
    except Exception:
        return None

def scan_file_for_token(filepath: str) -> Tuple[bool, str]:
    if not filepath or not os.path.exists(filepath):
        return False, "❌ <b>Eʀʀᴏʀ Iɴ Yᴏᴜʀ Fɪʟᴇ</b> <b>— Fɪʟᴇ Nᴏᴛ Fᴏᴜɴᴅ Oɴ Sᴇʀᴠᴇʀ.</b>\n<b>Cʜᴇᴄᴋ Lᴏɢꜱ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>"
    ext = file_ext(filepath)
    if ext not in ALLOWED_EXTENSIONS:
        return False, f"❌ <b>Eʀʀᴏʀ Iɴ Yᴏᴜʀ Fɪʟᴇ</b> <b>— Uɴꜱᴜᴘᴘᴏʀᴛᴇᴅ Tʏᴘᴇ</b> <code>{h(ext)}</code><b>.</b>\n<b>Cʜᴇᴄᴋ Lᴏɢꜱ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>"
    if ext == ".py":
        token = extract_bot_token(filepath)
        return True, token or ""
    return True, ""

def _alive(pid: int) -> bool:
    """True only if pid exists AND is not a zombie. os.kill(pid, 0) alone
    returns True for zombies (exited but not yet reaped by the parent),
    which used to leave crashed bots stuck showing status=running with
    RAM reading 0.0 MB (a zombie's memory has already been freed)."""
    try:
        os.kill(pid, 0)
    except Exception:
        return False
    if _PSUTIL:
        try:
            if _psutil.Process(pid).status() == _psutil.STATUS_ZOMBIE:
                return False
        except Exception:
            return False
    return True

def _log_path(bid: str) -> str:
    return os.path.join(LOGS_DIR, f"{bid}.log")

def get_bot_logs(bid: str, lines: int = LOG_LINES) -> str:
    lp = _log_path(bid)
    b = get_bot(bid)
    bot_name = b.get("file_name", "unknown") if b else "unknown"
    uid = str(b.get("user_id", "")) if b else ""
    header = f"📋 <b>Lᴏɢꜱ Fᴏʀ</b> <code>{h(bot_name)}</code>  <b>(Uꜱᴇʀ <code>{h(uid)}</code>)</b><b>:</b>\n"

    if not os.path.exists(lp):
        body = "(No logs yet — start the bot to see output)"
    else:
        try:
            with open(lp, "r", encoding="utf-8", errors="replace") as f:
                all_lines = f.readlines()
            tail = all_lines[-lines:] if len(all_lines) > lines else all_lines
            body = "".join(tail).strip() or "(Log file is empty)"
        except Exception as e:
            body = f"(Could not read logs: {e})"

    body_safe = h(body)
    if len(body_safe) > 3500:
        body_safe = "…(truncated)\n" + body_safe[-3500:]
    return header + f"<pre>{body_safe}</pre>"

def extract_missing_module(logs_text: str) -> Optional[str]:
    patterns = [
        r"ModuleNotFoundError:\s+No module named ['\"]([^'\"]+)['\"]",
        r"ImportError:\s+No module named ['\"]([^'\"]+)['\"]",
        r"ImportError:\s+cannot import name ['\"]?([^'\"\s]+)",
    ]
    for pattern in patterns:
        m = re.search(pattern, logs_text)
        if m:
            module = m.group(1).strip().split(".")[0]
            if module:
                return module
    return None

def package_for_module(module: str) -> str:
    return MODULE_PACKAGE_MAP.get(module, module)

def ensure_pip_available() -> Tuple[bool, str]:
    try:
        r = subprocess.run([sys.executable,"-m","pip","--version"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=30)
        if r.returncode == 0:
            return True, "pip available"
        e = subprocess.run([sys.executable,"-m","ensurepip","--upgrade"],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=120)
        if e.returncode == 0:
            return True, "pip installed"
        return False, (e.stdout or "ensurepip failed").strip()
    except Exception as e:
        return False, str(e)

def _pip_install_pkg(pkg_specs: list, no_deps: bool = False, timeout: int = PIP_INSTALL_TIMEOUT) -> tuple:
    """
    Low-level pip install helper.
    pkg_specs: list of package specifiers, e.g. ["requests", "flask>=2.0"].
    Returns (returncode, combined_output_str).
    Automatically retries with --no-deps when a ResolutionImpossible /
    conflict error is detected and no_deps is not already set.
    Serialised with _pip_install_lock so parallel bot starts never write
    to PIP_TARGET_DIR at the same time (which corrupts installed packages).
    """
    with _pip_install_lock:
        cmd = [
            sys.executable, "-m", "pip", "install",
            "--target", PIP_TARGET_DIR,
            "--prefer-binary",
        ]
        if no_deps:
            cmd.append("--no-deps")
        cmd.extend(pkg_specs)
        try:
            r = subprocess.run(
                cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, timeout=timeout,
            )
            out = (r.stdout or "").strip()
            conflict_hints = (
                "resolutionimpossible", "conflicting dependencies",
                "no matching distribution", "could not find a version",
                "no version found", "dependency conflict",
            )
            if r.returncode != 0 and not no_deps and any(h in out.lower() for h in conflict_hints):
                cmd2 = [x for x in cmd if x != "--no-deps"] + ["--no-deps"]
                r2 = subprocess.run(
                    cmd2, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                    text=True, timeout=timeout,
                )
                out2 = (r2.stdout or "").strip()
                if r2.returncode == 0:
                    return 0, out2 + "\n[note: installed with --no-deps due to dependency conflict]"
                return r2.returncode, out2
            return r.returncode, out
        except subprocess.TimeoutExpired:
            return -1, "pip install timed out"
        except Exception as ex:
            return -1, str(ex)


def auto_install_missing_module(module: str, bid: str) -> Tuple[bool, str]:
    raw_pkg = package_for_module(module)

    if raw_pkg == "__SKIP__":
        lp = _log_path(bid)
        try:
            with open(lp, "a", encoding="utf-8") as lf:
                lf.write(
                    f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] ── Skipping '{module}'"
                    " (no installable PyPI wheel) ──\n"
                )
        except Exception:
            pass
        return True, f"Skipped {module} (no installable wheel)"

    no_deps = False
    if raw_pkg.startswith("__NO_DEPS__"):
        no_deps = True
        package = raw_pkg[len("__NO_DEPS__"):]
    else:
        package = raw_pkg

    pkg_base = package.split("[")[0]  # strip extras like [pil]
    if not re.match(r"^[A-Za-z0-9_.-]+$", pkg_base):
        return False, f"Unsafe package name: {package}"

    lp = _log_path(bid)
    try:
        pip_ok, pip_msg = ensure_pip_available()
        if not pip_ok:
            with open(lp, "a", encoding="utf-8") as lf:
                lf.write(f"pip setup failed: {pip_msg}\n")
            return False, pip_msg

        with open(lp, "a", encoding="utf-8") as lf:
            lf.write(
                f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] ── Auto-installing '{package}'"
                " into pip_packages/ ──\n"
            )
            lf.flush()

        rc, out = _pip_install_pkg([package], no_deps=no_deps)

        with open(lp, "a", encoding="utf-8") as lf:
            lf.write(out + "\n")
            if rc == 0:
                lf.write(
                    f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] ── '{package}'"
                    " installed successfully ──\n"
                )

        if rc == 0:
            return True, f"Installed {package}"
        return False, out or f"pip install failed for {package}"
    except Exception as e:
        return False, str(e)


def _pre_install_basic_packages() -> None:
    BASIC_PKGS = [
        "python-telegram-bot>=20.0",
        "flask",
        "psutil",
        "requests",
        "cryptography",
        "aiohttp",
        "python-dotenv",
        "PyYAML",
        "httpx",
        "tgcrypto",
    ]
    pip_ok, _ = ensure_pip_available()
    if not pip_ok:
        return
    os.makedirs(PIP_TARGET_DIR, exist_ok=True)
    for pkg in BASIC_PKGS:
        try:
            _pip_install_pkg([pkg])
        except Exception:
            pass


def _file_content_hash(filepath: str) -> str:
    """SHA-256 of a file's bytes — used to detect whether a bot's code has
    changed since we last fully verified its imports."""
    try:
        h_ = hashlib.sha256()
        with open(filepath, "rb") as f:
            for chunk in iter(lambda: f.read(65536), b""):
                h_.update(chunk)
        return h_.hexdigest()
    except Exception:
        return ""


def invalidate_import_verification(bid: Optional[str] = None) -> None:
    """
    Forces a fresh import scan on the next start for one bot (or, if bid is
    None, for every bot). Call this whenever the shared package environment
    changes — e.g. after a manual pip uninstall — so a bot that was
    previously verified but now relies on a removed package gets re-checked
    instead of skipping straight to launch.
    """
    d = _load()
    targets = [bid] if bid else list(d["bots"].keys())
    changed = False
    for _bid in targets:
        b = d["bots"].get(_bid)
        if b and b.get("verified_import_hash"):
            b.pop("verified_import_hash", None)
            changed = True
    if changed:
        _save(d)


def scan_and_install_all_imports(filepath: str, bid: str) -> Tuple[int, int, list]:
    """
    Parse every import statement in a .py file and pre-install any missing
    packages before the bot is launched.

    Skips the whole scan when this exact file content was already fully
    verified (every import resolves) on a previous start/restart — so
    restarting a bot never re-checks or re-installs modules that are
    already known to be present. Only a change to the file's content
    (e.g. replacing it) triggers a fresh scan.

    Returns (installed_count, failed_count, failed_list).
    """
    if not filepath or not os.path.exists(filepath):
        return 0, 0, []
    ext = file_ext(filepath)

    if ext != ".py":
        return 0, 0, []

    file_hash = _file_content_hash(filepath)
    if file_hash:
        b = get_bot(bid)
        if b and b.get("verified_import_hash") == file_hash:
            return 0, 0, []  # unchanged & already fully verified — nothing to do

    import_pat = re.compile(
        r"^\s*(?:import|from)\s+([A-Za-z_][A-Za-z0-9_]*)",
        re.MULTILINE,
    )
    try:
        with open(filepath, "r", encoding="utf-8", errors="ignore") as f:
            source = f.read(500_000)
    except Exception:
        return 0, 0, []

    modules_found = set(m.group(1) for m in import_pat.finditer(source))

    stdlib_mods = set(sys.stdlib_module_names) if hasattr(sys, "stdlib_module_names") else set()
    always_skip = {
        "os", "sys", "re", "json", "time", "datetime", "math", "random",
        "string", "io", "pathlib", "shutil", "subprocess", "threading",
        "asyncio", "logging", "traceback", "functools", "itertools",
        "collections", "contextlib", "copy", "struct", "hashlib", "hmac",
        "base64", "binascii", "uuid", "socket", "ssl", "http", "urllib",
        "email", "html", "xml", "csv", "sqlite3", "typing", "abc",
        "dataclasses", "enum", "warnings", "inspect", "types", "weakref",
        "gc", "signal", "resource", "grp", "pwd", "stat", "tempfile",
        "glob", "fnmatch", "pickle", "shelve", "gzip", "zipfile", "tarfile",
        "configparser", "argparse", "getpass", "platform", "locale",
        "textwrap", "__future__", "builtins",
    }
    to_check = modules_found - stdlib_mods - always_skip

    if not to_check:
        return 0, 0, []

    lp = _log_path(bid)
    installed = 0
    failed = 0
    failed_list = []

    with open(lp, "a", encoding="utf-8") as lf:
        lf.write(
            f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] ── Pre-start: scanning {len(to_check)} import(s) ──\n"
        )

    for module in sorted(to_check):
        check_env = {
            k: v for k, v in os.environ.items()
            if k in {"PATH", "LANG", "LC_ALL", "LC_CTYPE", "TERM", "LD_LIBRARY_PATH"}
        }
        check_env["PYTHONPATH"] = PIP_TARGET_DIR + os.pathsep + os.environ.get("PYTHONPATH", "")
        try:
            r = subprocess.run(
                [sys.executable, "-c", f"import {module}"],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                timeout=10, env=check_env,
            )
            if r.returncode == 0:
                continue  # already importable — skip
        except Exception:
            pass

        ok, msg = auto_install_missing_module(module, bid)
        if ok:
            installed += 1
        else:
            failed += 1
            failed_list.append(module)

    with open(lp, "a", encoding="utf-8") as lf:
        lf.write(
            f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] ── Pre-start scan done: "
            f"{installed} installed, {failed} failed ──\n"
        )

    # Only remember this file as "fully verified" if every import resolved.
    # If something failed, we deliberately do NOT cache the hash, so the
    # next start attempt will retry installing the missing package(s).
    if failed == 0 and file_hash:
        upd_bot(bid, {"verified_import_hash": file_hash})

    return installed, failed, failed_list

def _launch_process(bid: str, b: dict, fp: str) -> Tuple[bool, str, Optional[int], Optional[int]]:
    lp = _log_path(bid)
    log_file = open(lp, "a", encoding="utf-8")
    log_file.write(f"\n[{_now_ist():%Y-%m-%d %H:%M:%S} IST] ── Bot started ──\n")
    log_file.flush()
    cmd, cmd_error = start_command_for_file(fp)
    if cmd_error:
        log_file.write(cmd_error + "\n")
        log_file.flush()
        log_file.close()
        return False, cmd_error, None, None

    # etc.) stay separate from the uploaded bot script in HOSTED_FILES_DIR.
    _uid_s  = str(b.get("user_id", "unknown"))
    bot_dir = os.path.join(BOT_DATA_DIR, _uid_s, bid)
    os.makedirs(bot_dir, exist_ok=True)

    # file inside the namespace — the rest of HOSTED_FILES_DIR stays hidden.
    sandboxed_cmd = _build_sandbox_cmd(cmd, bot_dir, script_path=fp)

    # which lives in HOSTED_FILES_DIR (separate from bot_dir).
    child_env = _build_clean_env(bot_dir, script_path=fp)

    try:
        p = subprocess.Popen(
            sandboxed_cmd,
            stdout=log_file,
            stderr=log_file,
            cwd=bot_dir,
            preexec_fn=lambda: _sandbox_preexec(bot_dir),
            env=child_env,
        )
    except Exception:
        log_file.close()
        raise
    for _ in range(150):  # 15s window (was 5s) — python-telegram-bot needs longer to init
        if p.poll() is not None:
            break
        time.sleep(0.1)
    if p.poll() is not None:
        log_file.flush()
        ec = p.returncode
        log_file.write(f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] ── Bot exited early ({ec}) ──\n")
        log_file.close()
        logs_text = get_bot_logs(bid, 12)
        return False, logs_text, ec, None
    _procs[bid] = (p, log_file)
    b2 = get_bot(bid)
    ipid = b2.get("internal_pid", "?") if b2 else "?"
    upd_bot(bid, {"status": "running", "pid": p.pid, "started_at": _now()})
    # This bot's own upload folder (HOSTED_FILES_DIR/<uid>/<bid>) ONLY —
    # not the shared HOSTED_FILES_DIR root and not any other bot's folder.
    # Some uploaded scripts resolve relative paths like "data/bot.db"
    # against the folder they were uploaded to rather than the bot_dir cwd,
    # so the watchdog needs to allow exactly that one folder too.
    own_hosted_dir = os.path.join(HOSTED_FILES_DIR, _uid_s, bid)
    _start_watchdog(bid, p.pid, bot_dir, own_hosted_dir)
    return True, f"✅ <b>Bᴏᴛ Sᴛᴀʀᴛᴇᴅ!</b>\n🔢 <b>Bᴏᴛ #</b><code>{ipid}</code>\n🖥️ <b>OS PID:</b> <code>{p.pid}</code>", None, p.pid

def proc_start(bid: str) -> Tuple[bool, str]:
    b = get_bot(bid)
    if not b:
        return False, "❌ <b>Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>"
    if b.get("pending"):
        return False, "⏳ <b>Tʜɪꜱ Bᴏᴛ Iꜱ Aᴡᴀɪᴛɪɴɢ Oᴡɴᴇʀ Aᴘᴘʀᴏᴠᴀʟ.</b>"

    fp = get_runnable_file_path(bid, b)
    if not fp:
        upd_bot(bid, {"status": "stopped", "pid": None})
        return False, "❌ <b>Fɪʟᴇ Mɪꜱꜱɪɴɢ Fʀᴏᴍ Sᴇʀᴠᴇʀ.</b>"

    has_token, scan_msg = scan_file_for_token(fp)
    if not has_token:
        upd_bot(bid, {"status": "error", "pid": None})
        lp = _log_path(bid)
        with open(lp, "a", encoding="utf-8") as lf:
            lf.write(f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] ── Pre-start scan failed: {scan_msg} ──\n")
        return False, scan_msg

    if scan_msg and ":" in scan_msg:
        upd_bot(bid, {"bot_token": _encrypt_token(scan_msg)})
        add_hosted_bot_users_bulk(scan_msg, [])

    token_to_check = scan_msg if (scan_msg and ":" in scan_msg) else get_decrypted_bot_token(b)
    if token_to_check:
        for other_bid, other_b in all_bots().items():
            if other_bid == bid:
                continue
            other_tok = get_decrypted_bot_token(other_b) or extract_bot_token(other_b.get("file_path",""))
            if other_tok == token_to_check and other_b.get("status") == "running" and other_b.get("pid") and _alive(other_b["pid"]):
                return False, (
                    f"⚠️ <b>1 Bᴏᴛ Iꜱ Aʟʀᴇᴀᴅʏ Rᴜɴɴɪɴɢ Wɪᴛʜ Tʜɪꜱ Tᴏᴋᴇɴ Iɴ Fɪʟᴇ.</b>\n\n"
                    f"📄 <code>{h(other_b.get('file_name',''))}</code> <b>Iꜱ Aʟʀᴇᴀᴅʏ Rᴜɴɴɪɴɢ Wɪᴛʜ Tʜᴇ Sᴀᴍᴇ Bᴏᴛ Tᴏᴋᴇɴ.</b>\n"
                    f"<b>Sᴛᴏᴘ Tʜᴇ Exɪꜱᴛɪɴɢ Bᴏᴛ Bᴇꜰᴏʀᴇ Sᴛᴀʀᴛɪɴɢ Tʜɪꜱ Oɴᴇ.</b>"
                )

    if b.get("status") == "running" and b.get("pid") and _alive(b["pid"]):
        return False, "⚠️ <b>Bᴏᴛ Iꜱ Aʟʀᴇᴀᴅʏ Rᴜɴɴɪɴɢ.</b>"

    # ── Pre-execution integrity check (symlink / hardlink / path containment)
    _uid_for_check = b.get("user_id")
    ok_pre, reason_pre = _pre_exec_file_check(fp, bid, user_id=_uid_for_check)
    if not ok_pre:
        upd_bot(bid, {"status": "error", "pid": None, "security_blocked": True, "security_block_reason": reason_pre})
        lp = _log_path(bid)
        with open(lp, "a", encoding="utf-8") as lf:
            lf.write(
                f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] "
                f"── Pre-exec check blocked: {reason_pre} ──\n"
            )
        return False, reason_pre

    try:
        ext = file_ext(fp)
        scan_and_install_all_imports(fp, bid)

        ok, launch_msg, exit_code, _pid = _launch_process(bid, b, fp)
        if ok:
            threading.Thread(
                target=set_branding_bio_for_free_bot,
                args=(bid,),
                daemon=True,
            ).start()
            return True, launch_msg
        missing_module = extract_missing_module(launch_msg)
        if missing_module and ext == ".py":
            install_ok, install_msg = auto_install_missing_module(missing_module, bid)
            if install_ok:
                ok2, retry_msg, retry_exit, _retry_pid = _launch_process(bid, b, fp)
                if ok2:
                    threading.Thread(
                        target=set_branding_bio_for_free_bot,
                        args=(bid,),
                        daemon=True,
                    ).start()
                    return True, (
                        f"✅ <b>Mɪꜱꜱɪɴɢ Mᴏᴅᴜʟᴇ Aᴜᴛᴏ-ɪɴꜱᴛᴀʟʟᴇᴅ &amp; Bᴏᴛ Sᴛᴀʀᴛᴇᴅ!</b>\n"
                        f"📦 <b>Pᴀᴄᴋᴀɢᴇ:</b> <code>{h(package_for_module(missing_module))}</code>\n\n{retry_msg}"
                    )
                upd_bot(bid, {"status": "error", "pid": None})
                return False, f"🟡 <b>Eʀʀᴏʀ Iɴ Yᴏᴜʀ Fɪʟᴇ</b>\n<b>Cʜᴇᴄᴋ Lᴏɢꜱ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>\n\n<b>Exɪᴛ:</b> <code>{retry_exit}</code>"
            upd_bot(bid, {"status": "error", "pid": None})
            return False, f"🟡 <b>Eʀʀᴏʀ Iɴ Yᴏᴜʀ Fɪʟᴇ</b>\n<b>Cʜᴇᴄᴋ Lᴏɢꜱ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>\n\n<b>Mᴏᴅᴜʟᴇ:</b> <code>{h(missing_module)}</code>"
        upd_bot(bid, {"status": "error", "pid": None})
        return False, f"🟡 <b>Eʀʀᴏʀ Iɴ Yᴏᴜʀ Fɪʟᴇ</b>\n<b>Cʜᴇᴄᴋ Lᴏɢꜱ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>\n\n<b>Exɪᴛ:</b> <code>{exit_code}</code>"
    except Exception as e:
        upd_bot(bid, {"status": "error", "pid": None})
        return False, f"🟡 <b>Eʀʀᴏʀ Iɴ Yᴏᴜʀ Fɪʟᴇ</b>\n<b>Cʜᴇᴄᴋ Lᴏɢꜱ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>\n\n<code>{h(e)}</code>"


def proc_force_start(bid: str) -> Tuple[bool, str]:
    """
    Admin-power force-start: bypasses ALL security and token scans.
    Clears the security_blocked flag and launches the bot directly.
    Only callable by admins — never expose to regular users.
    """
    b = get_bot(bid)
    if not b:
        return False, "❌ <b>Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>"

    fp = get_runnable_file_path(bid, b)
    if not fp:
        upd_bot(bid, {"status": "stopped", "pid": None})
        return False, "❌ <b>Fɪʟᴇ Mɪꜱꜱɪɴɢ Fʀᴏᴍ Sᴇʀᴠᴇʀ.</b>"

    if b.get("status") == "running" and b.get("pid") and _alive(b["pid"]):
        return False, "⚠️ <b>Bᴏᴛ Iꜱ Aʟʀᴇᴀᴅʏ Rᴜɴɴɪɴɢ.</b>"

    upd_bot(bid, {"security_blocked": False, "security_block_reason": ""})

    try:
        ext = file_ext(fp)
        scan_and_install_all_imports(fp, bid)

        ok, msg, _ec, _pid = _launch_process(bid, b, fp)

        if not ok:
            upd_bot(bid, {"status": "error", "pid": None})
        return ok, msg
    except Exception as e:
        upd_bot(bid, {"status": "error", "pid": None})
        return False, f"🟡 <b>Fᴏʀᴄᴇ-ꜱᴛᴀʀᴛ Eʀʀᴏʀ:</b> <code>{h(str(e))}</code>"


def proc_stop(bid: str) -> Tuple[bool, str]:
    b = get_bot(bid)
    if not b:
        return False, "❌ <b>Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>"
    entry = _procs.pop(bid, None)

    # entry is (process, log_file) for a running .py bot.
    # (Older installs may still have a list-of-procs entry from a legacy
    # ZIP bot — handled generically below for a clean shutdown.)
    if isinstance(entry, tuple):
        proc_or_list, lf = entry
        procs_to_kill = proc_or_list if isinstance(proc_or_list, list) else [proc_or_list]
    else:
        procs_to_kill = []
        lf = None

    for p in procs_to_kill:
        if p is None:
            continue
        try:
            os.killpg(os.getpgid(p.pid), signal.SIGTERM)
            p.wait(timeout=5)
        except Exception:
            try:
                p.kill()
            except Exception:
                pass

    if lf:
        try:
            lf.write(f"[{_now_ist():%Y-%m-%d %H:%M:%S} IST] ── Bot stopped ──\n")
            lf.close()
        except Exception:
            pass
    elif not procs_to_kill and b.get("pid"):
        try:
            os.kill(b["pid"], signal.SIGTERM)
        except Exception:
            try:
                os.kill(b["pid"], signal.SIGKILL)
            except Exception:
                pass

    upd_bot(bid, {"status": "manually_stopped", "pid": None, "started_at": None, "stopped_at": _now()})
    # Stop the runtime watchdog thread for this bot
    _stop_watchdog(bid)
    # Reset auto-restart counter — explicit stop gives a clean slate
    _restart_counts.pop(bid, None)
    # Clean up any temp-decrypted file that was used to run this bot
    cleanup_temp_decrypt(bid)
    return True, "✅ <b>Bᴏᴛ Sᴛᴏᴘᴘᴇᴅ Sᴜᴄᴄᴇꜱꜱꜰᴜʟʟʏ.</b>"

def proc_restart(bid: str) -> Tuple[bool, str]:
    proc_stop(bid)
    return proc_start(bid)

#  START-ALL CANCELLATION — a module-level flag so the admin can abort an
#  in-progress "Start All" sweep from the Telegram UI. Checked between every
#  bot launch (and in small slices during the inter-bot delay) so a cancel
#  request lands within ~0.1s instead of waiting out the full sweep.
_start_all_cancel = threading.Event()
_start_all_active = False

def proc_start_all() -> dict:
    sync_statuses()
    result = {"started":0,"already":0,"skipped":0,"failed":0,"cancelled":0,
               "was_cancelled": False, "errors":[],"usernames":[]}
    started_bids = []
    for bid, b in all_bots().items():
        if _start_all_cancel.is_set():
            result["was_cancelled"] = True
            result["cancelled"] += 1
            continue
        if b.get("pending"):
            result["skipped"] += 1
            continue
        if b.get("status") == "running" and b.get("pid") and _alive(b["pid"]):
            result["already"] += 1
            continue
        # One-by-one: each bot's start attempt fully completes (success or
        # failure) before the loop moves on to the next bot.
        ok, msg = proc_start(bid)
        if ok:
            result["started"] += 1
            started_bids.append(bid)
        else:
            result["failed"] += 1
            result["errors"].append(f"{b.get('file_name',bid)}: {re.sub('<[^<]+?>','',msg)[:160]}")
        # delay between each bot start to prevent crashes, sliced so a
        # cancel request doesn't have to wait out the full second
        for _ in range(10):
            if _start_all_cancel.is_set():
                result["was_cancelled"] = True
                break
            time.sleep(0.1)
        if _start_all_cancel.is_set():
            continue
    # Re-sync after launching all bots: some may have crashed in the seconds
    # between their startup check passing and this point.  Without this, bots
    # that exited immediately after the liveness window show as "running".
    time.sleep(2)
    sync_statuses()
    # Recount to reflect true post-launch state
    result["started"] = sum(
        1 for b in all_bots().values()
        if b.get("status") == "running" and b.get("pid") and _alive(b["pid"])
           and not b.get("pending")
    ) - result["already"]
    result["started"] = max(0, result["started"])

    # Resolve each newly-started bot's @username from its own token via
    # Telegram's getMe, so the admin gets a readable list, not just a count.
    for bid in started_bids:
        fresh = get_bot(bid)
        if not fresh:
            continue
        if not (fresh.get("status") == "running" and fresh.get("pid") and _alive(fresh["pid"])):
            continue
        tok = get_decrypted_bot_token(fresh) or extract_bot_token(fresh.get("file_path", ""))
        uname = ""
        if tok:
            try:
                info = hosted_bot_get_me(tok)
                uname = (info or {}).get("username", "") or ""
            except Exception:
                uname = ""
        result["usernames"].append(f"@{uname}" if uname else fresh.get("file_name", bid))

    return result

def proc_stop_all() -> dict:
    sync_statuses()
    result = {"stopped":0,"already":0,"failed":0,"errors":[]}
    for bid, b in all_bots().items():
        if b.get("status") != "running" and not b.get("pid"):
            result["already"] += 1
            continue
        ok, msg = proc_stop(bid)
        if ok:
            result["stopped"] += 1
        else:
            result["failed"] += 1
            result["errors"].append(f"{b.get('file_name',bid)}: {re.sub('<[^<]+?>','',msg)[:160]}")
    return result

def sync_statuses():
    for bid, b in all_bots().items():
        pid = b.get("pid")
        if b.get("status") == "running" and pid:
            # Reap first: .poll() calls waitpid(WNOHANG) under the hood,
            # which clears a zombie entry the instant it's found so it
            # doesn't sit around lying about being "alive".
            entry_peek = _procs.get(bid)
            if isinstance(entry_peek, tuple):
                proc_or_list, _ = entry_peek
                for p in (proc_or_list if isinstance(proc_or_list, list) else [proc_or_list]):
                    if p is not None:
                        try:
                            p.poll()
                        except Exception:
                            pass
        if b.get("status") == "running" and pid and not _alive(pid):
            entry = _procs.pop(bid, None)
            if isinstance(entry, tuple):
                proc_or_list, log_file = entry
                procs = proc_or_list if isinstance(proc_or_list, list) else [proc_or_list]
            else:
                procs = []
                log_file = None

            # For ZIP bots: if ANY process is still alive, don't mark as stopped
            if any(p is not None and _alive(p.pid) for p in procs):
                _procs[bid] = entry
                continue

            ec = None
            for p in procs:
                if p is not None:
                    try:
                        ec = p.poll()
                    except Exception:
                        pass
            new_status = "error" if (ec is not None and ec != 0) else "stopped"
            upd_bot(bid, {"status": new_status, "pid": None, "started_at": None, "stopped_at": _now()})
            if log_file:
                try:
                    log_file.close()
                except Exception:
                    pass


def detect_hosting_platform() -> str:
    """Best-effort detection of which platform this instance is running on,
    based on environment variables/markers common hosts set."""
    env = os.environ
    if env.get("REPL_ID") or env.get("REPLIT_DB_URL") or env.get("REPL_SLUG"):
        return "Replit"
    if env.get("RENDER") or env.get("RENDER_SERVICE_NAME"):
        return "Render"
    if env.get("RAILWAY_ENVIRONMENT") or env.get("RAILWAY_PROJECT_NAME"):
        return "Railway"
    if env.get("DYNO"):
        return "Heroku"
    if env.get("FLY_APP_NAME"):
        return "Fly.io"
    if env.get("KOYEB_APP_NAME") or env.get("KOYEB_SERVICE_ID"):
        return "Koyeb"
    if env.get("VERCEL"):
        return "Vercel"
    if env.get("K_SERVICE") or env.get("K_REVISION"):
        return "Google Cloud Run"
    if env.get("AWS_EXECUTION_ENV") or env.get("AWS_LAMBDA_FUNCTION_NAME"):
        return "AWS"
    if env.get("AZURE_FUNCTIONS_ENVIRONMENT") or env.get("WEBSITE_INSTANCE_ID"):
        return "Azure"
    if env.get("PYTHONANYWHERE_DOMAIN") or env.get("PYTHONANYWHERE_SITE"):
        return "PythonAnywhere"
    if env.get("TERMUX_VERSION") or "com.termux" in env.get("PREFIX", ""):
        return "Termux (Android)"
    if os.path.exists("/.dockerenv"):
        return "Docker Container"
    try:
        host = socket.gethostname() or "VPS"
    except Exception:
        host = "VPS"
    return f"VPS / Server ({host})"


def _ram_from_proc_meminfo() -> Optional[dict]:
    """Fallback RAM reader for when psutil isn't installed (Linux only)."""
    try:
        vals = {}
        with open("/proc/meminfo") as f:
            for line in f:
                key, _, rest = line.partition(":")
                if key in ("MemTotal", "MemAvailable"):
                    vals[key] = int(rest.strip().split()[0])  # kB
        if "MemTotal" not in vals or "MemAvailable" not in vals:
            return None
        total_kb = vals["MemTotal"]
        avail_kb = vals["MemAvailable"]
        used_kb = max(total_kb - avail_kb, 0)
        pct = (used_kb / total_kb * 100) if total_kb else 0.0
        return {
            "ram_used": f"{used_kb/1024:.0f} MB",
            "ram_total": f"{total_kb/1024:.0f} MB",
            "ram_pct": f"{pct:.1f}%",
        }
    except Exception:
        return None


def get_system_stats() -> dict:
    info = {}
    info["platform"] = detect_hosting_platform()
    try:
        info["server_name"] = socket.gethostname() or "unknown"
    except Exception:
        info["server_name"] = "unknown"
    if _PSUTIL:
        try:
            # interval=None is non-blocking (returns usage since the last call
            # instead of sleeping for 0.5s to sample). A blocking sleep here
            # froze the whole event loop on every stats view.
            info["cpu"] = f"{_psutil.cpu_percent(interval=None):.1f}%"
            mem = _psutil.virtual_memory()
            info["ram_used"] = f"{mem.used/1024/1024:.0f} MB"
            info["ram_total"] = f"{mem.total/1024/1024:.0f} MB"
            info["ram_pct"] = f"{mem.percent:.1f}%"
        except Exception:
            pass
    # Fallback RAM reading (works even without psutil installed).
    if not info.get("ram_used"):
        ram_fallback = _ram_from_proc_meminfo()
        if ram_fallback:
            info.update(ram_fallback)
    # Disk usage via stdlib shutil — always available, no psutil needed.
    try:
        disk = shutil.disk_usage("/")
        info["disk_used"] = f"{disk.used/1024/1024/1024:.1f} GB"
        info["disk_total"] = f"{disk.total/1024/1024/1024:.1f} GB"
    except Exception:
        pass
    try:
        proc = _psutil.Process(os.getpid()) if _PSUTIL else None
        if proc:
            info["bot_ram"] = f"{proc.memory_info().rss/1024/1024:.1f} MB"
    except Exception:
        pass
    return info

_bot_psutil_procs: dict = {}   # pid -> primed psutil.Process, reused for non-blocking cpu_percent()

def get_bot_proc_info(bid: str) -> dict:
    info = {}
    b = get_bot(bid)
    if not b or not _PSUTIL:
        return info
    pid = b.get("pid")
    if not pid:
        return info
    try:
        proc = _bot_psutil_procs.get(pid)
        if proc is None or proc.pid != pid or not proc.is_running():
            proc = _psutil.Process(pid)
            proc.cpu_percent(interval=None)   # prime baseline — first read after this is 0.0
            if len(_bot_psutil_procs) > 500:  # cheap safety net against unbounded growth
                _bot_psutil_procs.clear()
            _bot_psutil_procs[pid] = proc
        # Non-blocking: reuses the same Process handle instead of sleeping
        # 0.3s per bot inside a handler (which froze the whole event loop).
        info["cpu"] = f"{proc.cpu_percent(interval=None):.1f}%"
        info["ram"] = f"{proc.memory_info().rss/1024/1024:.1f} MB"
        info["threads"] = str(proc.num_threads())
    except Exception as e:
        log.warning("get_bot_proc_info(%s) failed for pid=%s: %s", bid, pid, e)
    return info

def get_bot_ram_mb(bid: str):
    """Live RSS (MB, float) for a running hosted bot's process tree — includes
    child processes so ZIP bots with helper subprocesses are measured fully.
    Returns None if unavailable (psutil missing, bot not running, etc.)."""
    if not _PSUTIL:
        return None
    b = get_bot(bid)
    if not b:
        return None
    pid = b.get("pid")
    if not pid:
        return None
    try:
        proc = _psutil.Process(pid)
        total = proc.memory_info().rss
        for child in proc.children(recursive=True):
            try:
                total += child.memory_info().rss
            except Exception:
                pass
        return total / 1024 / 1024
    except Exception as e:
        log.warning("get_bot_ram_mb(%s) failed for pid=%s: %s", bid, pid, e)
        return None

#  TELEGRAM API HELPERS FOR HOSTED BOTS

def _tg_api(token: str, method: str, params: dict, timeout: int = 20) -> dict:
    url = f"https://api.telegram.org/bot{token}/{method}"
    try:
        data = _urlparse.urlencode(params, doseq=True).encode()
        req = _urlreq.Request(url, data=data, method="POST")
        with _urlreq.urlopen(req, timeout=timeout) as r:
            body = r.read().decode("utf-8", errors="ignore")
        return json.loads(body)
    except Exception as e:
        return {"ok": False, "error": str(e)}

def _tg_get(token: str, method: str, params: dict, timeout: int = 20) -> dict:
    url = f"https://api.telegram.org/bot{token}/{method}?" + _urlparse.urlencode(params)
    try:
        req = _urlreq.Request(url)
        with _urlreq.urlopen(req, timeout=timeout) as r:
            body = r.read().decode("utf-8", errors="ignore")
        return json.loads(body)
    except Exception as e:
        return {"ok": False, "error": str(e)}

def hosted_bot_get_me(token: str) -> Optional[dict]:
    if not token:
        return None
    res = _tg_api(token, "getMe", {})
    return res.get("result") if res.get("ok") else None

async def auto_fetch_bot_username(token: str) -> str:
    """Ask Telegram (via getMe) for the real @username tied to a bot token.
    Runs the blocking HTTP call in a thread so we never block the event loop.
    Returns "" if the token is missing/invalid or the lookup fails."""
    if not token:
        return ""
    try:
        info = await asyncio.get_running_loop().run_in_executor(None, hosted_bot_get_me, token)
        return (info or {}).get("username", "") or ""
    except Exception:
        return ""

def hosted_bot_send_text(token: str, chat_id: int, text: str) -> Tuple[bool, Optional[int]]:
    res = _tg_api(token, "sendMessage", {
        "chat_id": chat_id,
        "text": text,
        "parse_mode": "HTML",
        "disable_web_page_preview": "true",
    })
    if res.get("ok"):
        return True, res["result"].get("message_id")
    return False, None

def hosted_bot_send_photo(token: str, chat_id: int, photo_url: str, caption: str = "") -> Tuple[bool, Optional[int]]:
    params = {"chat_id": chat_id, "photo": photo_url}
    if caption:
        params["caption"] = caption
        params["parse_mode"] = "HTML"
    res = _tg_api(token, "sendPhoto", params)
    if res.get("ok"):
        return True, res["result"].get("message_id")
    return False, None


def _entities_to_json(entities) -> list:
    if not entities:
        return []
    out = []
    for e in entities:
        d: dict = {
            "type":   e.type,
            "offset": e.offset,
            "length": e.length,
        }
        if e.url:
            d["url"] = e.url
        if e.language:
            d["language"] = e.language
        # custom_emoji_id is the key field for Premium emoji entities
        if getattr(e, "custom_emoji_id", None):
            d["custom_emoji_id"] = e.custom_emoji_id
        out.append(d)
    return out

def hosted_bot_send_text_rich(
    token: str, chat_id: int, text: str, entities=None
) -> Tuple[bool, Optional[int]]:
    """Send a text message preserving all entities including Premium emoji.

    When *entities* are provided they are passed as-is to the Bot API
    (no parse_mode) so custom_emoji entities survive the round-trip.
    Falls back to HTML parse_mode when no entities are supplied.
    """
    params: dict = {"chat_id": chat_id, "text": text, "disable_web_page_preview": "true"}
    ent_list = _entities_to_json(entities) if entities else []
    if ent_list:
        import json as _json
        params["entities"] = _json.dumps(ent_list)
    else:
        params["parse_mode"] = "HTML"
    res = _tg_api(token, "sendMessage", params)
    if res.get("ok"):
        return True, res["result"].get("message_id")
    return False, None

def hosted_bot_send_sticker(
    token: str, chat_id: int, file_id: str
) -> Tuple[bool, Optional[int]]:
    """Send a sticker (including animated / video stickers) via a hosted bot.

    Telegram file_ids are reusable across bots on the same server, so the
    file_id captured by the hosting bot can be forwarded through any other
    bot without re-downloading.
    """
    res = _tg_api(token, "sendSticker", {"chat_id": chat_id, "sticker": file_id})
    if res.get("ok"):
        return True, res["result"].get("message_id")
    return False, None

def hosted_bot_send_animation(
    token: str, chat_id: int, file_id: str,
    caption: str = "", caption_entities=None
) -> Tuple[bool, Optional[int]]:
    """Send a GIF / animation via a hosted bot, preserving caption entities."""
    params: dict = {"chat_id": chat_id, "animation": file_id}
    if caption:
        params["caption"] = caption
        ent_list = _entities_to_json(caption_entities) if caption_entities else []
        if ent_list:
            import json as _json
            params["caption_entities"] = _json.dumps(ent_list)
        else:
            params["parse_mode"] = "HTML"
    res = _tg_api(token, "sendAnimation", params)
    if res.get("ok"):
        return True, res["result"].get("message_id")
    return False, None

def hosted_bot_send_video_fid(
    token: str, chat_id: int, file_id: str,
    caption: str = "", caption_entities=None
) -> Tuple[bool, Optional[int]]:
    """Send a video via a hosted bot using an existing file_id."""
    params: dict = {"chat_id": chat_id, "video": file_id}
    if caption:
        params["caption"] = caption
        ent_list = _entities_to_json(caption_entities) if caption_entities else []
        if ent_list:
            import json as _json
            params["caption_entities"] = _json.dumps(ent_list)
        else:
            params["parse_mode"] = "HTML"
    res = _tg_api(token, "sendVideo", params)
    if res.get("ok"):
        return True, res["result"].get("message_id")
    return False, None

def hosted_bot_send_doc_fid(
    token: str, chat_id: int, file_id: str,
    caption: str = "", caption_entities=None
) -> Tuple[bool, Optional[int]]:
    """Send a document via a hosted bot using an existing file_id."""
    params: dict = {"chat_id": chat_id, "document": file_id}
    if caption:
        params["caption"] = caption
        ent_list = _entities_to_json(caption_entities) if caption_entities else []
        if ent_list:
            import json as _json
            params["caption_entities"] = _json.dumps(ent_list)
        else:
            params["parse_mode"] = "HTML"
    res = _tg_api(token, "sendDocument", params)
    if res.get("ok"):
        return True, res["result"].get("message_id")
    return False, None

def hosted_bot_send_voice_fid(
    token: str, chat_id: int, file_id: str,
    caption: str = "", caption_entities=None
) -> Tuple[bool, Optional[int]]:
    """Send a voice message via a hosted bot using an existing file_id."""
    params: dict = {"chat_id": chat_id, "voice": file_id}
    if caption:
        params["caption"] = caption
        ent_list = _entities_to_json(caption_entities) if caption_entities else []
        if ent_list:
            import json as _json
            params["caption_entities"] = _json.dumps(ent_list)
        else:
            params["parse_mode"] = "HTML"
    res = _tg_api(token, "sendVoice", params)
    if res.get("ok"):
        return True, res["result"].get("message_id")
    return False, None

def hosted_bot_send_audio_fid(
    token: str, chat_id: int, file_id: str,
    caption: str = "", caption_entities=None
) -> Tuple[bool, Optional[int]]:
    """Send an audio file via a hosted bot using an existing file_id."""
    params: dict = {"chat_id": chat_id, "audio": file_id}
    if caption:
        params["caption"] = caption
        ent_list = _entities_to_json(caption_entities) if caption_entities else []
        if ent_list:
            import json as _json
            params["caption_entities"] = _json.dumps(ent_list)
        else:
            params["parse_mode"] = "HTML"
    res = _tg_api(token, "sendAudio", params)
    if res.get("ok"):
        return True, res["result"].get("message_id")
    return False, None

def hosted_bot_send_photo_fid(
    token: str, chat_id: int, file_id: str,
    caption: str = "", caption_entities=None
) -> Tuple[bool, Optional[int]]:
    """Send a photo via a hosted bot using an existing file_id (not a URL).

    Preserves caption entities including Premium emoji.
    """
    params: dict = {"chat_id": chat_id, "photo": file_id}
    if caption:
        params["caption"] = caption
        ent_list = _entities_to_json(caption_entities) if caption_entities else []
        if ent_list:
            import json as _json
            params["caption_entities"] = _json.dumps(ent_list)
        else:
            params["parse_mode"] = "HTML"
    res = _tg_api(token, "sendPhoto", params)
    if res.get("ok"):
        return True, res["result"].get("message_id")
    return False, None

def hosted_bot_copy_msg(
    token: str, chat_id: int, msg
) -> Tuple[bool, Optional[int]]:
    """Copy any supported message type through a hosted bot to *chat_id*.

    Supported: text (with Premium emoji via entities), sticker (all kinds
    including animated/video), animation/GIF, photo, video, document,
    voice, audio.  Falls back to text+caption for unknown types.

    Uses file_id reuse: a file_id captured by the hosting bot is valid for
    any other bot on the same Telegram server, so no re-download is needed.
    """
    caption     = (msg.caption or "").strip()
    cap_ents    = msg.caption_entities or []

    if msg.sticker:
        return hosted_bot_send_sticker(token, chat_id, msg.sticker.file_id)

    if msg.animation:
        return hosted_bot_send_animation(
            token, chat_id, msg.animation.file_id, caption, cap_ents
        )

    if msg.photo:
        best = max(msg.photo, key=lambda p: p.file_size)
        return hosted_bot_send_photo_fid(
            token, chat_id, best.file_id, caption, cap_ents
        )

    if msg.video:
        return hosted_bot_send_video_fid(
            token, chat_id, msg.video.file_id, caption, cap_ents
        )

    if msg.voice:
        return hosted_bot_send_voice_fid(
            token, chat_id, msg.voice.file_id, caption, cap_ents
        )

    if msg.audio:
        return hosted_bot_send_audio_fid(
            token, chat_id, msg.audio.file_id, caption, cap_ents
        )

    if msg.document:
        return hosted_bot_send_doc_fid(
            token, chat_id, msg.document.file_id, caption, cap_ents
        )

    txt = (msg.text or "").strip()
    if txt:
        return hosted_bot_send_text_rich(token, chat_id, txt, msg.entities)

    # Nothing sendable found
    return False, None


def fetch_hosted_bot_users_from_updates(token: str) -> list:
    user_ids = set()
    try:
        res = _tg_get(token, "getUpdates", {"limit": 100, "offset": -100})
        if res.get("ok"):
            for upd in res.get("result", []):
                for source in ["message", "callback_query", "edited_message", "channel_post"]:
                    obj = upd.get(source)
                    if obj:
                        user = obj.get("from") or obj.get("message", {}).get("from")
                        if user and user.get("id"):
                            user_ids.add(int(user["id"]))
                            break
    except Exception:
        pass
    return list(user_ids)

def _bb_pickable_bots() -> list:
    result = []
    for bid, b in all_bots().items():
        tok = get_decrypted_bot_token(b) or extract_bot_token(b.get("file_path",""))
        if tok:
            info = hosted_bot_get_me(tok) or {}
            result.append({
                "bid": bid,
                "token": tok,
                "username": info.get("username",""),
                "name": info.get("first_name") or b.get("file_name","bot"),
            })
    return result

#  FREE-USER BIO ENFORCEMENT

HOSTING_BOT_BIO = "𝑷𝒐𝒘𝒆𝒓𝒆𝒅 𝒃𝒚 @UnknownXhosting_Bot 🪽"
_BIO_CHECK_INTERVAL = 12 * 3600   # 12 hours in seconds


def _is_free_user(uid: int) -> bool:
    check_expiry(uid)
    u = get_user(uid)
    return (u.get("plan", "free") if u else "free") == "free"


def _set_hosted_bot_bio(token: str, bio: str) -> bool:
    if not token or ":" not in token:
        return False
    try:
        params = _urlparse.urlencode({"description": bio})
        url = f"https://api.telegram.org/bot{token}/setMyDescription?{params}"
        req = _urlreq.Request(url)
        with _urlreq.urlopen(req, timeout=10) as r:
            result = json.loads(r.read().decode())
        return bool(result.get("ok"))
    except Exception as e:
        log.warning("_set_hosted_bot_bio failed for token %s…: %s",
                    token[:8] if token else "?", e)
        return False


def _get_hosted_bot_bio(token: str) -> Optional[str]:
    if not token or ":" not in token:
        return None
    try:
        url = f"https://api.telegram.org/bot{token}/getMyDescription"
        req = _urlreq.Request(url)
        with _urlreq.urlopen(req, timeout=10) as r:
            result = json.loads(r.read().decode())
        if result.get("ok"):
            return result.get("result", {}).get("description", "")
        return None
    except Exception as e:
        log.warning("_get_hosted_bot_bio failed for token %s…: %s",
                    token[:8] if token else "?", e)
        return None


def set_branding_bio_for_free_bot(bid: str) -> None:
    """
    If the bot belongs to a free-plan user, set the hosted bot's bio
    to the branding text.  Silently does nothing for paid-plan users.
    """
    b = get_bot(bid)
    if not b:
        return
    uid = b.get("user_id")
    if uid is None or not _is_free_user(uid):
        return   # paid plan — leave bio untouched
    token = get_decrypted_bot_token(b)
    if not token:
        return
    ok = _set_hosted_bot_bio(token, HOSTING_BOT_BIO)
    if ok:
        log.info("🌐 Bio set for free-user bot %s (uid=%s)", bid, uid)
    else:
        log.warning("🌐 Bio set FAILED for bot %s (uid=%s)", bid, uid)


async def _bio_enforcer_loop(application) -> None:
    await asyncio.sleep(60)   # wait 1 min after startup before first check
    while True:
        try:
            bots = all_bots()
            for bid, b in bots.items():
                uid = b.get("user_id")
                if uid is None:
                    continue
                if not _is_free_user(uid):
                    continue   # paid plan — skip
                token = get_decrypted_bot_token(b)
                if not token:
                    continue
                current_bio = _get_hosted_bot_bio(token)
                if current_bio is None:
                    continue   # couldn't fetch — skip silently
                if current_bio.strip() != HOSTING_BOT_BIO.strip():
                    ok = _set_hosted_bot_bio(token, HOSTING_BOT_BIO)
                    if ok:
                        log.info("🌐 Bio re-enforced for free-user bot %s (uid=%s)", bid, uid)
                    else:
                        log.warning("🌐 Bio re-enforce FAILED for bot %s (uid=%s)", bid, uid)
        except Exception as e:
            log.warning("_bio_enforcer_loop error: %s", e)
        await asyncio.sleep(_BIO_CHECK_INTERVAL)


#  RAM LIMIT ENFORCER — auto-stops any hosted bot that exceeds the RAM
#  ceiling of its owner's plan, and notifies the owner why.

_RAM_CHECK_INTERVAL = 30   # seconds between RAM sweeps — once a bot is
                           # stopped its status flips off "running", so the
                           # next sweep naturally skips it (no duplicate DMs).

async def _notify_ram_kill(app, bid: str, b: dict, plan_key: str, ram_limit_mb: int, ram_used_mb: float):
    """DM the bot owner that their bot was auto-stopped for exceeding its
    plan's RAM limit, themed to match the bot's other notification cards."""
    pl = PLANS.get(plan_key, PLANS["free"])
    token = get_decrypted_bot_token(b)
    bot_username = await auto_fetch_bot_username(token) if token else ""
    username_line = f"🤖 <b>Bᴏᴛ Uꜱᴇʀɴᴀᴍᴇ:</b> <b>@</b>{h(bot_username)}\n" if bot_username else ""
    try:
        await app.bot.send_message(
            chat_id=b["user_id"],
            text=(
                f"🚨 <b>Bᴏᴛ Aᴜᴛᴏ-Sᴛᴏᴘᴘᴇᴅ!</b>\n"
                f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"⛔ <b>Yᴏᴜʀ bot.py Hᴀꜱ Bᴇᴇɴ Sᴛᴏᴘᴘᴇᴅ.</b>\n"
                f"<b>Rᴇꜱᴛᴀʀᴛ Yᴏᴜʀ Bᴏᴛ Fʀᴏᴍ Mʏ Bᴏᴛꜱ</b>\n\n"
                f"⚠️ <b>Rᴇᴀꜱᴏɴ:</b> <b>Exᴄᴇᴇᴅᴇᴅ Pʟᴀɴ RAM Lɪᴍɪᴛ</b>\n\n"
                f"{pl['emoji']} <b>Yᴏᴜʀ Pʟᴀɴ:</b>    <b>{pl['name']}</b>\n"
                f"🧠 <b>RAM Aꜱꜱɪɢɴᴇᴅ:</b> <code>{ram_limit_mb} MB</code>\n"
                f"📊 <b>RAM Uꜱᴇᴅ:</b>     <code>{ram_used_mb:.1f} MB</code>\n"
                f"{username_line}\n"
                f"🚀 <b>Uᴘɢʀᴀᴅᴇ Yᴏᴜʀ Pʟᴀɴ Tᴏ Gᴇᴛ Mᴏʀᴇ RAM!</b>"
            ),
            parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass

_ZOMBIE_REAP_INTERVAL = 10   # seconds — how often we sweep for crashed/zombie
                             # hosted-bot processes, independent of whether
                             # any admin/user screen happens to be open.

async def _zombie_reaper_loop(application) -> None:
    """Continuously reaps crashed hosted-bot child processes.

    Without this, a bot that crashes on its own only gets cleaned up the
    next time someone happens to open a screen that calls sync_statuses()
    (My Bots, admin panel, etc.). Until then it sits as a zombie: still
    holding a PID, still marked status='running' in storage, and reporting
    0.0 MB RAM (a zombie's memory has already been released by the kernel).
    This is most likely to bite right after "Start All", since launching
    many bots back-to-back raises the odds one crashes shortly after its
    startup check passes — and previously nothing would notice until an
    admin happened to open the panel again.

    This loop just calls sync_statuses() on a short fixed interval, which
    both reaps the OS-level zombie (via Popen.poll()) and corrects the
    stored status the moment a crash is detected, so bots never sit in an
    undetected zombie state for long.
    """
    await asyncio.sleep(15)   # let startup settle before the first sweep
    while True:
        try:
            sync_statuses()
        except Exception as e:
            log.warning("_zombie_reaper_loop error: %s", e)
        await asyncio.sleep(_ZOMBIE_REAP_INTERVAL)


_AUTO_DELETE_STOPPED_INTERVAL = 3600   # seconds — how often we sweep for
                                        # long-stopped free-plan bots.
_AUTO_DELETE_STOPPED_MIN_DAYS = 7.0    # a bot must be stopped this long
                                        # before the auto-cleanup removes it.

async def _auto_delete_stopped_bots_loop(application) -> None:
    """Free-plan bots that have sat stopped for 7+ days are automatically
    removed (file + DB entry) to reclaim storage. Paid-plan bots are never
    touched by this loop, no matter how long they've been stopped."""
    await asyncio.sleep(120)   # let startup settle before the first sweep
    while True:
        try:
            result = await asyncio.to_thread(
                _delete_stopped_bots_sync, _AUTO_DELETE_STOPPED_MIN_DAYS, True
            )
            if result["deleted"]:
                log.info(
                    "🗑️ Auto-deleted %s free-plan bot(s) stopped ≥%s days",
                    result["deleted"], _AUTO_DELETE_STOPPED_MIN_DAYS,
                )
        except Exception as e:
            log.warning("_auto_delete_stopped_bots_loop error: %s", e)
        await asyncio.sleep(_AUTO_DELETE_STOPPED_INTERVAL)


async def _ram_enforcer_loop(application) -> None:
    await asyncio.sleep(60)   # wait 1 min after startup before first check
    if not _PSUTIL:
        log.warning("_ram_enforcer_loop: psutil unavailable — RAM limit "
                     "enforcement is DISABLED until psutil is fixed.")
    while True:
        try:
            if _PSUTIL:
                for bid, b in list(all_bots().items()):
                    if b.get("status") != "running" or not b.get("pid"):
                        continue
                    uid = b.get("user_id")
                    if uid is None:
                        continue
                    ram_limit_mb = get_ram_limit_mb(int(uid))
                    if ram_limit_mb is None:
                        continue   # unlimited plan — nothing to enforce
                    ram_used_mb = get_bot_ram_mb(bid)
                    if ram_used_mb is None:
                        continue   # couldn't read — skip silently this sweep
                    if ram_used_mb > ram_limit_mb:
                        u = get_user(int(uid))
                        plan_key = (u.get("plan", "free") if u else "free")
                        if plan_key not in PLANS:
                            plan_key = "free"
                        log.warning(
                            "🧠 RAM limit exceeded — stopping bot %s (uid=%s): %.1f MB > %s MB",
                            bid, uid, ram_used_mb, ram_limit_mb,
                        )
                        proc_stop(bid)
                        await _notify_ram_kill(application, bid, b, plan_key, ram_limit_mb, ram_used_mb)
        except Exception as e:
            log.warning("_ram_enforcer_loop error: %s", e)
        await asyncio.sleep(_RAM_CHECK_INTERVAL)


#  EXPIRY WARNING BACKGROUND THREAD

_warned_today: dict = {}
_expired_notified: set = set()

async def _send_expiry_warnings(app):
    while True:
        try:
            today = _now_ist().date().isoformat()
            for uid_s, u in all_users().items():
                expiry = u.get("expiry")
                plan = u.get("plan","free")
                if not expiry or plan in ("free", "lifetime"):
                    continue
                try:
                    exp_date = _parse_dt(expiry)
                    # Use calendar-date subtraction to avoid timedelta.days
                    # returning -1 for sub-day differences (e.g. 23:59 on expiry day).
                    days_left = (exp_date.date() - _now_ist().date()).days
                    # Plan has expired — notify user and reset to free
                    if days_left < 0 and uid_s not in _expired_notified:
                        _expired_notified.add(uid_s)
                        pl = PLANS.get(plan, PLANS["free"])
                        upd_user(int(uid_s), {"plan": "free", "expiry": None})
                        try:
                            await app.bot.send_message(
                                chat_id=int(uid_s),
                                text=(
                                    f"❌ <b>Pʟᴀɴ Exᴘɪʀᴇᴅ!</b>\n"
                                    f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                                    f"{pl['emoji']} <b>Yᴏᴜʀ {pl['name']} Pʟᴀɴ Hᴀꜱ Exᴘɪʀᴇᴅ.</b>\n\n"
                                    f"<b>Yᴏᴜʀ Aᴄᴄᴏᴜɴᴛ Hᴀꜱ Bᴇᴇɴ Rᴇꜱᴇᴛ Tᴏ Tʜᴇ 🆓</b> <b>Fʀᴇᴇ</b> <b>Pʟᴀɴ.</b>\n\n"
                                    f"<b>Rᴇɴᴇᴡ Yᴏᴜʀ Pʟᴀɴ Tᴏ Kᴇᴇᴘ Yᴏᴜʀ Bᴏᴛꜱ Rᴜɴɴɪɴɢ.\n"
                                    f"Cᴏɴᴛᴀᴄᴛ @{DEVELOPER_USERNAME} Fᴏʀ Rᴇɴᴇᴡᴀʟ.</b>"
                                ),
                                parse_mode=ParseMode.HTML,
                                reply_markup=InlineKeyboardMarkup([
                                    [InlineKeyboardButton("💸 Rᴇɴᴇᴡ Pʟᴀɴ", callback_data="plans", style="primary")],
                                ]),
                            )
                        except Exception:
                            pass
                    # Plan expiring soon — warn user
                    elif 0 <= days_left <= 3:
                        key = f"{uid_s}_{today}"
                        if key not in _warned_today:
                            _warned_today[key] = True
                            pl = PLANS.get(plan, PLANS["free"])
                            try:
                                await app.bot.send_message(
                                    chat_id=int(uid_s),
                                    text=(
                                        f"⚠️ <b>Pʟᴀɴ Exᴘɪʀʏ Wᴀʀɴɪɴɢ!</b>\n"
                                        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                                        f"{pl['emoji']} <b>Pʟᴀɴ:</b> <b>{pl['name']}</b>\n"
                                        f"📅 <b>Exᴘɪʀᴇꜱ Iɴ:</b> <b>{days_left} Dᴀʏ(ꜱ)</b>\n"
                                        f"🗓 <b>Exᴘɪʀʏ Dᴀᴛᴇ:</b> <code>{exp_date.strftime('%d-%m-%Y')}</code>\n\n"
                                        f"<b>Rᴇɴᴇᴡ Yᴏᴜʀ Pʟᴀɴ Tᴏ Kᴇᴇᴘ Yᴏᴜʀ Bᴏᴛꜱ Rᴜɴɴɪɴɢ Wɪᴛʜᴏᴜᴛ Iɴᴛᴇʀʀᴜᴘᴛɪᴏɴ.\n"
                                        f"Cᴏɴᴛᴀᴄᴛ @{DEVELOPER_USERNAME} Fᴏʀ Rᴇɴᴇᴡᴀʟ.</b>"
                                    ),
                                    parse_mode=ParseMode.HTML,
                                    reply_markup=InlineKeyboardMarkup([
                                        [InlineKeyboardButton("💸 Vɪᴇᴡ Pʟᴀɴꜱ", callback_data="plans", style="primary")],
                                    ]),
                                )
                            except Exception:
                                pass
                except Exception:
                    pass
        except Exception:
            pass
        await asyncio.sleep(3600)

#  FORCE JOIN CHECK — MULTIPLE CHANNELS

async def _check_user_in_channel(ctx, channel_username: str, uid: int) -> bool:
    # Normalise username
    username = channel_username.strip()
    if not username:
        return True  # Skip empty entries

    # Method 1: Direct HTTP API call — works for public channels without bot membership
    try:
        url = (
            f"https://api.telegram.org/bot{ctx.bot.token}/getChatMember"
            f"?chat_id={_urlparse.quote(username)}&user_id={uid}"
        )
        req = _urlreq.Request(url)
        with _urlreq.urlopen(req, timeout=10) as r:
            body = r.read().decode("utf-8", errors="ignore")
        result = json.loads(body)
        if result.get("ok"):
            status = result.get("result", {}).get("status", "")
            return status in ("member", "administrator", "creator")
        # If API says the user is "left" or "kicked" — blocked
        error_code = result.get("error_code", 0)
        # 400 = bad request (user never interacted), treat as not joined
        # 403 = bot not in channel — fall through to method 2
        if error_code == 403:
            raise Exception("bot not in channel, try method 2")
        return False
    except Exception as _e1:
        # Method 2: python-telegram-bot wrapper (needs bot to be member for private channels)
        try:
            member = await ctx.bot.get_chat_member(chat_id=username, user_id=uid)
            return member.status in ("member", "administrator", "creator")
        except Exception:
            # If both fail (e.g. private channel and bot not a member), let user through
            return True

async def check_force_join(update: Update, ctx: ContextTypes.DEFAULT_TYPE) -> bool:
    """Returns True if user is OK (joined all channels or force-join off). Returns False if blocked."""
    uid = update.effective_user.id
    if uid == OWNER_ID:
        return True
    fj = get_setting("force_join", False)
    if not fj:
        return True
    channels = get_force_join_channels()
    if not channels:
        return True

    # Check which channels user has NOT joined
    not_joined = []
    for ch in channels:
        username = ch.get("username", "")
        if not username:
            continue
        is_member = await _check_user_in_channel(ctx, username, uid)
        if not is_member:
            not_joined.append(ch)

    if not not_joined:
        return True

    # Build polite force-join message (stylized font, no extra HTML bold)
    _fj_name = h(update.effective_user.first_name or "there")
    msg = (
        f"👋 𝑾𝒆𝒍𝒄𝒐𝒎𝒆 𝑩𝒂𝒄𝒌, {_fj_name}!\n"
        f"┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\n\n"
        f"📢 𝒀𝒐𝒖 𝑴𝒖𝒔𝒕 𝑱𝒐𝒊𝒏 𝑶𝒖𝒓 𝑹𝒆𝒒𝒖𝒊𝒓𝒆𝒅 𝑪𝒉𝒂𝒏𝒏𝒆𝒍𝒔 𝑻𝒐 𝑼𝒔𝒆 𝑻𝒉𝒊𝒔 𝑩𝒐𝒕.\n\n"
        f"👇 𝑪𝒍𝒊𝒄𝒌 𝑻𝒉𝒆 𝑩𝒖𝒕𝒕𝒐𝒏𝒔 𝑩𝒆𝒍𝒐𝒘 𝑻𝒐 𝑱𝒐𝒊𝒏, 𝑻𝒉𝒆𝒏 𝑻𝒂𝒑 ✅ 𝑽𝒆𝒓𝒊𝒇𝒚."
    )

    # Build 2×2 grid of channel buttons
    kb_rows = []
    row = []
    for ch in not_joined:
        username = ch.get("username", "")
        link = ch.get("link", "")
        title = ch.get("title", username if username else "Channel")
        if not link and username:
            link = f"https://t.me/{username.lstrip('@')}"
        row.append(InlineKeyboardButton(f"{title}", url=link, style="primary"))
        if len(row) == 2:
            kb_rows.append(row)
            row = []
    if row:  # leftover odd button — center it alone
        kb_rows.append(row)
    kb_rows.append([InlineKeyboardButton("✅ I Hᴀᴠᴇ Jᴏɪɴᴇᴅ — Vᴇʀɪꜰʏ Nᴏᴡ", callback_data="fj_verify", style="success")])
    kb = InlineKeyboardMarkup(kb_rows)

    if update.message:
        await update.message.reply_text(msg, parse_mode=ParseMode.HTML, reply_markup=kb)
    elif update.callback_query:
        await update.callback_query.answer("Pʟᴇᴀꜱᴇ Jᴏɪɴ Oᴜʀ Cʜᴀɴɴᴇʟꜱ Fɪʀꜱᴛ!", show_alert=True)
        try:
            await update.callback_query.edit_message_text(msg, parse_mode=ParseMode.HTML, reply_markup=kb)
        except Exception:
            try:
                await update.callback_query.message.reply_text(msg, parse_mode=ParseMode.HTML, reply_markup=kb)
            except Exception:
                pass
    return False

async def cb_fj_verify(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    uid = update.effective_user.id

    if is_banned(uid):
        await q.answer()
        try:
            await q.edit_message_text("<b>🚫 Yᴏᴜ'ʀᴇ Bᴀɴɴᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Yᴏᴜ Nᴏ Lᴏɴɢᴇʀ Hᴀᴠᴇ Aᴄᴄᴇꜱꜱ Tᴏ Tʜɪꜱ Bᴏᴛ.</b>", parse_mode=ParseMode.HTML)
        except Exception:
            try:
                await q.message.reply_text("<b>🚫 Yᴏᴜ'ʀᴇ Bᴀɴɴᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Yᴏᴜ Nᴏ Lᴏɴɢᴇʀ Hᴀᴠᴇ Aᴄᴄᴇꜱꜱ Tᴏ Tʜɪꜱ Bᴏᴛ.</b>", parse_mode=ParseMode.HTML)
            except Exception:
                pass
        return

    await q.answer("Vᴇʀɪꜰʏɪɴɢ Yᴏᴜʀ Mᴇᴍʙᴇʀꜱʜɪᴘ…")

    fj = get_setting("force_join", False)
    if not fj:
        await cmd_start(update, ctx)
        return

    channels = get_force_join_channels()
    not_joined = []
    for ch in channels:
        username = ch.get("username", "")
        if not username:
            continue
        is_member = await _check_user_in_channel(ctx, username, uid)
        if not is_member:
            not_joined.append(ch)

    if not_joined:
        ch_list = "\n".join(f"• {ch.get('title', ch.get('username',''))}" for ch in not_joined)
        msg = (
            f"<b>⚠️ 𝑪𝒉𝒂𝒏𝒏𝒆𝒍 𝑱𝒐𝒊𝒏 𝑹𝒆𝒒𝒖𝒊𝒓𝒆𝒅</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n\n"
            f"<b>📢 𝑷𝒍𝒆𝒂𝒔𝒆 𝑱𝒐𝒊𝒏 𝑨𝒍𝒍 𝑹𝒆𝒒𝒖𝒊𝒓𝒆𝒅 𝑪𝒉𝒂𝒏𝒏𝒆𝒍𝒔 𝑭𝒊𝒓𝒔𝒕.</b>\n"
            f"<b>{h(ch_list)}</b>\n\n"
            f"<b>👇 𝑱𝒐𝒊𝒏 𝑩𝒆𝒍𝒐𝒘, 𝑻𝒉𝒆𝒏 𝑻𝒂𝒑 ✅ 𝑽𝒆𝒓𝒊𝒇𝒚.</b>"
        )
        kb_rows = []
        row = []
        for ch in not_joined:
            username = ch.get("username", "")
            link = ch.get("link", "")
            title = ch.get("title", username if username else "Channel")
            if not link and username:
                link = f"https://t.me/{username.lstrip('@')}"
            row.append(InlineKeyboardButton(f"{title}", url=link, style="primary"))
            if len(row) == 2:
                kb_rows.append(row)
                row = []
        if row:
            kb_rows.append(row)
        kb_rows.append([InlineKeyboardButton("✅ I Hᴀᴠᴇ Jᴏɪɴᴇᴅ — Vᴇʀɪꜰʏ Nᴏᴡ", callback_data="fj_verify", style="success")])
        try:
            await q.edit_message_text(msg, parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(kb_rows))
        except Exception:
            pass
        return

    # All joined — proceed to start
    await cmd_start(update, ctx)

#  UI HELPERS

def fmt_expiry(e: Optional[str]) -> str:
    if not e:
        return "♾️ Nᴇᴠᴇʀ"
    try:
        return _parse_dt(e).strftime("%d-%m-%Y")
    except Exception:
        return h(e)

def fmt_duration(seconds: float) -> str:
    seconds = max(0, int(seconds))
    days, rem = divmod(seconds, 86400)
    hours, rem = divmod(rem, 3600)
    minutes, secs = divmod(rem, 60)
    parts = []
    if days:    parts.append(f"{days}d")
    if hours or days:   parts.append(f"{hours}h")
    if minutes or hours or days: parts.append(f"{minutes}m")
    parts.append(f"{secs}s")
    return " ".join(parts)

def bot_uptime(b: dict) -> str:
    started = b.get("started_at")
    if not started or b.get("status") != "running":
        return "Nᴏᴛ Rᴜɴɴɪɴɢ"
    try:
        return fmt_duration((_now_ist() - _parse_dt(started)).total_seconds())
    except Exception:
        return "Unknown"

def safe_filename(name: str) -> str:
    base = os.path.basename(name or "bot.py")
    base = re.sub(r"[^A-Za-z0-9._-]", "_", base)
    return base or "bot.py"

def file_ext(name: str) -> str:
    return os.path.splitext(name or "")[1].lower()

def is_allowed_file(name: str) -> bool:
    return file_ext(name) in ALLOWED_EXTENSIONS

def remove_bot_file(b: dict):
    fp = b.get("file_path","")
    # Remove stored file — could be plaintext or .enc
    for candidate in [fp, fp + ".enc", fp[:-4] if fp.endswith(".enc") else None]:
        if candidate and os.path.exists(candidate):
            try:
                os.remove(candidate)
            except Exception:
                pass
    folder = os.path.dirname(fp)
    try:
        if folder and os.path.basename(folder) == b.get("bot_id") and not os.listdir(folder):
            os.rmdir(folder)
    except Exception:
        pass

def user_display(uid: str, user: Optional[dict] = None) -> str:
    user = user or get_user(int(uid)) or {}
    username = (user.get("username") or "").strip()
    if username:
        return f"@{username}"
    first = (user.get("first_name") or "").strip()
    if first:
        return f"{first} ({uid})"
    return f"User ({uid})"

def pending_bots() -> list:
    return [b for b in all_bots().values() if b.get("pending")]

def start_command_for_file(fp: str) -> Tuple[Optional[list], Optional[str]]:
    ext = file_ext(fp)
    if ext == ".py":
        return [sys.executable, fp], None
    return None, f"Unsupported file type: {ext}"

def si(status: str) -> str:
    if status == "running":
        return "🟢 <b>Rᴜɴɴɪɴɢ</b>"
    elif status == "error":
        return "🟡 <b>Eʀʀᴏʀ Iɴ Fɪʟᴇ</b>"
    elif status == "manually_stopped":
        return "🔴 <b>Sᴛᴏᴘᴘᴇᴅ</b>"
    else:
        return "🔴 <b>Oꜰꜰ</b>"

def _status_dot_plain(status: str) -> str:
    """Plain (non-HTML) version of si(), for use inside MarkdownV2 messages."""
    if status == "running":
        return "🟢 Running"
    elif status == "error":
        return "🟡 Error"
    elif status == "manually_stopped":
        return "🔴 Stopped"
    else:
        return "🔴 Off"

def gen_code() -> str:
    a = "".join(random.choices(string.ascii_uppercase + string.digits, k=3))
    b = "".join(random.choices(string.ascii_uppercase + string.digits, k=5))
    return f"UNX-{a}-{b}"

def storage_bar(used: int, lim: int, unlimited: bool = False) -> str:
    """Generate a rich visual storage bar. Fully crash-safe."""
    try:
        used = max(0, int(used or 0))
        if unlimited:
            return (
                f"♾️ <b>Sᴛᴏʀᴀɢᴇ:</b>  <code>UNLIMITED</code>\n"
                f"📂 <b>Fɪʟᴇꜱ Uꜱᴇᴅ:</b> <b>{used}</b>  <b>—</b>  <b>Nᴏ Lɪᴍɪᴛ Oɴ Yᴏᴜʀ Pʟᴀɴ</b>"
            )
        lim = max(0, int(lim or 0))
        if lim == 0:
            return f"📁 <b>Sᴛᴏʀᴀɢᴇ:</b> <code>{used} / 0</code>  <b>—</b>  <b>Nᴏ Sʟᴏᴛꜱ Aᴠᴀɪʟᴀʙʟᴇ</b>"
        pct      = min(used / lim, 1.0)
        bar_len  = 15
        filled   = int(round(pct * bar_len))
        empty    = bar_len - filled
        bar      = "▰" * filled + "▱" * empty
        pct_disp = int(pct * 100)
        if pct_disp < 50:
            badge = "🟢 Good"
        elif pct_disp < 80:
            badge = "🟡 Gᴇᴛᴛɪɴɢ Fᴜʟʟ"
        else:
            badge = "🔴 Aʟᴍᴏꜱᴛ Fᴜʟʟ"
        return (
            f"📁 <b>Sᴛᴏʀᴀɢᴇ</b>  <b>·</b>  {badge}\n"
            f"<code>{bar}</code>  <b>{pct_disp}%</b>\n"
            f"<b>{used}</b> <b>/</b> <b>{lim}</b> <b>Fɪʟᴇꜱ Uꜱᴇᴅ</b>"
        )
    except Exception:
        return f"📁 <b>Sᴛᴏʀᴀɢᴇ:</b> <code>{used or 0} / {lim or 0}</code>"

#  KEYBOARDS

def kb_main() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("➕ Uᴘʟᴏᴀᴅ Bᴏᴛ",    callback_data="upload", style="success"),
         InlineKeyboardButton("🤖 Mʏ Bᴏᴛꜱ",        callback_data="mybots", style="success")],
        [InlineKeyboardButton("💸 Pᴀɪᴅ Pʟᴀɴꜱ",     callback_data="plans", style="primary"),
         InlineKeyboardButton("🎫 Rᴇᴅᴇᴇᴍ Cᴏᴅᴇ",    callback_data="redeem", style="primary")],
        [InlineKeyboardButton("⚙️ Pɪᴘ Mᴀɴᴀɢᴇᴍᴇɴᴛ", callback_data="pip_management", style="primary"),
         InlineKeyboardButton("⏱️ Bᴏᴛ Uᴘᴛɪᴍᴇ",     callback_data="bot_uptime", style="primary")],
        [InlineKeyboardButton("❓ Hᴇʟᴘ",            callback_data="help", style="primary"),
         InlineKeyboardButton("📊 Sᴛᴀᴛꜱ",           callback_data="user_stats", style="primary")],
        [InlineKeyboardButton("💭 Dᴇᴠᴇʟᴏᴘᴇʀ",       url=f"https://t.me/{DEVELOPER_USERNAME}", style="danger")],
    ])

def kb_back(cb: str = "home") -> InlineKeyboardMarkup:
    label = "🏠 Home" if cb == "home" else "🔙 Back"
    return InlineKeyboardMarkup([[InlineKeyboardButton(label, callback_data=cb, style="primary")]])

def kb_admin() -> InlineKeyboardMarkup:
    # Colour pattern (repeats every 6 rows, in order): blue, blue, green,
    # green, red, red — then back to blue for the next 6 rows, and so on,
    # applied to every row of the admin panel.
    _PATTERN = ["primary", "primary", "success", "success", "danger", "danger"]
    rows_spec = [
        [("📊 Sᴛᴀᴛꜱ",            "adm_stats"),
         ("⚡ Rᴜɴɴɪɴɢ Bᴏᴛꜱ",     "adm_running")],
        [("🧰 Bᴏᴛꜱ Mᴀɴᴀɢᴇᴍᴇɴᴛ",  "adm_bot_mgmt"),
         ("⏳ Pᴇɴᴅɪɴɢ Aᴘᴘʀᴏᴠᴀʟꜱ", "adm_pending")],
        [("👥 Uꜱᴇʀꜱ",             "adm_users_menu"),
         ("🔎 Fɪɴᴅ Uꜱᴇʀ",         "adm_find_user_id")],
        [("🆕 Aᴅᴅ Uꜱᴇʀꜱ",         "adm_add_users"),
         ("🗑️ Dᴇʟᴇᴛᴇ Uꜱᴇʀꜱ",      "adm_delete_users")],
        [("🗂️ Uꜱᴇʀ Fɪʟᴇꜱ",        "adm_files_pick"),
         ("💾 Sᴀᴠᴇ Fɪʟᴇ",         "adm_save_file_pick")],
        [("🚫 Bᴀɴ Uꜱᴇʀ",          "adm_ban"),
         ("♻️ Uɴʙᴀɴ Uꜱᴇʀ",         "adm_unban")],
        [("🔐 Fᴏʀᴄᴇ Jᴏɪɴ",        "adm_force_join"),
         ("🔁 Aᴘᴘʀᴏᴠᴀʟ Tᴏɢɢʟᴇ",   "adm_approval_toggle")],
        [("🎁 Gɪᴠᴇ Sᴜʙ",          "adm_give_sub"),
         ("💳 Pᴀʏᴍᴇɴᴛꜱ",          "adm_payments")],
        [("💎 Cʀᴇᴀᴛᴇ Cᴏᴅᴇ",       "adm_create_code"),
         ("🌟 Nᴇᴡ Pʟᴀɴ",          "adm_new_plan")],
        [("👑 Mᴀɴᴀɢᴇ Pʟᴀɴꜱ",      "adm_manage_plans"),
         ("🧠 Cᴜꜱᴛᴏᴍ RAM",        "adm_custom_ram")],
        [("📢 Bʀᴏᴀᴅᴄᴀꜱᴛ",         "adm_broadcast"),
         ("📡 Bᴏᴛ Bʀᴏᴀᴅᴄᴀꜱᴛ",     "adm_bot_broadcast")],
        [("🗑️ Dᴇʟ Bʀᴏᴀᴅᴄᴀꜱᴛ",     "adm_del_broadcast"),
         ("📋 Fᴀɪʟᴇᴅ BC Lɪꜱᴛ",    "adm_failed_bc_list")],
        [("🖼️ Sᴇᴛ QR",            "adm_set_qr"),
         ("🏦 Sᴇᴛ UPI",           "adm_set_upi")],
        [("⏲️ Cᴜꜱᴛᴏᴍ Uᴘᴛɪᴍᴇ",      "adm_set_custom_uptime"),
         ("💱 Pᴀʏᴍᴇɴᴛ Mᴏᴅᴇ",       "adm_pay_mode")],
        [("📦 Gᴇɴᴇʀᴀᴛᴇ Bᴀᴄᴋᴜᴘ",   "adm_gen_backup"),
         ("📤 Uᴘʟᴏᴀᴅ Bᴀᴄᴋᴜᴘ",     "adm_upload_backup")],
    ]
    # Row-specific colour overrides: the 6-row repeating pattern above
    # gets this one row wrong (Broadcast / Bot Broadcast should be blue,
    # matching Del Broadcast below it, not red).
    _COLOUR_OVERRIDES = {11: "primary"}  # row index -> style

    kb_rows = []
    for i, row_spec in enumerate(rows_spec):
        colour = _COLOUR_OVERRIDES.get(i, _PATTERN[i % len(_PATTERN)])
        kb_rows.append([
            InlineKeyboardButton(label, callback_data=cb, style=colour)
            for label, cb in row_spec
        ])
    return InlineKeyboardMarkup(kb_rows)

def kb_admin_bot_mgmt() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("▶️ Sᴛᴀʀᴛ Aʟʟ", callback_data="adm_start_all", style="success"),
         InlineKeyboardButton("❌ Sᴛᴏᴘ Aʟʟ",  callback_data="adm_stop_all", style="danger")],
        [InlineKeyboardButton("🟢 Rᴜɴɴɪɴɢ Bᴏᴛꜱ",  callback_data="adm_running", style="primary"),
         InlineKeyboardButton("🔴 Sᴛᴏᴘᴘᴇᴅ Bᴏᴛꜱ",  callback_data="adm_stopped_bots", style="primary")],
        [InlineKeyboardButton("🟡 Eʀʀᴏʀ Bᴏᴛꜱ",    callback_data="adm_error_bots", style="primary"),
         InlineKeyboardButton("📂 Uꜱᴇʀ Fɪʟᴇꜱ",    callback_data="adm_files_pick", style="primary")],
        [InlineKeyboardButton("🔒 Sᴇᴄᴜʀɪᴛʏ Bʟᴏᴄᴋᴇᴅ", callback_data="adm_security_bots", style="primary")],
        [InlineKeyboardButton("🗑️ Dᴇʟᴇᴛᴇ Eʀʀᴏʀ Fɪʟᴇꜱ", callback_data="adm_del_error_files", style="danger"),
         InlineKeyboardButton("🗑️ Dᴇʟᴇᴛᴇ Sᴛᴏᴘᴘᴇᴅ Bᴏᴛꜱ", callback_data="adm_del_stopped_bots", style="danger")],
        [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")],
    ])

def kb_bot(bid: str, status: str, back: str = "mybots") -> InlineKeyboardMarkup:
    if status == "running":
        ctrl_row = [
            InlineKeyboardButton("❌ Sᴛᴏᴘ",    callback_data=f"bact_stop_{bid}", style="danger"),
            InlineKeyboardButton("🔄 Rᴇꜱᴛᴀʀᴛ", callback_data=f"bact_restart_{bid}", style="primary"),
        ]
    else:
        ctrl_row = [
            InlineKeyboardButton("▶️ Sᴛᴀʀᴛ",   callback_data=f"bact_start_{bid}", style="success"),
            InlineKeyboardButton("🔄 Rᴇꜱᴛᴀʀᴛ", callback_data=f"bact_restart_{bid}", style="primary"),
        ]
    return InlineKeyboardMarkup([
        ctrl_row,
        [InlineKeyboardButton("📋 Lᴏɢꜱ",         callback_data=f"bact_logs_{bid}", style="primary"),
         InlineKeyboardButton("💾 Sᴀᴠᴇ",          callback_data=f"bact_save_{bid}", style="success")],
        [InlineKeyboardButton("🔁 Rᴇᴘʟᴀᴄᴇ Fɪʟᴇ",  callback_data=f"bact_replace_{bid}", style="primary"),
         InlineKeyboardButton("👤 Tʀᴀɴꜱꜰᴇʀ",      callback_data=f"bact_transfer_{bid}", style="primary")],
        [InlineKeyboardButton("🗑️ Dᴇʟᴇᴛᴇ",         callback_data=f"bact_delete_{bid}", style="danger"),
         InlineKeyboardButton("🔙 Bᴀᴄᴋ",           callback_data=back, style="primary")],
    ])

async def _edit_or_resend(q, text: str, reply_markup=None, parse_mode=ParseMode.HTML):
    """
    Edit a callback query's message in place, unless that message is a
    photo (e.g. the payment QR code) — Telegram forbids turning a photo
    message into a text message via edit_message_text. In that case,
    delete the photo message and send a fresh text message instead so
    navigation (like Cancel/Back) always works from a QR screen.
    """
    if q.message and q.message.photo:
        try:
            await q.message.reply_text(text, parse_mode=parse_mode, reply_markup=reply_markup)
        finally:
            try:
                await q.delete_message()
            except Exception:
                pass
        return
    try:
        await q.edit_message_text(text, parse_mode=parse_mode, reply_markup=reply_markup)
    except BadRequest as e:
        if "not modified" in str(e).lower():
            return
        await q.message.reply_text(text, parse_mode=parse_mode, reply_markup=reply_markup)
        try:
            await q.delete_message()
        except Exception:
            pass

#  STATE MACHINE

def set_st(ctx, state: str, **kw):
    ctx.user_data.clear()
    ctx.user_data["_s"] = state
    ctx.user_data.update(kw)

def get_st(ctx) -> str:
    return ctx.user_data.get("_s","")

def clr_st(ctx):
    ctx.user_data.clear()

#  /start & HOME

async def cmd_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    u = update.effective_user
    if is_banned(u.id):
        if update.message:
            await update.message.reply_text("<b>🚫 Yᴏᴜ'ʀᴇ Bᴀɴɴᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Yᴏᴜ Nᴏ Lᴏɴɢᴇʀ Hᴀᴠᴇ Aᴄᴄᴇꜱꜱ Tᴏ Tʜɪꜱ Bᴏᴛ.</b>", parse_mode=ParseMode.HTML)
        return
    if not await check_force_join(update, ctx):
        return
    full_name = " ".join(x for x in [u.first_name, u.last_name] if x) or "N/A"
    is_new_user = get_user(u.id) is None
    ensure_user(u.id, u.username or "", u.first_name or "")
    if is_new_user:
        username = f"@{u.username}" if u.username else "N/A"
        alert = (
            "<blockquote>"
            f"<b>👤 Nᴇᴡ Uꜱᴇʀ Aʟᴇʀᴛ 𖤐\n"
            f"┣ ✦ Nᴀᴍᴇ : {h(full_name)}\n"
            f"┣ ✦ Uꜱᴇʀɴᴀᴍᴇ : {h(username)}\n"
            f"┗ ✦ Uꜱᴇʀ Iᴅ : <code>{u.id}</code></b>"
            "</blockquote>"
        )
        for admin_id in ADMIN_IDS:
            try:
                await ctx.bot.send_message(chat_id=admin_id, text=alert, parse_mode=ParseMode.HTML)
            except Exception:
                pass

    check_expiry(u.id)
    clr_st(ctx)
    usr = get_user(u.id) or {"plan":"free","expiry":None,"bots":[]}
    p = usr.get("plan","free")
    if p not in PLANS:
        p = "free"
    pl   = PLANS[p]
    unlimited = pl["file_limit"] == UNLIMITED_SENTINEL
    lim  = get_file_limit(u.id)
    used = bot_count(u.id)

    # Storage bar
    if unlimited:
        s_bar = storage_bar(used, lim, unlimited=True)
    else:
        s_bar = storage_bar(used, lim)

    expiry_str = fmt_expiry(usr.get("expiry"))

    # Compute file percentage for display
    if unlimited:
        _files_line = f"📦 Files : {used}/♾️"
    elif lim > 0:
        _pct = int(min(used / lim, 1.0) * 100)
        _files_line = f"📦 Files : {used}/{lim} ({_pct}%)"
    else:
        _files_line = f"📦 Files : {used}/0"

    text = (
        f"<b>╭━〔 🌐 UɴᴋɴᴏᴡɴXHᴏꜱᴛɪɴɢ 〕━╮ㅤ</b>\n\n"
        f"<b>👤 Nᴀᴍᴇ     :</b> <b>{h(full_name)}</b>\n"
        f"<b>🆔 Uꜱᴇʀ ID  :</b> <b><code>{u.id}</code></b>\n"
        f"<b>🍁 Pʟᴀɴ     :</b> <b>{pl.get('emoji','📦')} {pl['name']}</b>\n"
        f"<b>📅 Exᴘɪʀʏ   :</b> <b><code>{expiry_str}</code></b>\n\n"
        f"<b>📁 Sᴛᴏʀᴀɢᴇ Uꜱᴇᴅ</b>\n"
        f"{s_bar}\n\n"
        f"<b>{_files_line}</b>\n\n"
        f"<b>🚀 Eɴᴊᴏʏ Yᴏᴜʀ Hᴏꜱᴛɪɴɢ Exᴘᴇʀɪᴇɴᴄᴇ!</b>\n"
        f"<b>Uꜱᴇ Bᴜᴛᴛᴏɴꜱ Bᴇʟᴏᴡ 👇</b>"
    )
    if update.message:
        await update.message.reply_text(text, reply_markup=kb_main(), parse_mode=ParseMode.HTML)
    else:
        try:
            await update.callback_query.edit_message_text(text, reply_markup=kb_main(), parse_mode=ParseMode.HTML)
        except Exception:
            await update.callback_query.message.reply_text(text, reply_markup=kb_main(), parse_mode=ParseMode.HTML)

async def cb_home(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await update.callback_query.answer()
    clr_st(ctx)
    await cmd_start(update, ctx)

#  PROFILE PAGE

def _build_profile_text(uid: int, full_name: str) -> str:
    check_expiry(uid)
    usr = get_user(uid) or {"plan": "free", "expiry": None, "bots": []}
    plan_key = usr.get("plan", "free")
    if plan_key not in PLANS:
        plan_key = "free"
    pl = PLANS[plan_key]

    # Expiry line — append days-remaining for paid, non-lifetime plans.
    raw_expiry = usr.get("expiry")
    expiry_str = fmt_expiry(raw_expiry)
    if raw_expiry and plan_key not in ("free", "lifetime"):
        try:
            days_left = (_parse_dt(raw_expiry).date() - _now_ist().date()).days
            if days_left >= 0:
                expiry_str = f"{expiry_str} ({days_left} day{'s' if days_left != 1 else ''} left)"
        except Exception:
            pass

    # RAM line — show the admin's custom override (with a note) if one is
    # set on this user, otherwise fall back to the plan's default RAM cap.
    custom_ram = usr.get("custom_ram_mb")
    if custom_ram is not None:
        ram_cap_val = custom_ram
        ram_str = "Uɴʟɪᴍɪᴛᴇᴅ ♾️" if custom_ram == UNLIMITED_SENTINEL else f"{custom_ram} MB"
        ram_line = f"<b>🧠 Rᴀᴍ Aʟʟᴏᴡᴇᴅ :</b> <b>{ram_str}</b> <b>(Cᴜꜱᴛᴏᴍ)</b>"
    else:
        ram_cap_val = pl.get("ram_mb", 0)
        ram_str = "Uɴʟɪᴍɪᴛᴇᴅ ♾️" if ram_cap_val == UNLIMITED_SENTINEL else f"{ram_cap_val} MB"
        ram_line = f"<b>🧠 Rᴀᴍ Aʟʟᴏᴡᴇᴅ :</b> <b>{ram_str}</b> <b>({pl['name']} Pʟᴀɴ)</b>"

    lim = get_file_limit(uid)
    used = bot_count(uid)
    unlimited_files = pl.get("file_limit", 0) == UNLIMITED_SENTINEL
    files_str = f"{used}/♾️" if unlimited_files else f"{used}/{lim}"

    member_since = usr.get("member_since") or "Unknown"

    sync_statuses()
    bots = user_bots(uid)
    running  = [b for b in bots if b.get("status") == "running"]
    stopped  = [b for b in bots if b.get("status") == "stopped"]
    errored  = [b for b in bots if b.get("status") not in ("running", "stopped")]

    # Live RAM usage total across running bots, vs. the plan/custom cap.
    ram_used_total = 0.0
    ram_used_known = True
    for b in running:
        v = get_bot_ram_mb(b["bot_id"])
        if v is None:
            ram_used_known = False
        else:
            ram_used_total += v
    if ram_used_known and running:
        ram_cap_str = "♾️" if ram_cap_val == UNLIMITED_SENTINEL else f"{ram_cap_val} MB"
        ram_used_line = f"<b>📊 Rᴀᴍ Uꜱᴇᴅ    :</b> <b>{ram_used_total:.1f} MB / {ram_cap_str}</b>"
    else:
        ram_used_line = None

    lines = [
        "<b>👤 Yᴏᴜʀ Pʀᴏꜰɪʟᴇ</b>",
        "┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"<b>👤 Nᴀᴍᴇ        :</b> <b>{h(full_name)}</b>",
        f"<b>🆔 Uꜱᴇʀ ID     :</b> <b><code>{uid}</code></b>",
        f"<b>🍁 Pʟᴀɴ        :</b> <b>{pl.get('emoji','📦')} {pl['name']}</b>",
        f"<b>📅 Exᴘɪʀʏ      :</b> <b><code>{expiry_str}</code></b>",
        ram_line,
    ]
    if ram_used_line:
        lines.append(ram_used_line)
    lines.append(f"<b>📦 Fɪʟᴇꜱ       :</b> <b>{files_str}</b>")
    lines.append(f"<b>🗓 Mᴇᴍʙᴇʀ Sɪɴᴄᴇ:</b> <b>{h(member_since)}</b>")
    lines.append("")
    lines.append(f"<b>🤖 Yᴏᴜʀ Bᴏᴛꜱ ({len(bots)} Tᴏᴛᴀʟ)</b>")
    lines.append("┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈")
    lines.append(f"🟢 Running : {len(running)}")
    lines.append(f"🔴 Stopped : {len(stopped)}")
    lines.append(f"🟡 Error   : {len(errored)}")
    lines.append("")

    if running:
        for b in running:
            ram_mb = get_bot_ram_mb(b["bot_id"])
            ram_disp = f"{ram_mb:.1f} MB" if ram_mb is not None else "N/A"
            uname = b.get("project_name") or b.get("file_name", "bot")
            lines.append(f"🟢 @{h(uname)} — {ram_disp} • ⏱ {h(bot_uptime(b))}")
    else:
        lines.append("<b>Nᴏ Bᴏᴛꜱ Cᴜʀʀᴇɴᴛʟʏ Rᴜɴɴɪɴɢ.</b>")

    return "\n".join(lines)


def _kb_profile(uid: int) -> InlineKeyboardMarkup:
    # Always a 2x2 grid — the bottom-left slot swaps between a generic
    # "Plans" link and an urgent "Renew Plan" prompt depending on expiry.
    usr = get_user(uid) or {}
    plan_key = usr.get("plan", "free")
    raw_expiry = usr.get("expiry")
    bottom_left = InlineKeyboardButton("💸 Pᴀɪᴅ Pʟᴀɴꜱ", callback_data="plans", style="primary")
    if raw_expiry and plan_key not in ("free", "lifetime"):
        try:
            days_left = (_parse_dt(raw_expiry).date() - _now_ist().date()).days
            if 0 <= days_left <= 7:
                bottom_left = InlineKeyboardButton("💸 Rᴇɴᴇᴡ Pʟᴀɴ", callback_data="plans", style="primary")
        except Exception:
            pass
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("🔄 Rᴇꜰʀᴇꜱʜ", callback_data="profile_refresh", style="primary"),
         InlineKeyboardButton("🤖 Mʏ Bᴏᴛꜱ", callback_data="mybots", style="primary")],
        [bottom_left,
         InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
    ])


async def cmd_profile(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    u = update.effective_user
    if is_banned(u.id):
        if update.message:
            await update.message.reply_text("<b>🚫 Yᴏᴜ'ʀᴇ Bᴀɴɴᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Yᴏᴜ Nᴏ Lᴏɴɢᴇʀ Hᴀᴠᴇ Aᴄᴄᴇꜱꜱ Tᴏ Tʜɪꜱ Bᴏᴛ.</b>", parse_mode=ParseMode.HTML)
        return
    if not await check_force_join(update, ctx):
        return
    full_name = " ".join(x for x in [u.first_name, u.last_name] if x) or "N/A"
    ensure_user(u.id, u.username or "", u.first_name or "")
    text = _build_profile_text(u.id, full_name)
    if update.message:
        await update.message.reply_text(
            text, reply_markup=_kb_profile(u.id), parse_mode=ParseMode.HTML,
            reply_to_message_id=update.message.message_id,
        )
    else:
        try:
            await update.callback_query.edit_message_text(text, reply_markup=_kb_profile(u.id), parse_mode=ParseMode.HTML)
        except Exception:
            await update.callback_query.message.reply_text(text, reply_markup=_kb_profile(u.id), parse_mode=ParseMode.HTML)


async def cb_profile_refresh(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    await update.callback_query.answer("Rᴇꜰʀᴇꜱʜᴇᴅ ✅")
    u = update.effective_user
    full_name = " ".join(x for x in [u.first_name, u.last_name] if x) or "N/A"
    text = _build_profile_text(u.id, full_name)
    try:
        await update.callback_query.edit_message_text(text, reply_markup=_kb_profile(u.id), parse_mode=ParseMode.HTML)
    except BadRequest as e:
        if "not modified" not in str(e).lower():
            raise

#  PLANS PAGE

async def cb_plans(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    qr_set = bool(get_setting("payment_qr","")) or _payment_mode() == "gateway"
    buy_row = [[InlineKeyboardButton("💳 Bᴜʏ A Pʟᴀɴ", callback_data="plans_buy", style="success")]] if qr_set else []
    all_pl = get_all_plans()

    def _price_sort_key(item):
        pk, pl = item
        if pk == "free":
            return -1
        price_str = pl.get("price", "")
        m = re.search(r"[\d,]+", price_str.replace(",", ""))
        try:
            return float(m.group().replace(",", "")) if m else 9999999
        except Exception:
            return 9999999

    sorted_plans = sorted(all_pl.items(), key=_price_sort_key)
    blocks = []
    for pk, pl in sorted_plans:
        emoji = pl.get("emoji", "📦")
        name = pl.get("name", pk)
        price = pl.get("price", "N/A")
        lim = pl.get("file_limit", 0)
        runs = pl.get("run_limit", 0)
        ram = pl.get("ram_mb", 0)
        if lim == UNLIMITED_SENTINEL or runs == UNLIMITED_SENTINEL or ram == UNLIMITED_SENTINEL:
            detail = "Uɴʟɪᴍɪᴛᴇᴅ Eᴠᴇʀʏᴛʜɪɴɢ, Fᴏʀᴇᴠᴇʀ"
        else:
            ram_str = f"{ram/1024:g}GB" if ram >= 1024 else f"{ram}MB"
            detail = f"{lim} Fɪʟᴇꜱ · {runs} Bᴏᴛꜱ · {ram_str} RAM"
        blocks.append(
            f"{emoji} <b>{name}</b> <b>—</b> <b>{price}</b>\n"
            f"   <b>└</b> {detail}"
        )

    plan_text = "\n\n".join(blocks)
    await _edit_or_resend(
        q,
        "💰 <b>Hᴏꜱᴛɪɴɢ Pʟᴀɴꜱ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n\n"
        f"{plan_text}\n\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Tᴀᴘ 💳 Bᴜʏ A Pʟᴀɴ Bᴇʟᴏᴡ, Oʀ Mᴇꜱꜱᴀɢᴇ @{DEVELOPER_USERNAME}</b>",
        reply_markup=InlineKeyboardMarkup([
            *buy_row,
            [InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
        ]),
        parse_mode=ParseMode.HTML,
    )

async def cb_plans_buy(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    all_pl = get_all_plans()

    def _price_sort_key_buy(item):
        pk, pl = item
        if pk == "free":
            return 9999999  # hide free from buy list
        price_str = pl.get("price", "")
        m = re.search(r"[\d,]+", price_str.replace(",", ""))
        try:
            return float(m.group().replace(",", "")) if m else 9999998
        except Exception:
            return 9999998

    sorted_plans = sorted(
        [(pk, pl) for pk, pl in all_pl.items() if pk != "free"],
        key=_price_sort_key_buy,
    )
    rows = []
    for pk, pl in sorted_plans:
        rows.append([InlineKeyboardButton(f"{pl['emoji']} {pl['name']} — {pl['price']}", callback_data=f"buy_plan_{pk}", style="success")])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="plans", style="primary")])
    clr_st(ctx)  # leaving any in-progress payment (e.g. cancelling from the QR screen)
    await _edit_or_resend(
        q,
        "💳 <b>Sᴇʟᴇᴄᴛ Pʟᴀɴ Tᴏ Pᴜʀᴄʜᴀꜱᴇ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴇʟᴇᴄᴛ Yᴏᴜʀ Dᴇꜱɪʀᴇᴅ Pʟᴀɴ Bᴇʟᴏᴡ:</b>",
        reply_markup=InlineKeyboardMarkup(rows),
        parse_mode=ParseMode.HTML,
    )

async def cb_buy_plan(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    plan_key = q.data.split("buy_plan_",1)[1]
    all_pl = get_all_plans()
    if plan_key not in all_pl:
        await q.answer("Iɴᴠᴀʟɪᴅ Pʟᴀɴ.", show_alert=True)
        return
    pl = all_pl[plan_key]
    if _payment_mode() == "gateway":
        await _gw_start_checkout(q, ctx, plan_key, pl)
        return
    qr_path = get_setting("payment_qr","")
    upi_id  = get_setting("payment_upi","").strip()
    set_st(ctx, "awaiting_payment_ss", payment_plan=plan_key)
    upi_line = f"📲 <b>UPI ID:</b> <code>{h(upi_id)}</code>\n\n" if upi_id else ""
    duration_note = "<b>(Oɴᴇ-ᴛɪᴍᴇ Pᴀʏᴍᴇɴᴛ — Nᴏ Rᴇɴᴇᴡᴀʟ Eᴠᴇʀ)</b>" if plan_key == "lifetime" else ""
    caption = bold_plain(
        f"💳 <b>Pᴀʏᴍᴇɴᴛ — {pl['emoji']} {pl['name']}</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"💰 <b>Aᴍᴏᴜɴᴛ:</b> <b>{pl['price']}</b> {duration_note}\n\n"
        f"{upi_line}"
        f"<b>Sᴛᴇᴘꜱ:</b>\n"
        f"<b>1️⃣ Sᴄᴀɴ Tʜᴇ QR Cᴏᴅᴇ Aɴᴅ Pᴀʏ</b> <b>{pl['price']}</b>"
        + (f"\n   <b>Oʀ Pᴀʏ Tᴏ UPI: <code>{h(upi_id)}</code></b>" if upi_id else "") +
        f"\n<b>2️⃣ Tᴀᴋᴇ A Sᴄʀᴇᴇɴꜱʜᴏᴛ Oꜰ Yᴏᴜʀ Pᴀʏᴍᴇɴᴛ</b>\n"
        f"<b>3️⃣ Sᴇɴᴅ Tʜᴇ Sᴄʀᴇᴇɴꜱʜᴏᴛ Hᴇʀᴇ</b>\n\n"
        f"<b>Yᴏᴜʀ Pᴀʏᴍᴇɴᴛ Wɪʟʟ Bᴇ Vᴇʀɪꜰɪᴇᴅ Bʏ Tʜᴇ Oᴡɴᴇʀ Aɴᴅ Yᴏᴜʀ Pʟᴀɴ Wɪʟʟ Bᴇ Aᴄᴛɪᴠᴀᴛᴇᴅ.</b>"
    )
    kb = InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="plans_buy", style="danger")]])
    if qr_path and os.path.exists(qr_path):
        try:
            with open(qr_path,"rb") as f:
                await q.message.reply_photo(photo=f, caption=caption, parse_mode=ParseMode.HTML, reply_markup=kb)
            await q.delete_message()
            return
        except Exception:
            pass
    await q.edit_message_text(caption, parse_mode=ParseMode.HTML, reply_markup=kb)


#  FAMPAY GATEWAY — user-facing handlers

async def _gw_show_error(q, ctx, text: str, plan_key: str):
    text = bold_plain(text)
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("🔄 Tʀʏ Aɢᴀɪɴ", callback_data=f"buy_plan_{plan_key}", style="success")],
        [InlineKeyboardButton("🏠 Hᴏᴍᴇ",      callback_data="home", style="primary")],
    ])
    try:
        await q.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=kb)
    except Exception:
        await ctx.bot.send_message(chat_id=q.message.chat_id, text=text, parse_mode=ParseMode.HTML, reply_markup=kb)

async def _gw_start_checkout(q, ctx, plan_key: str, pl: dict):
    uid = q.from_user.id
    chat_id = q.message.chat_id
    clr_st(ctx)
    amount = _gw_parse_amount(pl.get("price", ""))
    if amount is None:
        await _gw_show_error(
            q, ctx,
            "❌ <b>Pʟᴀɴ Pʀɪᴄᴇ Iɴᴠᴀʟɪᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"<b>Tʜɪꜱ Pʟᴀɴ Hᴀꜱ Nᴏ Vᴀʟɪᴅ Pʀɪᴄᴇ Sᴇᴛ. Cᴏɴᴛᴀᴄᴛ @{DEVELOPER_USERNAME}.</b>",
            plan_key,
        )
        return

    # Re-use a still-valid QR for the same plan instead of spamming new orders.
    now = time.time()
    for o in gw_all_orders().values():
        if (int(o.get("uid", 0)) == uid and o.get("plan") == plan_key
                and o.get("status") == "pending" and not o.get("closed")
                and float(o["expires_ts"]) - now > 30):
            await _gw_delete_qr_message(ctx.bot, o)
            new_id = await _gw_send_qr(ctx.bot, {**o, "chat_id": chat_id})
            gw_update_order(o["order_id"], {"qr_msg_id": new_id, "chat_id": chat_id, "left": False})
            try:
                await q.delete_message()
            except Exception:
                pass
            return

    try:
        await q.edit_message_text(
            "⏳ <b>Gᴇɴᴇʀᴀᴛɪɴɢ Yᴏᴜʀ Pᴀʏᴍᴇɴᴛ QR…</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Pʟᴇᴀꜱᴇ Wᴀɪᴛ A Mᴏᴍᴇɴᴛ.</b>",
            parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass

    data = await _gw_api_get(_gw_create_url(amount))
    order_id = re.sub(r"[^A-Za-z0-9_-]", "", str((data or {}).get("order_id") or ""))
    if not data or not _gw_truthy(data.get("success")) or not order_id:
        await _gw_show_error(
            q, ctx,
            "❌ <b>QR Gᴇɴᴇʀᴀᴛɪᴏɴ Fᴀɪʟᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            "<b>Tʜᴇ Pᴀʏᴍᴇɴᴛ Gᴀᴛᴇᴡᴀʏ Iꜱ Nᴏᴛ Rᴇꜱᴘᴏɴᴅɪɴɢ Rɪɢʜᴛ Nᴏᴡ.\n"
            f"Pʟᴇᴀꜱᴇ Tʀʏ Aɢᴀɪɴ Iɴ A Mᴏᴍᴇɴᴛ Oʀ Cᴏɴᴛᴀᴄᴛ @{DEVELOPER_USERNAME}.</b>",
            plan_key,
        )
        return

    try:
        ttl = int(data.get("expires_in") or GW_DEFAULT_TTL)
    except (TypeError, ValueError):
        ttl = GW_DEFAULT_TTL
    ttl = max(60, min(ttl, 3600))

    qr_url = str(data.get("qr_url") or "")
    qr_path = os.path.join(GW_QR_DIR, f"{order_id}.png")
    try:
        await asyncio.to_thread(_gw_download_qr_sync, qr_url, qr_path)
    except Exception as e:
        log.warning("gateway QR download failed (%s) — will fall back to sending the URL", type(e).__name__)
        qr_path = ""

    created = time.time()
    order = {
        "order_id": order_id,
        "payment_id": str(data.get("payment_id") or ""),
        "uid": uid, "plan": plan_key,
        "amount": amount,
        "upi_id": str(data.get("upi_id") or FAMPAY_UPI),
        "qr_url": qr_url, "qr_path": qr_path,
        "chat_id": chat_id, "qr_msg_id": None,
        "created_ts": created,
        "expires_ts": created + ttl,
        "hard_deadline": created + ttl + GW_LATE_GRACE,
        "status": "pending", "closed": False, "left": False,
    }
    order["qr_msg_id"] = await _gw_send_qr(ctx.bot, order)
    gw_save_order(order)
    gw_prune_orders()
    _gw_start_watch(ctx.bot, order_id)
    try:
        await q.delete_message()          # remove the "Generating…" message
    except Exception:
        pass

async def cb_gw_paid(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """✅ I Have Paid — run an immediate status check."""
    q = update.callback_query
    order_id = q.data.split("gw_paid_", 1)[1]
    o = gw_get_order(order_id)
    if not o or int(o.get("uid", 0)) != q.from_user.id:
        await q.answer("❌ Oʀᴅᴇʀ Nᴏᴛ Fᴏᴜɴᴅ.", show_alert=True)
        return
    st = o.get("status")
    if st == "verified":
        await q.answer("✅ Aʟʀᴇᴀᴅʏ Vᴇʀɪꜰɪᴇᴅ — Yᴏᴜʀ Pʟᴀɴ Iꜱ Aᴄᴛɪᴠᴇ!", show_alert=True)
        return
    if st != "pending":
        await q.answer("❌ Tʜɪꜱ QR Hᴀꜱ Exᴘɪʀᴇᴅ. Pʟᴇᴀꜱᴇ Gᴇɴᴇʀᴀᴛᴇ A Nᴇᴡ Oɴᴇ.", show_alert=True)
        return
    if time.time() - float(o.get("last_manual_check", 0)) < 4:
        await q.answer("⏳ Cʜᴇᴄᴋɪɴɢ… Pʟᴇᴀꜱᴇ Wᴀɪᴛ A Fᴇᴡ Sᴇᴄᴏɴᴅꜱ.")
        return
    gw_update_order(order_id, {"last_manual_check": time.time()})
    verdict = await _gw_check_and_handle(ctx.bot, order_id)
    if verdict == "paid":
        await q.answer("✅ Pᴀʏᴍᴇɴᴛ Fᴏᴜɴᴅ! Aᴄᴛɪᴠᴀᴛɪɴɢ Yᴏᴜʀ Pʟᴀɴ…")
    elif verdict == "mismatch":
        await q.answer("⚠️ Aᴍᴏᴜɴᴛ Mɪꜱᴍᴀᴛᴄʜ — Tʜᴇ Oᴡɴᴇʀ Hᴀꜱ Bᴇᴇɴ Aʟᴇʀᴛᴇᴅ.", show_alert=True)
    else:
        await q.answer(
            "⏳ Pᴀʏᴍᴇɴᴛ Nᴏᴛ Rᴇᴄᴇɪᴠᴇᴅ Yᴇᴛ.\nIꜰ Yᴏᴜ'ᴠᴇ Aʟʀᴇᴀᴅʏ Pᴀɪᴅ, Gɪᴠᴇ Iᴛ A Fᴇᴡ Sᴇᴄᴏɴᴅꜱ — "
            "Wᴇ Kᴇᴇᴘ Cʜᴇᴄᴋɪɴɢ Aᴜᴛᴏᴍᴀᴛɪᴄᴀʟʟʏ.",
            show_alert=True,
        )

async def cb_gw_home(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """🏠 Back to Home from the QR screen. The order keeps being watched in the
    background, so a user who already paid still gets their plan."""
    q = update.callback_query
    order_id = q.data.split("gw_home_", 1)[1]
    o = gw_get_order(order_id)
    if o and int(o.get("uid", 0)) == q.from_user.id and not o.get("closed"):
        gw_update_order(order_id, {"left": True})
    await cb_home(update, ctx)            # answers the query + sends the home screen
    try:
        await q.message.delete()          # drop the QR photo
    except Exception:
        pass


#  REDEEM

async def cb_redeem(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "redeem")
    await q.edit_message_text(
        "🎫 <b>Rᴇᴅᴇᴇᴍ Pʀᴇᴍɪᴜᴍ Cᴏᴅᴇ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "📩 <b>Sᴇɴᴅ Yᴏᴜʀ Cᴏᴅᴇ Bᴇʟᴏᴡ.</b>\n"
        "<b>Exᴀᴍᴘʟᴇ: <code>UNX-ABC-12345</code></b>\n\n"
        f"<b>Dᴏɴ'ᴛ Hᴀᴠᴇ Oɴᴇ? Cᴏɴᴛᴀᴄᴛ @{DEVELOPER_USERNAME}</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="home", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

#  HELP

async def cb_help(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if _payment_mode() == "gateway":
        _pay_help = (
            "💳 <b>Bᴜʏɪɴɢ A Pʟᴀɴ</b>\n"
            "   <b>└ Tᴀᴘ</b> <b>💸 Pᴀɪᴅ Pʟᴀɴꜱ</b> → <b>💳 Bᴜʏ A Pʟᴀɴ</b> <b>Aɴᴅ Pɪᴄᴋ A Pʟᴀɴ.</b>\n"
            "   <b>└ Sᴄᴀɴ Tʜᴇ QR (Oʀ Pᴀʏ Tᴏ Tʜᴇ UPI ID) — Pᴀʏ Tʜᴇ</b> <b>Exᴀᴄᴛ Aᴍᴏᴜɴᴛ</b><b>.</b>\n"
            "   <b>└ Tᴀᴘ</b> <b>✅ I Hᴀᴠᴇ Pᴀɪᴅ</b> <b>— Pᴀʏᴍᴇɴᴛ Iꜱ Cʜᴇᴄᴋᴇᴅ Aᴜᴛᴏᴍᴀᴛɪᴄᴀʟʟʏ.</b>\n"
            "   <b>└ Yᴏᴜʀ Pʟᴀɴ Aᴄᴛɪᴠᴀᴛᴇꜱ</b> <b>Iɴꜱᴛᴀɴᴛʟʏ</b><b>, Nᴏ Sᴄʀᴇᴇɴꜱʜᴏᴛ Nᴇᴇᴅᴇᴅ.</b>\n"
            "   <b>└ Eᴀᴄʜ QR Iꜱ Vᴀʟɪᴅ Fᴏʀ</b> <b>15 Mɪɴᴜᴛᴇꜱ</b><b>; Iꜰ Iᴛ Exᴘɪʀᴇꜱ, Jᴜꜱᴛ Gᴇɴᴇʀᴀᴛᴇ A Nᴇᴡ Oɴᴇ.</b>\n\n"
        )
    else:
        _pay_help = (
            "💳 <b>Bᴜʏɪɴɢ A Pʟᴀɴ</b>\n"
            "   <b>└ Tᴀᴘ</b> <b>💸 Pᴀɪᴅ Pʟᴀɴꜱ</b> → <b>💳 Bᴜʏ A Pʟᴀɴ</b> <b>Aɴᴅ Pɪᴄᴋ A Pʟᴀɴ.</b>\n"
            "   <b>└ Sᴄᴀɴ Tʜᴇ QR (Oʀ Pᴀʏ Tᴏ Tʜᴇ UPI ID) Aɴᴅ Pᴀʏ Tʜᴇ Pʟᴀɴ Aᴍᴏᴜɴᴛ.</b>\n"
            "   <b>└ Sᴇɴᴅ A</b> <b>Sᴄʀᴇᴇɴꜱʜᴏᴛ</b> <b>Oꜰ Yᴏᴜʀ Pᴀʏᴍᴇɴᴛ Iɴ Tʜᴇ Cʜᴀᴛ.</b>\n"
            "   <b>└ Tʜᴇ Oᴡɴᴇʀ Vᴇʀɪꜰɪᴇꜱ Iᴛ Aɴᴅ Yᴏᴜʀ Pʟᴀɴ Gᴇᴛꜱ Aᴄᴛɪᴠᴀᴛᴇᴅ.</b>\n\n"
        )
    await q.edit_message_text(
        bold_plain(
        "❓ <b>Hᴏᴡ Tᴏ Uꜱᴇ UɴᴋɴᴏᴡɴXHᴏꜱᴛɪɴɢ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "🚀 <b>Gᴇᴛᴛɪɴɢ Sᴛᴀʀᴛᴇᴅ</b>\n"
        "   <b>└ Tᴀᴘ</b> <b>➕ Uᴘʟᴏᴀᴅ Bᴏᴛ</b> <b>Tᴏ Uᴘʟᴏᴀᴅ Yᴏᴜʀ Bᴏᴛ Fɪʟᴇ.</b>\n"
        "   <b>└ Sᴜᴘᴘᴏʀᴛᴇᴅ:</b> <code>.py</code> <b>Oɴʟʏ</b>\n"
        "   <b>└ Mᴀxɪᴍᴜᴍ Fɪʟᴇ Sɪᴢᴇ:</b> <b>25 MB</b>\n\n"
        "🤖 <b>Mᴀɴᴀɢɪɴɢ Yᴏᴜʀ Bᴏᴛꜱ</b>\n"
        "   <b>└ Tᴀᴘ</b> <b>🤖 Mʏ Bᴏᴛꜱ</b> <b>Tᴏ Sᴇᴇ Aʟʟ Yᴏᴜʀ Uᴘʟᴏᴀᴅᴇᴅ Fɪʟᴇꜱ.</b>\n"
        "   <b>└ Uꜱᴇ</b> <b>▶️ Sᴛᴀʀᴛ</b><b>,</b> <b>❌ Sᴛᴏᴘ</b><b>,</b> <b>🔄 Rᴇꜱᴛᴀʀᴛ</b> <b>Bᴜᴛᴛᴏɴꜱ.</b>\n"
        "   <b>└ Vɪᴇᴡ</b> <b>📋 Lᴏɢꜱ</b> <b>Fᴏʀ Aɴʏ Eʀʀᴏʀꜱ.</b>\n"
        "   <b>└ Uꜱᴇ</b> <b>👤 Tʀᴀɴꜱꜰᴇʀ</b> <b>Tᴏ Tʀᴀɴꜱꜰᴇʀ Oᴡɴᴇʀꜱʜɪᴘ.</b>\n\n"
        "📦 <b>Iɴꜱᴛᴀʟʟɪɴɢ Pᴀᴄᴋᴀɢᴇꜱ</b>\n"
        "   <b>└ Tᴀᴘ</b> <b>📦 Iɴꜱᴛᴀʟʟ Pɪᴘ</b> <b>Tᴏ Iɴꜱᴛᴀʟʟ Pʏᴛʜᴏɴ Pᴀᴄᴋᴀɢᴇꜱ.</b>\n"
        "   <b>└ Yᴏᴜ Cᴀɴ Sᴇɴᴅ Jᴜꜱᴛ Tʜᴇ Nᴀᴍᴇ:</b> <code>requests</code>\n"
        "   <b>└ Oʀ Fᴜʟʟ Pɪᴘ Cᴏᴍᴍᴀɴᴅ:</b> <code>pip install requests</code>\n\n"
        "💰 <b>Pʟᴀɴꜱ &amp; Uᴘɢʀᴀᴅᴇ</b>\n"
        "   <b>└ Fʀᴇᴇ Pʟᴀɴ: 2 Fɪʟᴇꜱ, 2 Rᴜɴɴɪɴɢ Bᴏᴛꜱ.</b>\n"
        "   <b>└ Lɪꜰᴇᴛɪᴍᴇ Pʟᴀɴ: ♾️ Uɴʟɪᴍɪᴛᴇᴅ Fɪʟᴇꜱ, Fᴏʀᴇᴠᴇʀ.</b>\n"
        "   <b>└ Tᴀᴘ</b> <b>💸 Pᴀɪᴅ Pʟᴀɴꜱ</b> <b>Tᴏ Sᴇᴇ Aʟʟ Pᴀɪᴅ Pʟᴀɴꜱ.</b>\n"
        "   <b>└ Uꜱᴇ</b> <b>🎫 Rᴇᴅᴇᴇᴍ Cᴏᴅᴇ</b> <b>Tᴏ Aᴄᴛɪᴠᴀᴛᴇ A Pʟᴀɴ.</b>\n\n"
        + _pay_help +
        "🎫 <b>Rᴇᴅᴇᴇᴍ Cᴏᴅᴇ</b>\n"
        "   <b>└ Gᴇᴛ A Cᴏᴅᴇ Fʀᴏᴍ Tʜᴇ admin/owner.</b>\n"
        "   <b>└ Cᴏᴅᴇꜱ Hᴀᴠᴇ A Uꜱᴀɢᴇ Lɪᴍɪᴛ — Oɴᴄᴇ Iᴛ Hɪᴛꜱ Tʜᴇ Mᴀx, Iᴛ Exᴘɪʀᴇꜱ.</b>\n\n"
        "⏳ <b>Aᴘᴘʀᴏᴠᴀʟ (Fʀᴇᴇ Uꜱᴇʀꜱ)</b>\n"
        "   <b>└ Fʀᴇᴇ Uꜱᴇʀꜱ Nᴇᴇᴅ Oᴡɴᴇʀ Aᴘᴘʀᴏᴠᴀʟ Bᴇꜰᴏʀᴇ Tʜᴇɪʀ Bᴏᴛ Cᴀɴ Rᴜɴ.</b>\n"
        "   <b>└ Yᴏᴜ'ʟʟ Bᴇ Nᴏᴛɪꜰɪᴇᴅ Oɴᴄᴇ Aᴘᴘʀᴏᴠᴇᴅ Oʀ Rᴇᴊᴇᴄᴛᴇᴅ.</b>\n\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Nᴇᴇᴅ Hᴇʟᴘ? Cᴏɴᴛᴀᴄᴛ @{DEVELOPER_USERNAME}</b>"),
        reply_markup=kb_back("home"),
        parse_mode=ParseMode.HTML,
    )

#  BOT UPTIME / STATS (User)

async def cb_bot_uptime(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    sync_statuses()
    real_uptime = fmt_duration((_now_ist() - START_TIME).total_seconds())
    custom_uptime = get_setting("custom_uptime","").strip()
    # If the admin set a custom uptime value, it REPLACES the real computed
    # main-bot uptime shown to users (instead of just being an extra line).
    uptime = custom_uptime if custom_uptime else real_uptime
    uid = update.effective_user.id
    bots = user_bots(uid)
    running = [b for b in bots if _live_status(b) == "running"]
    lines = []
    for b in running[:10]:
        proc_info = get_bot_proc_info(b["bot_id"])
        line = f"🟢 <code>{h(b['file_name'])}</code> <b>—</b> <b>{h(bot_uptime(b))}</b>"
        if proc_info.get("ram"):
            line += f" <b>|</b> <b>RAM: {h(proc_info['ram'])}</b>"
        lines.append(line)
    user_part = "\n".join(lines) if lines else "<b>Nᴏ Rᴜɴɴɪɴɢ Bᴏᴛꜱ.</b>"
    await q.edit_message_text(
        f"⏱️ <b>Bᴏᴛ Uᴘᴛɪᴍᴇ &amp; Sᴛᴀᴛꜱ</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"🌐 <b>Mᴀɪɴ Bᴏᴛ Uᴘᴛɪᴍᴇ:</b> <code>{h(uptime)}</code>\n\n"
        f"<b>Yᴏᴜʀ Rᴜɴɴɪɴɢ Bᴏᴛꜱ:</b>\n{user_part}",
        reply_markup=kb_back("home"),
        parse_mode=ParseMode.HTML,
    )

async def cb_user_stats(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    sync_statuses()
    uid = update.effective_user.id
    check_expiry(uid)
    usr = get_user(uid) or {}
    bots = user_bots(uid)
    running = [b for b in bots if _live_status(b) == "running"]
    plan = usr.get("plan","free")
    if plan not in PLANS:
        plan = "free"
    pl = PLANS[plan]
    sys_info = get_system_stats()
    lines = [
        f"📊 <b>Yᴏᴜʀ Sᴛᴀᴛꜱ</b>",
        f"┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"",
        f"👤 <b>Pʟᴀɴ:</b> {pl['emoji']} <b>{pl['name']}</b>",
        f"📁 <b>Fɪʟᴇꜱ Uᴘʟᴏᴀᴅᴇᴅ:</b> <b>{len(bots)}</b>",
        f"🟢 <b>Rᴜɴɴɪɴɢ Bᴏᴛꜱ:</b> <b>{len(running)}</b>",
        f"🗓 <b>Exᴘɪʀʏ:</b> {fmt_expiry(usr.get('expiry'))}",
        f"",
        f"🌐 <b>Sᴇʀᴠᴇʀ Sᴛᴀᴛꜱ</b>",
        f"┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈",
    ]
    if sys_info.get("cpu"):
        lines.append(f"⚙️ <b>CPU:</b> <code>{sys_info['cpu']}</code>")
    if sys_info.get("ram_used"):
        lines.append(f"💾 <b>RAM:</b> <code>{sys_info['ram_used']} / {sys_info['ram_total']} ({sys_info['ram_pct']})</code>")
    if sys_info.get("disk_used"):
        lines.append(f"💿 <b>Dɪꜱᴋ:</b> <code>{sys_info['disk_used']} / {sys_info['disk_total']}</code>")
    if sys_info.get("bot_ram"):
        lines.append(f"🤖 <b>Bᴏᴛ RAM:</b> <code>{sys_info['bot_ram']}</code>")
    uptime = fmt_duration((_now_ist() - START_TIME).total_seconds())
    lines.append(f"⏱️ <b>Bᴏᴛ Uᴘᴛɪᴍᴇ:</b> <code>{h(uptime)}</code>")

    if running:
        lines.append(f"")
        lines.append(f"<b>Rᴜɴɴɪɴɢ Bᴏᴛ Dᴇᴛᴀɪʟꜱ:</b>")
        for b in running[:5]:
            proc_info = get_bot_proc_info(b["bot_id"])
            bot_line = f"<b>•</b> <code>{h(b['file_name'])}</code> <b>—</b> {h(bot_uptime(b))}"
            if proc_info.get("ram"):
                bot_line += f" | RAM: {proc_info['ram']}"
            if proc_info.get("cpu"):
                bot_line += f" | CPU: {proc_info['cpu']}"
            lines.append(bot_line)

    await q.edit_message_text(
        "\n".join(lines),
        reply_markup=kb_back("home"),
        parse_mode=ParseMode.HTML,
    )

#  PIP INSTALL

def kb_pip_management() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("📦 Iɴꜱᴛᴀʟʟ Pɪᴘ",   callback_data="pip_install", style="primary")],
        [InlineKeyboardButton("🗑️ Uɴɪɴꜱᴛᴀʟʟ Pɪᴘ", callback_data="pip_uninstall", style="primary")],
        [InlineKeyboardButton("🏠 Hᴏᴍᴇ",          callback_data="home", style="primary")],
    ])

async def cb_pip_management(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    clr_st(ctx)  # clear any pending pip state when returning to menu
    await q.edit_message_text(
        "⚙️ <b>Pɪᴘ Mᴀɴᴀɢᴇᴍᴇɴᴛ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Cʜᴏᴏꜱᴇ Aɴ Aᴄᴛɪᴏɴ Bᴇʟᴏᴡ:</b>",
        reply_markup=kb_pip_management(),
        parse_mode=ParseMode.HTML,
    )

async def cb_pip_install(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "pip_install")
    await q.edit_message_text(
        "📦 <b>Iɴꜱᴛᴀʟʟ Pɪᴘ Pᴀᴄᴋᴀɢᴇ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "📝 <b>Sᴇɴᴅ Tʜᴇ Pᴀᴄᴋᴀɢᴇ Nᴀᴍᴇ(ꜱ) Tᴏ Iɴꜱᴛᴀʟʟ.</b>\n\n"
        "<b>Aᴄᴄᴇᴘᴛᴇᴅ Fᴏʀᴍᴀᴛꜱ:</b>\n"
        "  <b>•</b> <code>requests</code>\n"
        "  <b>•</b> <code>pip install requests</code>\n"
        "  <b>•</b> <code>pyrogram tgcrypto</code>\n"
        "  <b>•</b> <code>python-dotenv==1.0.1</code>\n\n"
        "<b>⚠️ Oɴʟʏ Iɴꜱᴛᴀʟʟ Pᴀᴄᴋᴀɢᴇꜱ Yᴏᴜ Tʀᴜꜱᴛ.</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="pip_management", style="primary"),
             InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
        ]),
        parse_mode=ParseMode.HTML,
    )

async def cb_pip_error(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    uid = update.effective_user.id
    err = PIP_ERRORS.get(uid)
    if not err:
        await q.edit_message_text("<b>ℹ️ Nᴏ Pɪᴘ Eʀʀᴏʀ Dᴇᴛᴀɪʟꜱ Fᴏᴜɴᴅ.</b>", reply_markup=kb_pip_management(), parse_mode=ParseMode.HTML)
        return
    raw = err.get("error","")
    if len(raw) > 3000:
        raw = raw[:3000] + "\n…(truncated)"
    await q.edit_message_text(
        f"❌ <b>Pɪᴘ Eʀʀᴏʀ Dᴇᴛᴀɪʟꜱ</b>\n\n<code>{h(raw)}</code>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="pip_management", style="primary"),
             InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
        ]),
        parse_mode=ParseMode.HTML,
    )

async def cb_pip_uninstall(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "pip_uninstall")
    await q.edit_message_text(
        "🗑️ <b>Uɴɪɴꜱᴛᴀʟʟ Pɪᴘ Pᴀᴄᴋᴀɢᴇ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "📝 <b>Sᴇɴᴅ Tʜᴇ Pᴀᴄᴋᴀɢᴇ Nᴀᴍᴇ(ꜱ) Tᴏ Uɴɪɴꜱᴛᴀʟʟ.</b>\n\n"
        "<b>Aᴄᴄᴇᴘᴛᴇᴅ Fᴏʀᴍᴀᴛꜱ:</b>\n"
        "  <b>•</b> <code>requests</code>\n"
        "  <b>•</b> <code>pyrogram tgcrypto</code>\n"
        "  <b>•</b> <code>python-dotenv</code>\n\n"
        "<b>⚠️ Oɴʟʏ Uɴɪɴꜱᴛᴀʟʟ Pᴀᴄᴋᴀɢᴇꜱ Yᴏᴜ Nᴏ Lᴏɴɢᴇʀ Nᴇᴇᴅ.</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="pip_management", style="primary"),
             InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
        ]),
        parse_mode=ParseMode.HTML,
    )


#  UPLOAD

async def cb_upload(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    uid = update.effective_user.id
    # Rate limit: max 3 upload attempts per 60 seconds
    if check_rate_limit(uid, "upload", max_calls=3, window=60):
        await q.answer("⏳ Sʟᴏᴡ Dᴏᴡɴ! Wᴀɪᴛ A Mᴏᴍᴇɴᴛ Bᴇꜰᴏʀᴇ Uᴘʟᴏᴀᴅɪɴɢ Aɢᴀɪɴ.", show_alert=True)
        return
    check_expiry(uid)
    unlimited = is_unlimited(uid)
    lim  = get_file_limit(uid)
    used = bot_count(uid)
    if not unlimited and used >= lim:
        usr = get_user(uid)
        plan_key = usr.get("plan","free") if usr else "free"
        if plan_key not in PLANS:
            plan_key = "free"
        plan_name = PLANS[plan_key]["name"]
        await q.edit_message_text(
            f"❌ <b>Fɪʟᴇ Lɪᴍɪᴛ Rᴇᴀᴄʜᴇᴅ!</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"<b>Yᴏᴜʀ</b> <b>{plan_name}</b> <b>Pʟᴀɴ Aʟʟᴏᴡꜱ</b> <b>{lim}</b> <b>Fɪʟᴇ(ꜱ).</b>\n"
            f"<b>Yᴏᴜ'ʀᴇ Aᴛ</b> <b>{used}/{lim}</b><b>.</b>\n\n"
            f"<b>Uᴘɢʀᴀᴅᴇ Yᴏᴜʀ Pʟᴀɴ Tᴏ Hᴏꜱᴛ Mᴏʀᴇ Bᴏᴛꜱ.</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("💸 Uᴘɢʀᴀᴅᴇ Pʟᴀɴ", callback_data="plans", style="primary")],
                [InlineKeyboardButton("🏠 Hᴏᴍᴇ",         callback_data="home", style="primary")],
            ]), parse_mode=ParseMode.HTML,
        )
        return
    set_st(ctx, "upload")
    storage_info = "♾️ Uɴʟɪᴍɪᴛᴇᴅ Sᴛᴏʀᴀɢᴇ" if unlimited else f"{used}/{lim} Fɪʟᴇꜱ Uꜱᴇᴅ"
    await q.edit_message_text(
        f"➕ <b>Uᴘʟᴏᴀᴅ Bᴏᴛ</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"📤 <b>Sᴇɴᴅ Yᴏᴜʀ Bᴏᴛ Fɪʟᴇ Nᴏᴡ.</b>\n\n"
        f"<b>Sᴜᴘᴘᴏʀᴛᴇᴅ Fᴏʀᴍᴀᴛꜱ:</b>\n"
        f"  ✅ <code>.py</code>  <b>— Pʏᴛʜᴏɴ Bᴏᴛ</b>\n\n"
        f"📊 <b>Sᴛᴏʀᴀɢᴇ:</b> <b>{storage_info}</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="home", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

#  MY BOTS

async def cb_mybots(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    sync_statuses()
    uid  = update.effective_user.id
    bots = user_bots(uid)
    if not bots:
        await q.edit_message_text(
            "🤖 <b>Mʏ Bᴏᴛꜱ</b>\n"
            "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            "📭 <b>Yᴏᴜ Hᴀᴠᴇɴ'ᴛ Uᴘʟᴏᴀᴅᴇᴅ Aɴʏ Bᴏᴛꜱ Yᴇᴛ.\n"
            "Tᴀᴘ ➕ Uᴘʟᴏᴀᴅ Bᴏᴛ Tᴏ Gᴇᴛ Sᴛᴀʀᴛᴇᴅ!</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("➕ Uᴘʟᴏᴀᴅ Bᴏᴛ", callback_data="upload", style="success")],
                [InlineKeyboardButton("🏠 Hᴏᴍᴇ",       callback_data="home", style="primary")],
            ]), parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for b in bots:
        if b.get("pending"):
            label = f"⏳ {b['file_name']} [Pending]"
        else:
            ls = _live_status(b)
            status_icon = "🟢" if ls=="running" else ("🟡" if ls=="error" else "🔴")  # manually_stopped also gets 🔴
            label = f"{status_icon} {b['file_name']}"
        rows.append([InlineKeyboardButton(label, callback_data=f"bot_{b['bot_id']}", style="primary")])
    rows.append([InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")])
    run = sum(1 for b in bots if _live_status(b) == "running")
    await q.edit_message_text(
        f"🤖 <b>Mʏ Bᴏᴛꜱ</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"📁 <b>Tᴏᴛᴀʟ:</b> <b>{len(bots)}</b>  <b>•  🟢</b> <b>Rᴜɴɴɪɴɢ:</b> <b>{run}</b>\n\n"
        f"<b>Sᴇʟᴇᴄᴛ A Bᴏᴛ Tᴏ Mᴀɴᴀɢᴇ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_bot_detail(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    bid = q.data.split("bot_",1)[1]
    sync_statuses()
    b   = get_bot(bid)
    if not b or int(b["user_id"]) != int(update.effective_user.id):
        await q.answer("❌ Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.", show_alert=True)
        return
    await q.answer()
    await _show_bot(q, b, bid)

def _live_status(b: dict) -> str:
    """Status as it should be shown right now: if the stored status says
    'running' but the pid is actually dead/zombie, report it as stopped
    instead of trusting the (possibly stale) stored value. Belt-and-braces
    on top of sync_statuses() for any render path that doesn't call it."""
    s = b.get("status", "stopped")
    pid = b.get("pid")
    if s == "running" and (not pid or not _alive(pid)):
        return "stopped"
    return s

async def _show_bot(q, b: dict, bid: str, back: str = "mybots"):
    s   = _live_status(b)
    pid = b.get("pid")
    pending = b.get("pending", False)
    if pending:
        text = (
            f"🤖 <b>Bᴏᴛ Dᴇᴛᴀɪʟꜱ</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <b>Fɪʟᴇ:</b>   <code>{h(b['file_name'])}</code>\n"
            f"🆔 <b>ID:</b>     <code>{bid}</code>\n"
            f"📊 <b>Sᴛᴀᴛᴜꜱ:</b> ⏳ <b>Pᴇɴᴅɪɴɢ Aᴘᴘʀᴏᴠᴀʟ</b>\n\n"
            f"<b>Wᴀɪᴛɪɴɢ Fᴏʀ Oᴡɴᴇʀ Aᴘᴘʀᴏᴠᴀʟ.\nYᴏᴜ'ʟʟ Bᴇ Nᴏᴛɪꜰɪᴇᴅ Oɴᴄᴇ Aᴘᴘʀᴏᴠᴇᴅ.</b>"
        )
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("🗑️ Dᴇʟᴇᴛᴇ", callback_data=f"bact_delete_{bid}", style="danger"),
             InlineKeyboardButton("🔙 Bᴀᴄᴋ",   callback_data=back, style="primary")],
        ])
    else:
        proj  = b.get("project_name","").strip()
        ipid  = b.get("internal_pid")
        bot_username = await auto_fetch_bot_username(
            get_decrypted_bot_token(b) or extract_bot_token(b.get("file_path",""))
        )
        username_line = f"👤 <b>Uꜱᴇʀɴᴀᴍᴇ:</b> <b>@</b>{h(bot_username)}\n" if bot_username else ""
        text = (
            f"🤖 <b>Bᴏᴛ Dᴇᴛᴀɪʟꜱ</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            + (f"🔢 <b>Bᴏᴛ #:</b>   <code>{ipid}</code>\n" if ipid else "")
            + f"📄 <b>Fɪʟᴇ:</b>   <code>{h(b['file_name'])}</code>\n"
            + (f"📁 <b>Pʀᴏᴊᴇᴄᴛ:</b> <code>{h(proj)}</code>\n" if proj else "")
            + f"🆔 <b>ID:</b>     <code>{bid}</code>\n"
            + username_line
            + f"📊 <b>Sᴛᴀᴛᴜꜱ:</b> {si(s)}\n"
        )
        if pid and s == "running" and _alive(pid):
            text += f"⏱️ <b>Uᴘᴛɪᴍᴇ:</b> <code>{h(bot_uptime(b))}</code>\n"
            proc_info = get_bot_proc_info(bid)
            if proc_info.get("ram"):
                text += f"💾 <b>RAM:</b>    <code>{proc_info['ram']}</code>\n"
            if proc_info.get("cpu"):
                text += f"🖥️ <b>CPU:</b>    <code>{proc_info['cpu']}</code>\n"
        text += "\n<b>Uꜱᴇ Tʜᴇ Bᴜᴛᴛᴏɴꜱ Bᴇʟᴏᴡ Tᴏ Mᴀɴᴀɢᴇ.</b>"
        kb = kb_bot(bid, s, back)
    try:
        await q.edit_message_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except Exception as e:
        # Don't let a failed edit swallow the final status silently — make
        # sure the user always finds out whether their bot is running.
        log.warning("_show_bot: edit failed, sending fresh message instead: %s", e)
        try:
            await q.get_bot().send_message(
                chat_id=q.message.chat_id if q.message else q.from_user.id,
                text=text, reply_markup=kb, parse_mode=ParseMode.HTML,
            )
        except Exception as e2:
            log.warning("_show_bot: fallback send_message also failed: %s", e2)

async def cb_bot_action(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    parts = q.data.split("_", 2)
    if len(parts) < 3:
        await q.answer()
        return
    action, bid = parts[1], parts[2]
    b = get_bot(bid)
    if not b or int(b["user_id"]) != int(update.effective_user.id):
        await q.answer("⛔ Nᴏᴛ Yᴏᴜʀ Bᴏᴛ.", show_alert=True)
        return
    await q.answer()
    uid = update.effective_user.id

    if action == "replace":
        set_st(ctx, "user_replace_file_upload", replace_bid=bid)
        await q.edit_message_text(
            f"🔁 <b>Rᴇᴘʟᴀᴄᴇ Bᴏᴛ Fɪʟᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <b>Cᴜʀʀᴇɴᴛ:</b> <code>{h(b['file_name'])}</code>\n\n"
            f"<b>Sᴇɴᴅ Tʜᴇ Nᴇᴡ Fɪʟᴇ Nᴏᴡ.</b>\n"
            f"<b>Tʜᴇ Bᴏᴛ Wɪʟʟ Bᴇ Sᴛᴏᴘᴘᴇᴅ, Fɪʟᴇ Rᴇᴘʟᴀᴄᴇᴅ, Tʜᴇɴ Rᴇꜱᴛᴀʀᴛᴇᴅ Aᴜᴛᴏᴍᴀᴛɪᴄᴀʟʟʏ.</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data=f"bot_{bid}", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if action == "transfer":
        set_st(ctx, "user_transfer_bot", transfer_bid=bid)
        await q.edit_message_text(
            f"👤 <b>Tʀᴀɴꜱꜰᴇʀ Bᴏᴛ Oᴡɴᴇʀꜱʜɪᴘ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <b>Bᴏᴛ:</b> <code>{h(b['file_name'])}</code>\n\n"
            f"<b>Sᴇɴᴅ Tʜᴇ Uꜱᴇʀ ID Oꜰ Tʜᴇ Nᴇᴡ Oᴡɴᴇʀ.</b>\n"
            f"<b>Tʜᴇ Nᴇᴡ Uꜱᴇʀ Mᴜꜱᴛ Aʟʀᴇᴀᴅʏ Bᴇ Rᴇɢɪꜱᴛᴇʀᴇᴅ Iɴ Tʜɪꜱ Bᴏᴛ.</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data=f"bot_{bid}", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if action == "logs":
        logs_md = format_logs_md2(bid)
        await q.edit_message_text(
            logs_md,
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔄 Rᴇꜰʀᴇꜱʜ",    callback_data=f"bact_logs_{bid}", style="primary"),
                 InlineKeyboardButton("📡 Lɪᴠᴇ Lᴏɢꜱ", callback_data=f"bact_livelogs_{bid}", style="primary")],
                [InlineKeyboardButton("🔙 Bᴀᴄᴋ",       callback_data=f"bot_{bid}", style="primary")],
            ]),
            parse_mode=ParseMode.MARKDOWN_V2,
        )
        return

    if action == "save":
        send_fp = get_sendable_file_path(b)
        if not send_fp:
            await q.answer("❌ Fɪʟᴇ Nᴏᴛ Fᴏᴜɴᴅ.", show_alert=True)
            return
        stored_fp = b.get("file_path","")
        _tmp_created = (send_fp != stored_fp and os.path.exists(send_fp))
        try:
            with open(send_fp,"rb") as f:
                await ctx.bot.send_document(
                    chat_id=uid, document=f, filename=b["file_name"],
                    caption=f"💾 <b>Yᴏᴜʀ Bᴏᴛ Fɪʟᴇ</b>\n📄 <code>{h(b['file_name'])}</code>",
                    parse_mode=ParseMode.HTML,
                )
            await q.answer("✅ Fɪʟᴇ Sᴇɴᴛ Tᴏ Yᴏᴜʀ DM!", show_alert=True)
        except Exception as e:
            await q.answer(f"❌ {e}", show_alert=True)
        finally:
            if _tmp_created and os.path.exists(send_fp):
                try:
                    os.remove(send_fp)
                except Exception:
                    pass
        return

    if action == "start":
        if b.get("pending"):
            await q.answer("⏳ Aᴡᴀɪᴛɪɴɢ Oᴡɴᴇʀ Aᴘᴘʀᴏᴠᴀʟ.", show_alert=True)
            return
        run_lim = get_run_limit(uid)
        if running_bot_count(uid) >= run_lim:
            await q.edit_message_text(
                f"⚠️ <b>Rᴜɴɴɪɴɢ Lɪᴍɪᴛ Rᴇᴀᴄʜᴇᴅ!</b>\n"
                f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"<b>Yᴏᴜʀ Pʟᴀɴ Aʟʟᴏᴡꜱ</b> <b>{run_lim}</b> <b>Rᴜɴɴɪɴɢ Bᴏᴛ(ꜱ) Aᴛ A Tɪᴍᴇ.</b>\n\n"
                f"<b>Sᴛᴏᴘ A Rᴜɴɴɪɴɢ Bᴏᴛ Fɪʀꜱᴛ, Oʀ Uᴘɢʀᴀᴅᴇ Yᴏᴜʀ Pʟᴀɴ.</b>",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("💸 Uᴘɢʀᴀᴅᴇ", callback_data="plans", style="primary")],
                    [InlineKeyboardButton("🤖 Mʏ Bᴏᴛꜱ", callback_data="mybots", style="primary")],
                ]), parse_mode=ParseMode.HTML,
            )
            return
        await q.edit_message_text(
            f"🚀 <b>Sᴛᴀʀᴛɪɴɢ Yᴏᴜʀ Bᴏᴛ…</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <code>{h(b['file_name'])}</code>\n"
            f"⏳ <b>Iɴꜱᴛᴀʟʟɪɴɢ Dᴇᴘᴇɴᴅᴇɴᴄɪᴇꜱ — Pʟᴇᴀꜱᴇ Wᴀɪᴛ</b>",
            parse_mode=ParseMode.HTML,
        )
        ok, msg = await asyncio.get_running_loop().run_in_executor(None, proc_start, bid)
    elif action == "stop":
        ok, msg = proc_stop(bid)
    elif action == "restart":
        await q.edit_message_text(
            f"⚙️ <b>Iɴꜱᴛᴀʟʟɪɴɢ Mᴏᴅᴜʟᴇꜱ &amp; Rᴇꜱᴛᴀʀᴛɪɴɢ Yᴏᴜʀ Bᴏᴛ…</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <code>{h(b['file_name'])}</code>\n\n"
            f"⏳ <b>Tʜɪꜱ Mᴀʏ Tᴀᴋᴇ A Wʜɪʟᴇ, Pʟᴇᴀꜱᴇ Wᴀɪᴛ…</b>",
            parse_mode=ParseMode.HTML,
        )
        ok, msg = await asyncio.get_running_loop().run_in_executor(None, proc_restart, bid)
    elif action == "delete":
        proc_stop(bid)
        remove_bot_file(b)
        del_bot(bid)
        await q.edit_message_text(
            f"🗑️ <b>Bᴏᴛ Dᴇʟᴇᴛᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"<code>{h(b['file_name'])}</code> <b>Hᴀꜱ Bᴇᴇɴ Rᴇᴍᴏᴠᴇᴅ.</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🤖 Mʏ Bᴏᴛꜱ", callback_data="mybots", style="primary"),
                 InlineKeyboardButton("🏠 Hᴏᴍᴇ",    callback_data="home", style="primary")],
            ]), parse_mode=ParseMode.HTML,
        )
        return
    else:
        return
    if action in ("start","restart") and not ok:
        fail_kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("📋 Lᴏɢꜱ", callback_data=f"bact_logs_{bid}", style="primary")],
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data=f"bot_{bid}", style="primary")],
        ])
        await _deliver_result(q, ctx, msg, fail_kb)
        return
    b2 = get_bot(bid)
    if b2:
        await _show_bot(q, b2, bid)
    else:
        await _deliver_result(q, ctx, msg, None)


async def _deliver_result(q, ctx: ContextTypes.DEFAULT_TYPE, text: str, kb: Optional[InlineKeyboardMarkup]):
    """
    Guarantees the user actually sees the final result (bot started / failed /
    etc.) instead of getting stuck on "Installing modules…" forever.

    Long-running actions like proc_start can take a while (module scan +
    pip install), and by the time we try to edit the original message that
    edit can fail (message deleted, edited elsewhere, etc.). Previously such
    a failure was swallowed by the global error handler and the user never
    found out what happened. Now we fall back to sending a brand-new message
    with the same result so nothing is ever silently lost.
    """
    try:
        await q.edit_message_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    except Exception as e:
        log.warning("Falling back to send_message after edit failure: %s", e)
        try:
            await ctx.bot.send_message(
                chat_id=q.message.chat_id if q.message else q.from_user.id,
                text=text, reply_markup=kb, parse_mode=ParseMode.HTML,
            )
        except Exception as e2:
            log.warning("Fallback send_message also failed: %s", e2)

#  ADMIN — /admin_panel

async def cmd_admin(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != OWNER_ID:
        await update.message.reply_text("🚫 <b>Aᴅᴍɪɴꜱ Oɴʟʏ.</b>", parse_mode=ParseMode.HTML)
        return
    clr_st(ctx)
    await update.message.reply_text(
        "👑 <b>Aᴅᴍɪɴ Pᴀɴᴇʟ</b> 💎\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>@{DEVELOPER_USERNAME} — UɴᴋɴᴏᴡɴXHᴏꜱᴛɪɴɢ Nᴇᴡ Eʀᴀ</b>",
        reply_markup=kb_admin(), parse_mode=ParseMode.HTML,
    )

async def cmd_logs(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if update.effective_user.id != OWNER_ID:
        await update.message.reply_text("🚫 <b>Aᴅᴍɪɴꜱ Oɴʟʏ.</b>", parse_mode=ParseMode.HTML)
        return
    users = all_users()
    if not users:
        await update.message.reply_text("👥 <b>Nᴏ Uꜱᴇʀꜱ Rᴇɢɪꜱᴛᴇʀᴇᴅ Yᴇᴛ.</b>", parse_mode=ParseMode.HTML)
        return
    lines = [
        "UnknownXHosting New Era — User Logs",
        f"Generated: {_now_ist():%Y-%m-%d %H:%M:%S} IST",
        f"Total Users: {len(users)}",
        "=" * 50, "",
    ]
    bans_set = {str(b) for b in _load().get("bans", [])}
    for i, (uid_s, u) in enumerate(users.items(), 1):
        ban_status = "Banned 🚫" if uid_s in bans_set else "Active ✅"
        plan_val = u.get("plan", "free")
        expiry_val = u.get("expiry") or "N/A"
        lines += [
            f"#{i}",
            f"  Name       : {u.get('first_name', 'N/A')}",
            f"  Username   : {'@'+u['username'] if u.get('username') else 'N/A'}",
            f"  User ID    : {uid_s}",
            f"  Plan       : {plan_val}",
            f"  Ban Status : {ban_status}",
            "",
        ]
    txt = "\n".join(lines)
    log_path = os.path.join(BASE_DIR, "users_log.txt")
    with open(log_path, "w", encoding="utf-8") as f:
        f.write(txt)
    with open(log_path, "rb") as f:
        await update.message.reply_document(
            document=f,
            filename=f"users_{_now_ist():%Y%m%d_%H%M%S}.txt",
            caption=(
                f"📋 <b>Uꜱᴇʀ Lᴏɢꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"👥 <b>Tᴏᴛᴀʟ:</b> <b>{len(users)}</b> <b>Uꜱᴇʀꜱ</b>\n"
                f"<b>{_now_ist():%d %b %Y %H:%M} IST</b>"
            ),
            parse_mode=ParseMode.HTML,
        )
    try:
        os.remove(log_path)
    except Exception:
        pass

async def cmd_restore_backup(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """
    /restore_backup — Owner-only command to manually restore users from a backup file.

    Usage:
      1. Reply to a backup .txt file in Telegram with /restore_backup
         OR
      2. Send /restore_backup and then send the .txt file in the next message

    The command accepts any backup file that was previously uploaded by the bot
    (tagged #BOT_STORAGE_BACKUP or #BOT_STORAGE). It merges the user list and
    plans from the file into the current database — existing users keep their
    current plan if it is better (higher tier) than what is in the backup.
    """
    if update.effective_user.id != OWNER_ID:
        await update.message.reply_text("🚫 <b>Aᴅᴍɪɴꜱ Oɴʟʏ.</b>", parse_mode=ParseMode.HTML)
        return

    # Check if owner replied to a document message
    replied = update.message.reply_to_message
    doc = None
    if replied:
        doc = getattr(replied, "document", None)

    # Also check if the command message itself has a document (forwarded with caption)
    if not doc:
        doc = getattr(update.message, "document", None)

    if not doc:
        # Ask owner to send/forward the backup file
        set_st(ctx, "awaiting_restore_backup_file")
        await update.message.reply_text(
            "📥 <b>Mᴀɴᴜᴀʟ Bᴀᴄᴋᴜᴘ Rᴇꜱᴛᴏʀᴇ</b>\n"
            "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            "<b>Sᴇɴᴅ Oʀ Fᴏʀᴡᴀʀᴅ Tʜᴇ Bᴀᴄᴋᴜᴘ</b> <code>.txt</code> <b>Fɪʟᴇ Fʀᴏᴍ Yᴏᴜʀ Bᴀᴄᴋᴜᴘ Cʜᴀɴɴᴇʟ.</b>\n\n"
            "<b>Tʜᴇ Fɪʟᴇ Mᴜꜱᴛ Bᴇ A JSON Bᴀᴄᴋᴜᴘ Gᴇɴᴇʀᴀᴛᴇᴅ Bʏ Tʜɪꜱ Bᴏᴛ "
            "(Tᴀɢɢᴇᴅ #BOT_STORAGE_BACKUP Oʀ #BOT_STORAGE).</b>\n\n"
            "<b>Sᴇɴᴅ /cancel Tᴏ Aʙᴏʀᴛ.</b>",
            parse_mode=ParseMode.HTML,
        )
        return

    await _do_restore_from_doc(update, ctx, doc)


async def _do_restore_from_doc(update: Update, ctx: ContextTypes.DEFAULT_TYPE, doc):
    status_msg = await update.message.reply_text(
        "⏳ <b>Dᴏᴡɴʟᴏᴀᴅɪɴɢ Bᴀᴄᴋᴜᴘ Fɪʟᴇ…</b>",
        parse_mode=ParseMode.HTML,
    )
    tmp_path = os.path.join(BASE_DIR, f".restore_dl_{uuid.uuid4().hex}.txt")
    try:
        tg_file = await ctx.bot.get_file(doc.file_id)
        await tg_file.download_to_drive(tmp_path)
        with open(tmp_path, "r", encoding="utf-8", errors="replace") as f:
            raw = f.read()
    except Exception as e:
        await status_msg.edit_text(
            f"❌ <b>Fᴀɪʟᴇᴅ Tᴏ Dᴏᴡɴʟᴏᴀᴅ Fɪʟᴇ:</b> <code>{h(str(e))}</code>",
            parse_mode=ParseMode.HTML,
        )
        return
    finally:
        try:
            if os.path.exists(tmp_path):
                os.remove(tmp_path)
        except Exception:
            pass

    await status_msg.edit_text("⏳ <b>Pᴀʀꜱɪɴɢ Bᴀᴄᴋᴜᴘ Dᴀᴛᴀ…</b>", parse_mode=ParseMode.HTML)

    restored = _cloud_deserialise(raw)
    if not restored or "users" not in restored:
        await status_msg.edit_text(
            "❌ <b>Iɴᴠᴀʟɪᴅ Bᴀᴄᴋᴜᴘ Fɪʟᴇ.</b>\n\n"
            "<b>Mᴀᴋᴇ Sᴜʀᴇ Tʜᴇ Fɪʟᴇ Iꜱ A JSON Bᴀᴄᴋᴜᴘ Gᴇɴᴇʀᴀᴛᴇᴅ Bʏ Tʜɪꜱ Bᴏᴛ.</b>",
            parse_mode=ParseMode.HTML,
        )
        return

    backup_users: dict = restored.get("users", {})
    backup_bans: list  = restored.get("bans", [])

    if not backup_users:
        await status_msg.edit_text(
            "⚠️ <b>Bᴀᴄᴋᴜᴘ Fɪʟᴇ Hᴀꜱ Nᴏ Uꜱᴇʀꜱ.</b>",
            parse_mode=ParseMode.HTML,
        )
        return

    # Plan tier order — higher index = better plan
    _PLAN_TIER = ["free", "baby", "basic", "premium", "god", "ultimate", "lifetime"]

    def _plan_rank(plan: str) -> int:
        try:
            return _PLAN_TIER.index(plan)
        except ValueError:
            return 0

    await status_msg.edit_text("⏳ <b>Mᴇʀɢɪɴɢ Uꜱᴇʀꜱ Iɴᴛᴏ Dᴀᴛᴀʙᴀꜱᴇ…</b>", parse_mode=ParseMode.HTML)

    added   = 0
    updated = 0
    skipped = 0

    d = _load()
    for uid_s, bu in backup_users.items():
        if not uid_s or not isinstance(bu, dict):
            continue
        uid_int = bu.get("user_id") or int(uid_s)
        existing = d["users"].get(uid_s)

        if existing is None:
            # New user — add them with their backed-up plan
            d["users"][uid_s] = {
                "user_id":           uid_int,
                "username":          bu.get("username", ""),
                "first_name":        bu.get("first_name", ""),
                "plan":              bu.get("plan", "free"),
                "expiry":            bu.get("expiry"),
                "bots":              [],   # bots are server-specific
                "approval_override": bu.get("approval_override"),
            }
            added += 1
        else:
            # Existing user — update name/username, keep the BETTER plan
            changed = False
            for field in ("username", "first_name"):
                v = bu.get(field, "")
                if v and existing.get(field) != v:
                    existing[field] = v
                    changed = True
            # Upgrade plan if backup has a better tier
            cur_rank  = _plan_rank(existing.get("plan", "free"))
            back_rank = _plan_rank(bu.get("plan", "free"))
            if back_rank > cur_rank:
                existing["plan"]   = bu.get("plan", "free")
                existing["expiry"] = bu.get("expiry")
                changed = True
            if changed:
                updated += 1
            else:
                skipped += 1

    # Merge bans (add any new ones, don't remove existing)
    existing_bans = {str(b) for b in d.get("bans", [])}
    for b in backup_bans:
        if str(b) not in existing_bans:
            d["bans"].append(str(b))

    _save(d)
    clr_st(ctx)

    await status_msg.edit_text(
        f"✅ <b>Bᴀᴄᴋᴜᴘ Rᴇꜱᴛᴏʀᴇᴅ Sᴜᴄᴄᴇꜱꜱꜰᴜʟʟʏ!</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"📥 <b>Bᴀᴄᴋᴜᴘ Hᴀᴅ:</b> <b>{len(backup_users)}</b> <b>Uꜱᴇʀꜱ</b>\n\n"
        f"🆕 <b>Nᴇᴡ Uꜱᴇʀꜱ Aᴅᴅᴇᴅ:</b> <b>{added}</b>\n"
        f"🔄 <b>Uꜱᴇʀꜱ Uᴘᴅᴀᴛᴇᴅ (plan/name):</b> <b>{updated}</b>\n"
        f"⏭ <b>Uꜱᴇʀꜱ Uɴᴄʜᴀɴɢᴇᴅ:</b> <b>{skipped}</b>\n\n"
        f"<b>Pʟᴀɴꜱ Aʀᴇ Kᴇᴘᴛ Aᴛ Tʜᴇ Hɪɢʜᴇꜱᴛ Tɪᴇʀ Bᴇᴛᴡᴇᴇɴ Bᴀᴄᴋᴜᴘ Aɴᴅ Cᴜʀʀᴇɴᴛ Dᴀᴛᴀ.</b>",
        parse_mode=ParseMode.HTML,
    )


async def cmd_fetch_backup(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """
    /fetch_backup — Owner-only.
    Scans the private storage channel for the most recent backup or storage
    .txt file, downloads it, and merges all users + plans into the live DB.
    Works exactly like the startup auto-restore but can be triggered anytime
    without restarting the bot — useful after hosting migration.
    """
    if update.effective_user.id != OWNER_ID:
        await update.message.reply_text("🚫 <b>Aᴅᴍɪɴꜱ Oɴʟʏ.</b>", parse_mode=ParseMode.HTML)
        return

    pm = await update.message.reply_text(
        "🔍 <b>Sᴄᴀɴɴɪɴɢ Bᴀᴄᴋᴜᴘ Cʜᴀɴɴᴇʟ…</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Lᴏᴏᴋɪɴɢ Fᴏʀ storage/backup Fɪʟᴇꜱ Iɴ Tʜᴇ Cʜᴀɴɴᴇʟ. Tʜɪꜱ Mᴀʏ Tᴀᴋᴇ A Fᴇᴡ Sᴇᴄᴏɴᴅꜱ…</b>",
        parse_mode=ParseMode.HTML,
    )

    payload_str: Optional[str] = None
    source_tag  = ""

    async def _dl(file_id: str) -> Optional[str]:
        tmp = os.path.join(BASE_DIR, f".fb_dl_{uuid.uuid4().hex}.txt")
        try:
            tg_file = await ctx.bot.get_file(file_id)
            await tg_file.download_to_drive(tmp)
            with open(tmp, "r", encoding="utf-8", errors="replace") as f:
                return f.read()
        except Exception:
            return None
        finally:
            try:
                if os.path.exists(tmp):
                    os.remove(tmp)
            except Exception:
                pass

    both_tags = (CLOUD_STORAGE_TAG, CLOUD_BACKUP_TAG)

    try:
        chat = await ctx.bot.get_chat(CLOUD_STORAGE_CHAT_ID)
        pinned = getattr(chat, "pinned_message", None)
        if pinned:
            caption = (pinned.caption or "").strip()
            doc = getattr(pinned, "document", None)
            if doc and any(tag in caption for tag in both_tags):
                content = await _dl(doc.file_id)
                if content:
                    payload_str = content
                    source_tag  = CLOUD_BACKUP_TAG if CLOUD_BACKUP_TAG in caption else CLOUD_STORAGE_TAG
                    await pm.edit_text(
                        "📌 <b>Fᴏᴜɴᴅ Pɪɴɴᴇᴅ Sᴛᴏʀᴀɢᴇ Fɪʟᴇ — Dᴏᴡɴʟᴏᴀᴅɪɴɢ…</b>",
                        parse_mode=ParseMode.HTML,
                    )
    except Exception:
        pass

    if not payload_str:
        await pm.edit_text(
            "🔍 <b>Cʜᴇᴄᴋɪɴɢ Rᴇᴄᴇɴᴛ Cʜᴀɴɴᴇʟ Pᴏꜱᴛꜱ…</b>",
            parse_mode=ParseMode.HTML,
        )
        try:
            url = f"https://api.telegram.org/bot{Bot_token}/getUpdates?limit=100&timeout=0"
            req = _urlreq.Request(url)
            with _urlreq.urlopen(req, timeout=20) as r:
                result = json.loads(r.read().decode())
            if result.get("ok"):
                for upd in reversed(result.get("result", [])):
                    msg = upd.get("channel_post") or upd.get("message")
                    if not msg:
                        continue
                    if str(msg.get("chat", {}).get("id", "")) != str(CLOUD_STORAGE_CHAT_ID):
                        continue
                    caption = (msg.get("caption") or "").strip()
                    doc = msg.get("document")
                    if doc and any(tag in caption for tag in both_tags):
                        content = await _dl(doc["file_id"])
                        if content:
                            payload_str = content
                            source_tag  = CLOUD_BACKUP_TAG if CLOUD_BACKUP_TAG in caption else CLOUD_STORAGE_TAG
                            break
        except Exception:
            pass

    if not payload_str:
        await pm.edit_text(
            "🔍 <b>Sᴄᴀɴɴɪɴɢ Cʜᴀɴɴᴇʟ Mᴇꜱꜱᴀɢᴇ Hɪꜱᴛᴏʀʏ…</b>\n"
            "<b>Pʀᴏʙɪɴɢ Rᴇᴄᴇɴᴛ Mᴇꜱꜱᴀɢᴇ IDꜱ Fᴏʀ Bᴀᴄᴋᴜᴘ Fɪʟᴇꜱ…</b>",
            parse_mode=ParseMode.HTML,
        )
        try:
            chat_id = CLOUD_STORAGE_CHAT_ID
            start_id = 500
            try:
                ch_info = await ctx.bot.get_chat(chat_id)
                p2 = getattr(ch_info, "pinned_message", None)
                if p2 and p2.message_id:
                    start_id = p2.message_id + 50
            except Exception:
                pass

            for mid in range(start_id, max(start_id - 400, 0), -1):
                try:
                    params = _urlparse.urlencode({
                        "chat_id":             chat_id,
                        "from_chat_id":        chat_id,
                        "message_id":          mid,
                        "disable_notification": "true",
                    })
                    fwd_url = f"https://api.telegram.org/bot{Bot_token}/forwardMessage?{params}"
                    with _urlreq.urlopen(_urlreq.Request(fwd_url), timeout=6) as r:
                        res = json.loads(r.read().decode())
                    if not res.get("ok"):
                        continue
                    fwd_msg = res.get("result", {})
                    caption = (fwd_msg.get("caption") or "").strip()
                    doc     = fwd_msg.get("document")
                    # Delete forwarded copy immediately — keep channel clean
                    fwd_mid = fwd_msg.get("message_id")
                    if fwd_mid:
                        try:
                            dp = _urlparse.urlencode({"chat_id": chat_id, "message_id": fwd_mid})
                            with _urlreq.urlopen(_urlreq.Request(
                                f"https://api.telegram.org/bot{Bot_token}/deleteMessage?{dp}"
                            ), timeout=5):
                                pass
                        except Exception:
                            pass
                    if doc and any(tag in caption for tag in both_tags):
                        content = await _dl(doc["file_id"])
                        if content:
                            payload_str = content
                            source_tag  = CLOUD_BACKUP_TAG if CLOUD_BACKUP_TAG in caption else CLOUD_STORAGE_TAG
                            break
                except Exception:
                    continue
        except Exception:
            pass

    if not payload_str:
        await pm.edit_text(
            "❌ <b>Nᴏ Bᴀᴄᴋᴜᴘ Fɪʟᴇ Fᴏᴜɴᴅ Iɴ Tʜᴇ Cʜᴀɴɴᴇʟ.</b>\n\n"
            "<b>Mᴀᴋᴇ Sᴜʀᴇ:\n"
            "• Tʜᴇ Bᴏᴛ Iꜱ Aᴅᴍɪɴ Iɴ Tʜᴇ Sᴛᴏʀᴀɢᴇ Cʜᴀɴɴᴇʟ\n"
            "• Aᴛ Lᴇᴀꜱᴛ Oɴᴇ Bᴀᴄᴋᴜᴘ Hᴀꜱ Bᴇᴇɴ Sᴀᴠᴇᴅ (Tᴀɢɢᴇᴅ #BOT_STORAGE Oʀ #BOT_STORAGE_BACKUP)\n"
            "• CLOUD_STORAGE_CHAT_ID Iꜱ Sᴇᴛ Cᴏʀʀᴇᴄᴛʟʏ</b>",
            parse_mode=ParseMode.HTML,
        )
        return

    await pm.edit_text("⏳ <b>Pᴀʀꜱɪɴɢ Aɴᴅ Mᴇʀɢɪɴɢ Uꜱᴇʀ Dᴀᴛᴀ…</b>", parse_mode=ParseMode.HTML)

    restored = _cloud_deserialise(payload_str)
    if not restored or "users" not in restored:
        await pm.edit_text(
            "❌ <b>Fᴀɪʟᴇᴅ Tᴏ Pᴀʀꜱᴇ Bᴀᴄᴋᴜᴘ Fɪʟᴇ.</b>\n"
            "<b>Tʜᴇ Fɪʟᴇ Dᴏᴇꜱɴ'ᴛ Aᴘᴘᴇᴀʀ Tᴏ Bᴇ A Vᴀʟɪᴅ Bᴏᴛ Sᴛᴏʀᴀɢᴇ JSON.</b>",
            parse_mode=ParseMode.HTML,
        )
        return

    backup_users: dict = restored.get("users", {})
    backup_bans:  list = restored.get("bans",  [])
    backup_codes: dict = restored.get("codes", {})

    _PLAN_TIER = ["free", "baby", "basic", "premium", "god", "ultimate", "lifetime"]
    def _rank(plan: str) -> int:
        try:    return _PLAN_TIER.index(plan)
        except: return 0

    added = updated = skipped = 0
    d = _load()

    for uid_s, bu in backup_users.items():
        if not uid_s or not isinstance(bu, dict):
            continue
        try:
            uid_int = bu.get("user_id") or int(uid_s)
        except Exception:
            continue
        existing = d["users"].get(uid_s)
        if existing is None:
            d["users"][uid_s] = {
                "user_id":           uid_int,
                "username":          bu.get("username", ""),
                "first_name":        bu.get("first_name", ""),
                "plan":              bu.get("plan", "free"),
                "expiry":            bu.get("expiry"),
                "bots":              [],
                "approval_override": bu.get("approval_override"),
            }
            added += 1
        else:
            changed = False
            for field in ("username", "first_name"):
                v = bu.get(field, "")
                if v and existing.get(field) != v:
                    existing[field] = v
                    changed = True
            if _rank(bu.get("plan", "free")) > _rank(existing.get("plan", "free")):
                existing["plan"]   = bu.get("plan", "free")
                existing["expiry"] = bu.get("expiry")
                changed = True
            if changed:
                updated += 1
            else:
                skipped += 1

    # Merge bans
    existing_bans = {str(b) for b in d.get("bans", [])}
    new_bans = 0
    for b in backup_bans:
        if str(b) not in existing_bans:
            d["bans"].append(str(b))
            new_bans += 1

    # Merge codes (don't overwrite existing ones)
    for code, cdata in backup_codes.items():
        if code not in d.get("codes", {}):
            d.setdefault("codes", {})[code] = cdata

    _save(d)

    file_label = "Backup" if source_tag == CLOUD_BACKUP_TAG else "Storage"
    await pm.edit_text(
        f"✅ <b>Cʜᴀɴɴᴇʟ {file_label} Fᴇᴛᴄʜᴇᴅ &amp; Mᴇʀɢᴇᴅ!</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"📦 <b>Fɪʟᴇ Tᴀɢ:</b> <code>{h(source_tag)}</code>\n"
        f"👥 <b>Uꜱᴇʀꜱ Iɴ Fɪʟᴇ:</b> <b>{len(backup_users)}</b>\n\n"
        f"🆕 <b>Nᴇᴡ Uꜱᴇʀꜱ Aᴅᴅᴇᴅ:</b> <b>{added}</b>\n"
        f"🔄 <b>Uᴘᴅᴀᴛᴇᴅ (plan/name):</b> <b>{updated}</b>\n"
        f"⏭  <b>Aʟʀᴇᴀᴅʏ Uᴘ Tᴏ Dᴀᴛᴇ:</b> <b>{skipped}</b>\n"
        f"🚫 <b>Nᴇᴡ Bᴀɴꜱ Iᴍᴘᴏʀᴛᴇᴅ:</b> <b>{new_bans}</b>\n\n"
        f"<b>Pʟᴀɴꜱ Kᴇᴘᴛ Aᴛ Tʜᴇ Hɪɢʜᴇꜱᴛ Tɪᴇʀ Bᴇᴛᴡᴇᴇɴ Bᴀᴄᴋᴜᴘ Aɴᴅ Lɪᴠᴇ Dᴀᴛᴀ.</b>",
        parse_mode=ParseMode.HTML,
    )


#  ADMIN — Generate Backup / Upload Backup (zip, per-owner folders)

def kb_confirm_gen_backup() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([
        [InlineKeyboardButton("✅ Yᴇꜱ, Bᴀᴄᴋᴜᴘ",  callback_data="adm_gen_backup_yes", style="success"),
         InlineKeyboardButton("❌ Nᴏ, Cᴀɴᴄᴇʟ",   callback_data="adm_gen_backup_no",  style="danger")],
    ])


async def cb_adm_gen_backup(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id != OWNER_ID:
        await q.answer("Uɴᴀᴜᴛʜᴏʀɪᴢᴇᴅ.", show_alert=True)
        return
    await q.edit_message_text(
        "📦 <b>Gᴇɴᴇʀᴀᴛᴇ Bᴀᴄᴋᴜᴘ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "⚠️ <b>Aʀᴇ Yᴏᴜ Sᴜʀᴇ</b> <b>Yᴏᴜ Wᴀɴᴛ Tᴏ Pᴇʀꜰᴏʀᴍ A Fᴜʟʟ Bᴀᴄᴋᴜᴘ?</b>\n\n"
        "<b>Eᴠᴇʀʏ Hᴏꜱᴛᴇᴅ Bᴏᴛ'ꜱ Uᴘʟᴏᴀᴅᴇᴅ Sᴏᴜʀᴄᴇ, Iᴛꜱ LIVE Rᴜɴᴛɪᴍᴇ Dᴀᴛᴀ "
        "(Dᴀᴛᴀʙᴀꜱᴇꜱ, Sᴇꜱꜱɪᴏɴꜱ, JSON/SQLite Sᴛᴀᴛᴇ), Iᴛꜱ Eɴᴅ-ᴜꜱᴇʀ Lɪꜱᴛ, Aɴᴅ "
        "Oᴡɴᴇʀ Dᴇᴛᴀɪʟꜱ Wɪʟʟ Aʟʟ Bᴇ Zɪᴘᴘᴇᴅ Iɴ Sᴇᴘᴀʀᴀᴛᴇ Pᴇʀ-ᴏᴡɴᴇʀ Fᴏʟᴅᴇʀꜱ Aɴᴅ "
        "Sᴇɴᴛ Tᴏ Yᴏᴜ Rɪɢʜᴛ Hᴇʀᴇ — Sᴏ A Rᴇꜱᴛᴀʀᴛ Oʀ Rᴇꜱᴛᴏʀᴇ Lᴇᴀᴠᴇꜱ Nᴏ Bᴏᴛ "
        "Dᴀᴛᴀ Bᴇʜɪɴᴅ.</b>",
        reply_markup=kb_confirm_gen_backup(), parse_mode=ParseMode.HTML,
    )


async def cb_adm_gen_backup_no(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id != OWNER_ID:
        await q.answer("Uɴᴀᴜᴛʜᴏʀɪᴢᴇᴅ.", show_alert=True)
        return
    await q.edit_message_text(
        "🚫 <b>Bᴀᴄᴋᴜᴘ Cᴀɴᴄᴇʟʟᴇᴅ</b>",
        reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
    )


async def cb_adm_gen_backup_yes(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id != OWNER_ID:
        await q.answer("Uɴᴀᴜᴛʜᴏʀɪᴢᴇᴅ.", show_alert=True)
        return

    await q.edit_message_text(
        "⏳ <b>Pᴀᴄᴋɪɴɢ Bᴏᴛ Fɪʟᴇꜱ, Dᴀᴛᴀ &amp; Oᴡɴᴇʀ Dᴇᴛᴀɪʟꜱ…</b>\n"
        "<b>Pʟᴇᴀꜱᴇ Wᴀɪᴛ, Tʜɪꜱ Mᴀʏ Tᴀᴋᴇ A Mᴏᴍᴇɴᴛ.</b>",
        parse_mode=ParseMode.HTML,
    )

    zip_path = None
    try:
        zip_path, stats = await asyncio.to_thread(_create_full_backup_zip_sync)
        size_mb = stats["size"] / (1024 * 1024)

        if stats["size"] > MAX_BYTES:
            await q.edit_message_text(
                "⚠️ <b>Bᴀᴄᴋᴜᴘ Tᴏᴏ Lᴀʀɢᴇ Tᴏ Sᴇɴᴅ Vɪᴀ Tᴇʟᴇɢʀᴀᴍ</b>\n"
                "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"📦 <b>Sɪᴢᴇ:</b> <b>{size_mb:.1f} MB</b>\n\n"
                f"<b>Sᴀᴠᴇᴅ Lᴏᴄᴀʟʟʏ Aᴛ:</b> <code>{h(zip_path)}</code>",
                reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
            )
            return

        with open(zip_path, "rb") as f:
            await ctx.bot.send_document(
                chat_id=update.effective_chat.id,
                document=f,
                filename=os.path.basename(zip_path),
                caption=(
                    "✅ <b>Bᴀᴄᴋᴜᴘ Gᴇɴᴇʀᴀᴛᴇᴅ!</b> 📦\n"
                    "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"👥 <b>Oᴡɴᴇʀꜱ:</b> <b>{stats['owners']}</b>\n"
                    f"🤖 <b>Bᴏᴛꜱ:</b> <b>{stats['bots']}</b>\n"
                    f"🗂️ <b>Fɪʟᴇꜱ:</b> <b>{stats['files']}</b>\n"
                    f"💽 <b>Sɪᴢᴇ:</b> <b>{size_mb:.2f} MB</b>\n\n"
                    "<b>Kᴇᴇᴘ Tʜɪꜱ Fɪʟᴇ Sᴀꜰᴇ — Uꜱᴇ \"Uᴘʟᴏᴀᴅ Bᴀᴄᴋᴜᴘ\" Tᴏ Rᴇꜱᴛᴏʀᴇ Iᴛ.</b>"
                ),
                parse_mode=ParseMode.HTML,
            )
    except Exception as e:
        log.warning("Generate backup failed: %s", e)
        try:
            await q.edit_message_text(
                f"❌ <b>Bᴀᴄᴋᴜᴘ Fᴀɪʟᴇᴅ:</b> <code>{h(str(e))}</code>",
                reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass
    finally:
        if zip_path and os.path.exists(zip_path):
            try:
                os.remove(zip_path)
            except Exception:
                pass


async def cb_adm_upload_backup(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id != OWNER_ID:
        await q.answer("Uɴᴀᴜᴛʜᴏʀɪᴢᴇᴅ.", show_alert=True)
        return
    set_st(ctx, "adm_upload_backup_file")
    await q.edit_message_text(
        "📤 <b>Uᴘʟᴏᴀᴅ Bᴀᴄᴋᴜᴘ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>📩 Sᴇɴᴅ Oʀ Fᴏʀᴡᴀʀᴅ Tʜᴇ Bᴀᴄᴋᴜᴘ</b> <b>.zip</b> <b>Fɪʟᴇ Gᴇɴᴇʀᴀᴛᴇᴅ Bʏ Tʜɪꜱ Bᴏᴛ.</b>\n\n"
        "<b>Bᴏᴛꜱ Wɪʟʟ Bᴇ Rᴇᴀꜱꜱɪɢɴᴇᴅ Bᴀᴄᴋ Tᴏ Tʜᴇɪʀ Oʀɪɢɪɴᴀʟ Oᴡɴᴇʀꜱ Aᴜᴛᴏᴍᴀᴛɪᴄᴀʟʟʏ, "
        "Aʟᴏɴɢ Wɪᴛʜ Eᴠᴇʀʏ Dᴀᴛᴀ Fɪʟᴇ (Dᴀᴛᴀʙᴀꜱᴇꜱ, Sᴇꜱꜱɪᴏɴꜱ, Sᴛᴀᴛᴇ, Eᴛᴄ.) — Nᴏᴛʜɪɴɢ "
        "Iꜱ Lᴏꜱᴛ.</b>",
        reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
    )


async def _do_upload_backup_restore(update: Update, ctx: ContextTypes.DEFAULT_TYPE, doc):
    clr_st(ctx)
    fname = (doc.file_name or "").lower()
    if not fname.endswith(".zip"):
        await update.message.reply_text(
            "❌ <b>Pʟᴇᴀꜱᴇ Sᴇɴᴅ A Vᴀʟɪᴅ Bᴀᴄᴋᴜᴘ <code>.zip</code> Fɪʟᴇ.</b>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )
        return

    status_msg = await update.message.reply_text(
        "⏳ <b>Pʀᴏᴄᴇꜱꜱɪɴɢ…</b>\n<b>Dᴏᴡɴʟᴏᴀᴅɪɴɢ &amp; Rᴇꜱᴛᴏʀɪɴɢ Bᴀᴄᴋᴜᴘ Fɪʟᴇ.</b>",
        parse_mode=ParseMode.HTML,
    )

    tmp_zip = os.path.join(BASE_DIR, f".upload_backup_{uuid.uuid4().hex}.zip")
    try:
        tg_file = await ctx.bot.get_file(doc.file_id)
        await tg_file.download_to_drive(tmp_zip)
    except Exception as e:
        await status_msg.edit_text(
            f"❌ <b>Fᴀɪʟᴇᴅ Tᴏ Dᴏᴡɴʟᴏᴀᴅ Bᴀᴄᴋᴜᴘ:</b> <code>{h(str(e))}</code>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )
        return

    try:
        await status_msg.edit_text(
            "⏳ <b>Pʀᴏᴄᴇꜱꜱɪɴɢ…</b>\n<b>Rᴇꜱᴛᴏʀɪɴɢ Bᴏᴛ Fɪʟᴇꜱ Tᴏ Tʜᴇɪʀ Oᴡɴᴇʀꜱ.</b>",
            parse_mode=ParseMode.HTML,
        )
        stats = await asyncio.to_thread(_restore_full_backup_zip_sync, tmp_zip)
        err_line = f"\n⚠️ <b>Eʀʀᴏʀꜱ:</b> <b>{stats['errors']}</b>" if stats.get("errors") else ""
        await status_msg.edit_text(
            "✅ <b>Bᴀᴄᴋᴜᴘ Rᴇꜱᴛᴏʀᴇᴅ!</b> 📦\n"
            "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"👥 <b>Oᴡɴᴇʀꜱ Rᴇꜱᴛᴏʀᴇᴅ:</b> <b>{stats['owners']}</b>\n"
            f"🤖 <b>Bᴏᴛꜱ Rᴇ-ʟɪɴᴋᴇᴅ:</b> <b>{stats['bots']}</b>\n"
            f"🗂️ <b>Fɪʟᴇꜱ Rᴇꜱᴛᴏʀᴇᴅ:</b> <b>{stats['files']}</b>"
            f"{err_line}\n\n"
            "<b>Aʟʟ Bᴏᴛ Fɪʟᴇꜱ Hᴀᴠᴇ Bᴇᴇɴ Aꜱꜱɪɢɴᴇᴅ Bᴀᴄᴋ Tᴏ Tʜᴇɪʀ Oᴡɴᴇʀ IDꜱ.</b>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )
    except zipfile.BadZipFile:
        await status_msg.edit_text(
            "❌ <b>Iɴᴠᴀʟɪᴅ Bᴀᴄᴋᴜᴘ Fɪʟᴇ.</b>\n<b>Nᴏᴛ A Vᴀʟɪᴅ .zip Aʀᴄʜɪᴠᴇ.</b>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )
    except Exception as e:
        log.warning("Upload backup restore failed: %s", e)
        await status_msg.edit_text(
            f"❌ <b>Rᴇꜱᴛᴏʀᴇ Fᴀɪʟᴇᴅ:</b> <code>{h(str(e))}</code>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )
    finally:
        try:
            if os.path.exists(tmp_zip):
                os.remove(tmp_zip)
        except Exception:
            pass


async def cb_adm_panel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    clr_st(ctx)
    panel_text = (
        "👑 <b>Aᴅᴍɪɴ Pᴀɴᴇʟ</b> ✨\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>@{DEVELOPER_USERNAME} — UɴᴋɴᴏᴡɴXHᴏꜱᴛɪɴɢ Nᴇᴡ Eʀᴀ</b>"
    )
    is_media_msg = bool(q.message and q.message.document)
    if is_media_msg:
        # This message is a document with a caption (e.g. an approval/rejection
        # notice) — it has no text body, so edit_message_text always fails on
        # it. Send the panel as a fresh message instead of trying to edit it.
        try:
            await ctx.bot.send_message(
                chat_id=update.effective_chat.id,
                text=panel_text,
                reply_markup=kb_admin(), parse_mode=ParseMode.HTML,
            )
        except Exception as e:
            log.warning("Could not send admin panel after media message: %s", e)
        return
    try:
        await q.edit_message_text(
            panel_text,
            reply_markup=kb_admin(), parse_mode=ParseMode.HTML,
        )
    except Exception:
        await ctx.bot.send_message(
            chat_id=update.effective_chat.id,
            text=panel_text,
            reply_markup=kb_admin(),
            parse_mode=ParseMode.HTML,
        )

async def cb_adm_stats(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    sync_statuses()
    s = get_stats()
    sys_info = get_system_stats()
    uptime = fmt_duration((_now_ist() - START_TIME).total_seconds())
    lines = [
        f"👑 <b>Sʏꜱᴛᴇᴍ Sᴛᴀᴛɪꜱᴛɪᴄꜱ</b> 💎",
        f"┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈",
        f"",
        f"👤 <b>Tᴏᴛᴀʟ Uꜱᴇʀꜱ:</b>   <code>{s['users']}</code>",
        f"💎 <b>Pʀᴇᴍɪᴜᴍ Uꜱᴇʀꜱ:</b> <code>{s['premium']}</code>",
        f"📂 <b>Tᴏᴛᴀʟ Fɪʟᴇꜱ:</b>   <code>{s['bots']}</code>",
        f"⚡ <b>Rᴜɴɴɪɴɢ:</b>       <code>{s['running']}</code>",
        f"⚠️ <b>Stopped/Error:</b> <code>{s['bots'] - s['running']}</code>",
        f"",
        f"🖥️ <b>Sᴇʀᴠᴇʀ</b>",
        f"┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈",
    ]
    if sys_info.get("server_name"):
        lines.append(f"🏷️ <b>Sᴇʀᴠᴇʀ Nᴀᴍᴇ:</b> <code>{h(sys_info['server_name'])}</code>")
    if sys_info.get("platform"):
        lines.append(f"☁️ <b>Pʟᴀᴛꜰᴏʀᴍ:</b> <code>{h(sys_info['platform'])}</code>")
    lines.append(f"⏳ <b>Uᴘᴛɪᴍᴇ:</b> <code>{h(uptime)}</code>")
    if sys_info.get("ram_used"):
        lines.append(f"🧠 <b>RAM:</b> <code>{sys_info['ram_used']} / {sys_info['ram_total']} ({sys_info['ram_pct']})</code>")
    if sys_info.get("disk_used"):
        lines.append(f"📀 <b>Dɪꜱᴋ:</b> <code>{sys_info['disk_used']} / {sys_info['disk_total']}</code>")
    lines.append(f"")
    # Sandbox status
    if _BWRAP_PATH:
        lines.append(f"🛡️ <b>Sᴀɴᴅʙᴏx:</b> <code>bubblewrap (bwrap) ✅</code>")
    elif _FIREJAIL_PATH:
        lines.append(f"🛡️ <b>Sᴀɴᴅʙᴏx:</b> <code>firejail ✅</code>")
    else:
        lines.append(f"🛡️ <b>Sᴀɴᴅʙᴏx:</b> <code>resource limits only ⚠️</code>")
    lines.append(f"<b>{_now_ist():%d %b %Y %I:%M %p} IST</b>")
    await q.edit_message_text(
        "\n".join(lines),
        reply_markup=kb_back("adm_panel"),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_bot_mgmt(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    sync_statuses()
    bots = list(all_bots().values())
    total = len(bots)
    pending_count = sum(1 for b in bots if b.get("pending"))
    running = sum(1 for b in bots if b.get("status") == "running")
    stopped = sum(1 for b in bots if b.get("status") in ("stopped", "manually_stopped") and not b.get("pending"))
    error_count = sum(1 for b in bots if b.get("status") == "error" and not b.get("pending"))
    sec_blocked = sum(1 for b in bots if b.get("security_blocked") and not b.get("pending"))
    text = (
        "🧰 <b>Bᴏᴛꜱ Mᴀɴᴀɢᴇᴍᴇɴᴛ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"📂 <b>Tᴏᴛᴀʟ Uᴘʟᴏᴀᴅᴇᴅ:</b> <code>{total}</code>\n"
        f"🟢 <b>Rᴜɴɴɪɴɢ:</b> <code>{running}</code>\n"
        f"🔴 <b>Sᴛᴏᴘᴘᴇᴅ:</b> <code>{stopped}</code>\n"
        f"🟡 <b>Eʀʀᴏʀ:</b> <code>{error_count}</code>\n"
        f"🔒 <b>Sᴇᴄᴜʀɪᴛʏ Bʟᴏᴄᴋᴇᴅ:</b> <code>{sec_blocked}</code>\n"
        f"⏳ <b>Pᴇɴᴅɪɴɢ Aᴘᴘʀᴏᴠᴀʟ:</b> <code>{pending_count}</code>"
    )
    # This menu can be reached both from plain text menus AND from a
    # document/caption message (e.g. the "Approved & Started!" screen), so
    # edit whichever one actually applies -- edit_message_text fails silently
    # (raises, gets swallowed by PTB) when the source message is a document
    # with only a caption, which is why "Back" used to do nothing there.
    is_media_msg = bool(q.message and q.message.document)
    try:
        if is_media_msg:
            await q.edit_message_caption(text, reply_markup=kb_admin_bot_mgmt(), parse_mode=ParseMode.HTML)
        else:
            await q.edit_message_text(text, reply_markup=kb_admin_bot_mgmt(), parse_mode=ParseMode.HTML)
    except Exception:
        try:
            await ctx.bot.send_message(
                chat_id=update.effective_chat.id, text=text,
                reply_markup=kb_admin_bot_mgmt(), parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass

async def cb_adm_start_all(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    global _start_all_active
    if _start_all_active:
        await q.answer("⏳ Sᴛᴀʀᴛ Aʟʟ Iꜱ Aʟʀᴇᴀᴅʏ Rᴜɴɴɪɴɢ…", show_alert=True)
        return
    _start_all_cancel.clear()
    _start_all_active = True
    await q.answer("Sᴛᴀʀᴛɪɴɢ Aʟʟ Bᴏᴛꜱ…")
    await q.edit_message_text(
        "<b>▶️</b> <b>Sᴛᴀʀᴛɪɴɢ Aʟʟ Bᴏᴛꜱ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>⏳ Pʟᴇᴀꜱᴇ Wᴀɪᴛ, Tʜɪꜱ Mᴀʏ Tᴀᴋᴇ A Mᴏᴍᴇɴᴛ…</b>\n"
        "<b>🤖 Lᴀᴜɴᴄʜɪɴɢ Bᴏᴛꜱ Oɴᴇ Bʏ Oɴᴇ Tᴏ Aᴠᴏɪᴅ Oᴠᴇʀʟᴏᴀᴅ.</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🛑 Cᴀɴᴄᴇʟ", callback_data="adm_cancel_start_all", style="danger")],
        ]),
        parse_mode=ParseMode.HTML,
    )

    async def _do_start_all():
        global _start_all_active
        try:
            result = await asyncio.to_thread(proc_start_all)

            errors = result["errors"][:5]
            truncated = any(len(e) >= 160 for e in result["errors"])
            if errors:
                err_lines = "\n".join(f"• {h(e)}" for e in errors)
                more = f"\n<b>…Aɴᴅ {len(result['errors'])-5} Mᴏʀᴇ</b>" if len(result["errors"]) > 5 else ""
                logs_hint = "\n<b>Sᴇᴇ /logs Fᴏʀ Fᴜʟʟ Eʀʀᴏʀ Dᴇᴛᴀɪʟꜱ.</b>" if truncated else ""
                error_block = (
                    f"\n\n⚠️ <b>Fɪʀꜱᴛ Eʀʀᴏʀꜱ</b>\n"
                    f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"{err_lines}{more}{logs_hint}"
                )
            else:
                error_block = ""

            usernames = result.get("usernames", [])
            if usernames:
                # Plain text (no <code>) so @usernames render as tappable
                # mentions that open the bot's own DM.
                uname_lines = "\n".join(f"• {h(u)}" for u in usernames[:30])
                more = f"\n<b>…Aɴᴅ {len(usernames)-30} Mᴏʀᴇ</b>" if len(usernames) > 30 else ""
                uname_block = (
                    f"\n\n🤖 <b>Sᴛᴀʀᴛᴇᴅ Bᴏᴛꜱ</b>\n"
                    f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"{uname_lines}{more}"
                )
            else:
                uname_block = ""

            cancelled_line = (
                f"🛑 <b>Cᴀɴᴄᴇʟʟᴇᴅ       :</b> {result['cancelled']}\n" if result.get("cancelled") else ""
            )
            title = "🛑 <b>Sᴛᴀʀᴛ Aʟʟ Cᴀɴᴄᴇʟʟᴇᴅ</b>" if result.get("<b>was_cancelled</b>") else "✅ <b>Sᴛᴀʀᴛ Aʟʟ Cᴏᴍᴘʟᴇᴛᴇ</b>"

            try:
                await q.edit_message_text(
                    f"{title}\n"
                    "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"✅ <b>Sᴛᴀʀᴛᴇᴅ        :</b> {result['started']}\n"
                    f"🟢 <b>Aʟʀᴇᴀᴅʏ Rᴜɴɴɪɴɢ :</b> {result['already']}\n"
                    f"⏳ <b>Sᴋɪᴘᴘᴇᴅ Pᴇɴᴅɪɴɢ :</b> {result['skipped']}\n"
                    f"{cancelled_line}"
                    f"❌ <b>Fᴀɪʟᴇᴅ          :</b> {result['failed']}"
                    f"{uname_block}"
                    f"{error_block}",
                    reply_markup=kb_admin_bot_mgmt(),
                    parse_mode=ParseMode.HTML,
                )
            except Exception:
                pass
        finally:
            _start_all_active = False
            _start_all_cancel.clear()

    asyncio.create_task(_do_start_all())


async def cb_adm_cancel_start_all(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not _start_all_active:
        await q.answer("Nᴏᴛʜɪɴɢ Tᴏ Cᴀɴᴄᴇʟ — Sᴛᴀʀᴛ Aʟʟ Iꜱɴ'ᴛ Rᴜɴɴɪɴɢ.", show_alert=True)
        return
    _start_all_cancel.set()
    await q.answer("🛑 Cᴀɴᴄᴇʟʟɪɴɢ… Fɪɴɪꜱʜɪɴɢ Tʜᴇ Cᴜʀʀᴇɴᴛ Bᴏᴛ, Tʜᴇɴ Sᴛᴏᴘᴘɪɴɢ.", show_alert=True)

async def cb_adm_stop_all(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer("Sᴛᴏᴘᴘɪɴɢ Aʟʟ Bᴏᴛꜱ…")
    await q.edit_message_text("❌ <b>Sᴛᴏᴘᴘɪɴɢ Aʟʟ Bᴏᴛꜱ…</b>\n\n<b>Pʟᴇᴀꜱᴇ Wᴀɪᴛ.</b>", parse_mode=ParseMode.HTML)
    result = proc_stop_all()
    errors = result["errors"][:5]
    error_text = ("\n\n<b>Fɪʀꜱᴛ Eʀʀᴏʀꜱ:</b>\n" + "\n".join(f"<b>•</b> <code>{h(e)}</code>" for e in errors)) if errors else ""
    await q.edit_message_text(
        "❌ <b>Sᴛᴏᴘ Aʟʟ Cᴏᴍᴘʟᴇᴛᴇ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"✅ <b>Sᴛᴏᴘᴘᴇᴅ:</b> <b>{result['stopped']}</b>\n"
        f"🔴 <b>Aʟʀᴇᴀᴅʏ Oꜰꜰ:</b> <b>{result['already']}</b>\n"
        f"❌ <b>Fᴀɪʟᴇᴅ:</b> <b>{result['failed']}</b>"
        f"{error_text}",
        reply_markup=kb_admin_bot_mgmt(),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_stopped_bots(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    sync_statuses()
    bots = {bid: b for bid, b in all_bots().items()
            if b.get("status") in ("stopped", "manually_stopped") and not b.get("pending")}
    if not bots:
        await q.edit_message_text(
            "🔴 <b>Sᴛᴏᴘᴘᴇᴅ Bᴏᴛꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            "<b>Nᴏ Sᴛᴏᴘᴘᴇᴅ Bᴏᴛꜱ Aᴛ Tʜᴇ Mᴏᴍᴇɴᴛ.</b>",
            reply_markup=kb_admin_bot_mgmt(), parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for bid, b in list(bots.items())[:30]:
        label = f"🔴 {b.get('file_name', bid)}"
        rows.append([InlineKeyboardButton(label, callback_data=f"adm_rbot_{bid}", style="primary")])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_bot_mgmt", style="primary")])
    await q.edit_message_text(
        f"🔴 <b>Sᴛᴏᴘᴘᴇᴅ Bᴏᴛꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>{len(bots)}</b> <b>Bᴏᴛ(ꜱ) Sᴛᴏᴘᴘᴇᴅ.</b>\n<b>Sᴇʟᴇᴄᴛ Tᴏ Mᴀɴᴀɢᴇ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )


async def cb_adm_error_bots(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    sync_statuses()
    bots = {bid: b for bid, b in all_bots().items()
            if b.get("status") == "error" and not b.get("pending")}
    if not bots:
        await q.edit_message_text(
            "🟡 <b>Eʀʀᴏʀ Bᴏᴛꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            "<b>Nᴏ Bᴏᴛꜱ Wɪᴛʜ Eʀʀᴏʀꜱ Aᴛ Tʜᴇ Mᴏᴍᴇɴᴛ.</b>",
            reply_markup=kb_admin_bot_mgmt(), parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for bid, b in list(bots.items())[:30]:
        label = f"🟡 {b.get('file_name', bid)}"
        rows.append([InlineKeyboardButton(label, callback_data=f"adm_rbot_{bid}", style="primary")])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_bot_mgmt", style="primary")])
    await q.edit_message_text(
        f"🟡 <b>Eʀʀᴏʀ Bᴏᴛꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>{len(bots)}</b> <b>Bᴏᴛ(ꜱ) Wɪᴛʜ Eʀʀᴏʀꜱ.</b>\n<b>Sᴇʟᴇᴄᴛ Tᴏ Mᴀɴᴀɢᴇ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )


async def cb_adm_security_bots(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id not in ADMIN_IDS:
        await q.answer("⛔ Aᴅᴍɪɴꜱ Oɴʟʏ.", show_alert=True)
        return
    sync_statuses()
    bots = {bid: b for bid, b in all_bots().items()
            if b.get("security_blocked") and not b.get("pending")}
    if not bots:
        await q.edit_message_text(
            "🔒 <b>Sᴇᴄᴜʀɪᴛʏ Bʟᴏᴄᴋᴇᴅ Bᴏᴛꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            "<b>Nᴏ Bᴏᴛꜱ Aʀᴇ Cᴜʀʀᴇɴᴛʟʏ Bʟᴏᴄᴋᴇᴅ Bʏ Sᴇᴄᴜʀɪᴛʏ.</b>",
            reply_markup=kb_admin_bot_mgmt(), parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for bid, b in list(bots.items())[:30]:
        fname  = b.get("file_name", bid)
        uid    = b.get("user_id", "?")
        reason = (b.get("security_block_reason") or "security scan")[:40]
        rows.append([InlineKeyboardButton(
            f"🔒 {fname}  (Uɪᴅ:{uid})",
            callback_data=f"adm_secbot_{bid}", style="primary",
        )])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_bot_mgmt", style="primary")])
    await q.edit_message_text(
        f"🔒 <b>Sᴇᴄᴜʀɪᴛʏ Bʟᴏᴄᴋᴇᴅ Bᴏᴛꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>{len(bots)}</b> <b>Bᴏᴛ(ꜱ) Bʟᴏᴄᴋᴇᴅ Bʏ Sᴇᴄᴜʀɪᴛʏ Sᴄᴀɴ.</b>\n"
        f"<b>Sᴇʟᴇᴄᴛ A Bᴏᴛ Tᴏ Fᴏʀᴄᴇ-Sᴛᴀʀᴛ Iᴛ Wɪᴛʜ Aᴅᴍɪɴ Pᴏᴡᴇʀ.</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )


async def cb_adm_secbot(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id not in ADMIN_IDS:
        await q.answer("⛔ Aᴅᴍɪɴꜱ Oɴʟʏ.", show_alert=True)
        return
    bid = q.data.split("adm_secbot_", 1)[1]
    b   = get_bot(bid)
    if not b:
        await q.edit_message_text("❌ Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.", reply_markup=kb_back("adm_security_bots"))
        return
    reason  = b.get("security_block_reason") or "Unknown security block reason"
    fname   = b.get("file_name", bid)
    uid     = b.get("user_id", "?")
    status  = b.get("status", "error")
    text = (
        f"🔒 <b>Sᴇᴄᴜʀɪᴛʏ Bʟᴏᴄᴋᴇᴅ Bᴏᴛ</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"📄 <b>Fɪʟᴇ:</b>   <code>{h(fname)}</code>\n"
        f"👤 <b>Uꜱᴇʀ ID:</b> <code>{uid}</code>\n"
        f"📊 <b>Sᴛᴀᴛᴜꜱ:</b>  <code>{status}</code>\n\n"
        f"🛡 <b>Bʟᴏᴄᴋ Rᴇᴀꜱᴏɴ:</b>\n"
        f"<code>{h(reason)}</code>\n\n"
        f"⚠️ <b>Fᴏʀᴄᴇ-Sᴛᴀʀᴛ Bʏᴘᴀꜱꜱᴇꜱ Aʟʟ Sᴇᴄᴜʀɪᴛʏ Cʜᴇᴄᴋꜱ.\n"
        f"Oɴʟʏ Uꜱᴇ Tʜɪꜱ Iꜰ Yᴏᴜ Hᴀᴠᴇ Pᴇʀꜱᴏɴᴀʟʟʏ Rᴇᴠɪᴇᴡᴇᴅ Tʜᴇ Fɪʟᴇ.</b>"
    )
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("⚡ Fᴏʀᴄᴇ Sᴛᴀʀᴛ (Aᴅᴍɪɴ Pᴏᴡᴇʀ)", callback_data=f"adm_force_start_{bid}", style="success")],
        [InlineKeyboardButton("📋 Vɪᴇᴡ Lᴏɢꜱ",  callback_data=f"admbact_logs_{bid}", style="primary"),
         InlineKeyboardButton("🗑️ Dᴇʟᴇᴛᴇ",     callback_data=f"admbact_stop_{bid}", style="danger")],
        [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_security_bots", style="primary")],
    ])
    await q.edit_message_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)


async def cb_adm_force_start(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer("⚡ Fᴏʀᴄᴇ-ꜱᴛᴀʀᴛɪɴɢ…")
    if update.effective_user.id not in ADMIN_IDS:
        await q.answer("⛔ Aᴅᴍɪɴꜱ Oɴʟʏ.", show_alert=True)
        return
    bid = q.data.split("adm_force_start_", 1)[1]
    b   = get_bot(bid)
    if not b:
        await q.edit_message_text("❌ Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.", reply_markup=kb_back("adm_security_bots"))
        return
    fname = b.get("file_name", bid)
    await q.edit_message_text(
        f"⚡ <b>Fᴏʀᴄᴇ-Sᴛᴀʀᴛɪɴɢ Bᴏᴛ…</b>\n\n"
        f"📄 <code>{h(fname)}</code>\n\n"
        f"<b>Bʏᴘᴀꜱꜱɪɴɢ Sᴇᴄᴜʀɪᴛʏ Cʜᴇᴄᴋꜱ — Pʟᴇᴀꜱᴇ Wᴀɪᴛ.</b>",
        parse_mode=ParseMode.HTML,
    )

    async def _do_force():
        ok, msg = await asyncio.to_thread(proc_force_start, bid)
        result_text = (
            f"⚡ <b>Fᴏʀᴄᴇ-Sᴛᴀʀᴛ {'✅ Success' if ok else '❌ Failed'}</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <code>{h(fname)}</code>\n\n"
            f"{msg}"
        )
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("🔒 Sᴇᴄᴜʀɪᴛʏ Bʟᴏᴄᴋᴇᴅ Lɪꜱᴛ", callback_data="adm_security_bots", style="primary")],
            [InlineKeyboardButton("🧩 Bᴏᴛ Mᴀɴᴀɢᴇᴍᴇɴᴛ",        callback_data="adm_bot_mgmt", style="primary")],
        ])
        try:
            await q.edit_message_text(result_text, reply_markup=kb, parse_mode=ParseMode.HTML)
        except Exception:
            pass

    asyncio.create_task(_do_force())


#  DYNAMIC PLANS HELPERS

def get_custom_plans() -> dict:
    """Load custom plans created by admin from the DB settings."""
    raw = get_setting("custom_plans", "")
    if not raw:
        return {}
    try:
        import json as _json
        return _json.loads(raw)
    except Exception:
        return {}

def save_custom_plans(plans: dict):
    """Persist custom plans dict to DB settings."""
    import json as _json
    upd_settings({"custom_plans": _json.dumps(plans)})

def get_all_plans() -> dict:
    """Return merged PLANS dict (built-in + custom admin-defined plans)."""
    merged = dict(PLANS)
    merged.update(get_custom_plans())
    return merged

#  ADMIN: DELETE ERROR FILES

async def cb_adm_del_error_files(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id not in ADMIN_IDS:
        await q.answer("Uɴᴀᴜᴛʜᴏʀɪᴢᴇᴅ.", show_alert=True)
        return

    async def _do_delete():
        await asyncio.to_thread(_delete_error_files_sync)
        try:
            sync_statuses()
            bots = all_bots()
            deleted = sum(
                1 for b in bots.values()
                if b.get("status") == "error" or not b.get("bot_token", "").strip()
            )
        except Exception:
            deleted = 0
        try:
            await q.edit_message_text(
                f"🗑️ <b>Dᴇʟᴇᴛᴇ Eʀʀᴏʀ Fɪʟᴇꜱ — Dᴏɴᴇ</b>\n"
                f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"✅ <b>Dᴇʟᴇᴛᴇᴅ:</b> <b>{_del_err_result.get('deleted',0)}</b> <b>Fɪʟᴇ(ꜱ) Rᴇᴍᴏᴠᴇᴅ Fʀᴏᴍ Dɪꜱᴋ + DB</b>\n"
                f"⏭ <b>Sᴋɪᴘᴘᴇᴅ (Nᴏ Fɪʟᴇ):</b> <b>{_del_err_result.get('skipped',0)}</b>\n\n"
                f"<b>Rᴇᴍᴏᴠᴇᴅ Fɪʟᴇꜱ Aɴᴅ DB Eɴᴛʀɪᴇꜱ Fᴏʀ Bᴏᴛꜱ Wɪᴛʜ Eʀʀᴏʀꜱ Oʀ Mɪꜱꜱɪɴɢ Tᴏᴋᴇɴꜱ.</b>",
                reply_markup=kb_admin_bot_mgmt(),
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass

    _del_err_result = {}

    def _delete_error_files_sync():
        sync_statuses()
        bots = all_bots()
        deleted = 0
        skipped = 0
        for bid, b in list(bots.items()):
            status = b.get("status", "off")
            tok = b.get("bot_token", "").strip()
            fp = b.get("file_path", "")
            has_file = bool(fp) and (
                os.path.exists(fp) or
                os.path.exists(fp + ".enc")
            )
            if not has_file and tok:
                skipped += 1
                continue
            if status == "error" or not tok:
                try:
                    proc_stop(bid)
                except Exception:
                    pass
                remove_bot_file(b)
                del_bot(bid)
                deleted += 1
        _del_err_result["deleted"] = deleted
        _del_err_result["skipped"] = skipped

    await q.edit_message_text(
        "🗑️ <b>Dᴇʟᴇᴛɪɴɢ Eʀʀᴏʀ Fɪʟᴇꜱ…</b>\n\n<b>Rᴜɴɴɪɴɢ Iɴ Bᴀᴄᴋɢʀᴏᴜɴᴅ — Pʟᴇᴀꜱᴇ Wᴀɪᴛ.</b>",
        parse_mode=ParseMode.HTML,
    )
    asyncio.create_task(_do_delete())

#  ADMIN: DELETE STOPPED BOTS — manual button deletes free-plan bots that
#  have sat stopped for 3+ days; a background loop (below) does the same
#  automatically after 7 days. Paid-plan bots are never touched by either.

def _bot_stopped_duration_days(b: dict) -> Optional[float]:
    """Days since this bot's status last flipped to stopped/manually_stopped.
    Returns None if we have no stopped_at timestamp (e.g. legacy entries)."""
    ts = b.get("stopped_at")
    if not ts:
        return None
    try:
        return (_now_ist() - _parse_dt(ts)).total_seconds() / 86400.0
    except Exception:
        return None

def _delete_stopped_bots_sync(min_days: float, free_only: bool = True) -> dict:
    """Delete stopped bots (file + DB entry) that have been stopped for at
    least `min_days`. When free_only is True, paid-plan users' bots are
    skipped no matter how long they've been stopped."""
    sync_statuses()
    bots = all_bots()
    result = {"deleted": 0, "skipped_recent": 0, "skipped_paid": 0}
    for bid, b in list(bots.items()):
        if b.get("pending"):
            continue
        if b.get("status") not in ("stopped", "manually_stopped"):
            continue
        days = _bot_stopped_duration_days(b)
        if days is None or days < min_days:
            result["skipped_recent"] += 1
            continue
        if free_only:
            uid = b.get("user_id")
            if uid is not None and not _is_free_user(int(uid)):
                result["skipped_paid"] += 1
                continue
        try:
            proc_stop(bid)
        except Exception:
            pass
        remove_bot_file(b)
        del_bot(bid)
        result["deleted"] += 1
    return result

_DEL_STOPPED_MANUAL_MIN_DAYS = 3.0

async def cb_adm_del_stopped_bots(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id not in ADMIN_IDS:
        await q.answer("Uɴᴀᴜᴛʜᴏʀɪᴢᴇᴅ.", show_alert=True)
        return

    async def _do_delete():
        result = await asyncio.to_thread(_delete_stopped_bots_sync, _DEL_STOPPED_MANUAL_MIN_DAYS, True)
        try:
            await q.edit_message_text(
                f"🗑️ <b>Dᴇʟᴇᴛᴇ Sᴛᴏᴘᴘᴇᴅ Bᴏᴛꜱ — Dᴏɴᴇ</b>\n"
                f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"✅ <b>Dᴇʟᴇᴛᴇᴅ:</b> <b>{result['deleted']}</b> <b>Bᴏᴛ(ꜱ) — Fʀᴇᴇ Pʟᴀɴ, Sᴛᴏᴘᴘᴇᴅ ≥3 Dᴀʏꜱ</b>\n"
                f"⏭ <b>Sᴋɪᴘᴘᴇᴅ (Sᴛᴏᴘᴘᴇᴅ &lt;3 Dᴀʏꜱ):</b> <b>{result['skipped_recent']}</b>\n"
                f"💎 <b>Sᴋɪᴘᴘᴇᴅ (Pᴀɪᴅ Pʟᴀɴ):</b> <b>{result['skipped_paid']}</b>\n\n"
                f"<b>Oɴʟʏ Fʀᴇᴇ-ᴘʟᴀɴ Bᴏᴛꜱ Sᴛᴏᴘᴘᴇᴅ Fᴏʀ 3+ Dᴀʏꜱ Aʀᴇ Eʟɪɢɪʙʟᴇ.</b>",
                reply_markup=kb_admin_bot_mgmt(),
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass

    await q.edit_message_text(
        "🗑️ <b>Dᴇʟᴇᴛɪɴɢ Sᴛᴏᴘᴘᴇᴅ Bᴏᴛꜱ…</b>\n\n<b>Rᴜɴɴɪɴɢ Iɴ Bᴀᴄᴋɢʀᴏᴜɴᴅ — Pʟᴇᴀꜱᴇ Wᴀɪᴛ.</b>",
        parse_mode=ParseMode.HTML,
    )
    asyncio.create_task(_do_delete())

#  ADMIN: NEW PLAN

async def cb_adm_new_plan(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id not in ADMIN_IDS:
        await q.answer("Uɴᴀᴜᴛʜᴏʀɪᴢᴇᴅ.", show_alert=True)
        return
    set_st(ctx, "adm_new_plan_name")
    await q.edit_message_text(
        "➕ <b>Nᴇᴡ Pʟᴀɴ — Sᴛᴇᴘ 1/4</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "📝 <b>Sᴇɴᴅ Tʜᴇ Pʟᴀɴ Nᴀᴍᴇ.</b>\n"
        "<b>Exᴀᴍᴘʟᴇ: Gᴏʟᴅ, Sɪʟᴠᴇʀ, Pʀᴏ</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

#  ADMIN: MANAGE PLANS

async def cb_adm_manage_plans(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id not in ADMIN_IDS:
        await q.answer("Uɴᴀᴜᴛʜᴏʀɪᴢᴇᴅ.", show_alert=True)
        return
    all_pl = get_all_plans()

    def _mp_price_key(item):
        pk, pl = item
        if pk == "free":
            return -1
        price_str = pl.get("price", "")
        m = re.search(r"[\d,]+", price_str.replace(",", ""))
        try:
            return float(m.group().replace(",", "")) if m else 9999999
        except Exception:
            return 9999999

    sorted_plans = sorted(all_pl.items(), key=_mp_price_key)
    rows = []
    for pk, pl in sorted_plans:
        lim = pl.get("file_limit", 0)
        lim_str = "♾️" if lim == UNLIMITED_SENTINEL else str(lim)
        ram = pl.get("ram_mb", 0)
        ram_str = "♾️" if ram == UNLIMITED_SENTINEL else (f"{ram/1024:g}GB" if ram >= 1024 else f"{ram}MB")
        approval = "✅" if pl.get("approval", False) else "🔓"
        label = f"{pl.get('emoji','📦')} {pl.get('name', pk)} — {pl.get('price','N/A')} | {lim_str} files | {ram_str} RAM | {approval}"
        rows.append([InlineKeyboardButton(label, callback_data=f"adm_mplan_{pk}", style="primary")])
    rows.append([InlineKeyboardButton("➕ Nᴇᴡ Pʟᴀɴ", callback_data="adm_new_plan", style="primary")])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")])
    await q.edit_message_text(
        "🔧 <b>Mᴀɴᴀɢᴇ Pʟᴀɴꜱ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Pʟᴀɴꜱ Sᴏʀᴛᴇᴅ Bʏ Pʀɪᴄᴇ (Lᴏᴡ → Hɪɢʜ).\nSᴇʟᴇᴄᴛ A Pʟᴀɴ Tᴏ Eᴅɪᴛ Pʀɪᴄᴇ, Dᴜʀᴀᴛɪᴏɴ, Fɪʟᴇ Lɪᴍɪᴛ, Oʀ Aᴘᴘʀᴏᴠᴀʟ:</b>",
        reply_markup=InlineKeyboardMarkup(rows),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_mplan(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id not in ADMIN_IDS:
        await q.answer("Uɴᴀᴜᴛʜᴏʀɪᴢᴇᴅ.", show_alert=True)
        return
    plan_key = q.data.split("adm_mplan_", 1)[1]
    all_pl = get_all_plans()
    if plan_key not in all_pl:
        await q.answer("Pʟᴀɴ Nᴏᴛ Fᴏᴜɴᴅ.", show_alert=True)
        return
    pl = all_pl[plan_key]
    lim = pl.get("file_limit", 0)
    lim_str = "Unlimited" if lim == UNLIMITED_SENTINEL else str(lim)
    ram = pl.get("ram_mb", 0)
    ram_str = "Unlimited" if ram == UNLIMITED_SENTINEL else f"{ram} MB"
    approval_str = "Yes" if pl.get("approval", False) else "No"
    set_st(ctx, "adm_edit_plan_price", edit_plan_key=plan_key)
    await q.edit_message_text(
        f"🔧 <b>Eᴅɪᴛ Pʟᴀɴ: {pl.get('emoji','')} {pl.get('name', plan_key)}</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"💰 <b>Cᴜʀʀᴇɴᴛ Pʀɪᴄᴇ:</b> {pl.get('price','N/A')}\n"
        f"📅 <b>Cᴜʀʀᴇɴᴛ Dᴜʀᴀᴛɪᴏɴ:</b> {pl.get('duration_days', 'N/A')} <b>Dᴀʏ(ꜱ)</b>\n"
        f"📁 <b>Cᴜʀʀᴇɴᴛ Fɪʟᴇ Lɪᴍɪᴛ:</b> {lim_str}\n"
        f"🧠 <b>Cᴜʀʀᴇɴᴛ RAM Lɪᴍɪᴛ:</b> {ram_str}\n"
        f"✅ <b>Aᴘᴘʀᴏᴠᴀʟ Rᴇǫᴜɪʀᴇᴅ:</b> {approval_str}\n\n"
        f"<b>Sᴛᴇᴘ 1/4 — 💬 Sᴇɴᴅ Tʜᴇ Nᴇᴡ Pʀɪᴄᴇ</b> <b>(e.g.</b> <code>₹149 / Month</code> <b>Oʀ Kᴇᴇᴘ Sᴀᴍᴇ, Sᴇɴᴅ</b> <code>-</code> <b>Tᴏ Sᴋɪᴘ):</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_manage_plans", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_running(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    sync_statuses()
    running = [b for b in all_bots().values() if _live_status(b) == "running"]
    if not running:
        await q.edit_message_text(
            "🤖 <b>Rᴜɴɴɪɴɢ Bᴏᴛꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Nᴏ Bᴏᴛꜱ Cᴜʀʀᴇɴᴛʟʏ Rᴜɴɴɪɴɢ.</b>",
            reply_markup=kb_admin_bot_mgmt(), parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for b in running:
        uid_s = str(b["user_id"])
        u = get_user(int(uid_s))
        uname = f"@{u['username']}" if u and u.get("username") else (u.get("first_name","") if u else f"uid:{uid_s}")
        rows.append([InlineKeyboardButton(
            f"🟢 {h(b['file_name'])} ({h(uname)})",
            callback_data=f"adm_rbot_{b['bot_id']}"
        , style="primary")])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_bot_mgmt", style="primary")])
    await q.edit_message_text(
        f"🤖 <b>Rᴜɴɴɪɴɢ Bᴏᴛꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>{len(running)}</b> <b>Aᴄᴛɪᴠᴇ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_rbot(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    bid = q.data.split("adm_rbot_",1)[1]
    b   = get_bot(bid)
    if not b:
        await q.edit_message_text("❌ Nᴏᴛ Fᴏᴜɴᴅ.", reply_markup=kb_back("adm_running"))
        return
    s   = b.get("status","stopped")
    pid = b.get("pid")
    proc_info = get_bot_proc_info(bid)
    bot_username = await auto_fetch_bot_username(
        get_decrypted_bot_token(b) or extract_bot_token(b.get("file_path",""))
    )
    username_line = f"🤖 <b>Bᴏᴛ Uꜱᴇʀɴᴀᴍᴇ:</b> <b>@</b>{h(bot_username)}\n" if bot_username else ""
    owner = get_user(b["user_id"])
    plan_key = (owner or {}).get("plan", "free")
    pl = PLANS.get(plan_key, PLANS["free"])
    plan_str = f"{pl.get('emoji','')} {pl.get('name', plan_key)}"
    text = (
        f"🤖 <b>Bᴏᴛ (Aᴅᴍɪɴ Vɪᴇᴡ)</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"📄 <b>Fɪʟᴇ:</b>   <code>{h(b['file_name'])}</code>\n"
        f"👤 <b>Uꜱᴇʀ:</b>   <code>{b['user_id']}</code> <b>(</b>{plan_str}<b>)</b>\n"
        f"{username_line}"
        f"📊 <b>Sᴛᴀᴛᴜꜱ:</b> {si(s)}\n"
    )
    if pid:
        text += f"⚙️ <b>PID:</b>    <code>{pid}</code>\n"
    if s == "running":
        text += f"⏱️ <b>Uᴘᴛɪᴍᴇ:</b> <code>{h(bot_uptime(b))}</code>\n"
        ram_str = proc_info.get("ram") or "N/A"
        text += f"🧠 <b>Rᴀᴍ Uꜱᴇᴅ:</b> <code>{ram_str}</code>\n"
        if proc_info.get("cpu"):
            text += f"⚙️ <b>CPU:</b>    <code>{proc_info['cpu']}</code>\n"
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("▶️ Sᴛᴀʀᴛ",      callback_data=f"admbact_start_{bid}", style="success"),
         InlineKeyboardButton("❌ Sᴛᴏᴘ",        callback_data=f"admbact_stop_{bid}", style="danger"),
         InlineKeyboardButton("🔄 Rᴇꜱᴛᴀʀᴛ",    callback_data=f"admbact_restart_{bid}", style="primary")],
        [InlineKeyboardButton("📋 Lᴏɢꜱ",       callback_data=f"admbact_logs_{bid}", style="primary"),
         InlineKeyboardButton("💾 Sᴀᴠᴇ",       callback_data=f"admbact_save_{bid}", style="success")],
        [InlineKeyboardButton("🔁 Rᴇᴘʟᴀᴄᴇ Fɪʟᴇ", callback_data=f"adm_replace_pick_{bid}", style="primary"),
         InlineKeyboardButton("👤 Tʀᴀɴꜱꜰᴇʀ",   callback_data=f"admbact_transfer_{bid}", style="primary")],
        [InlineKeyboardButton("🔙 Bᴀᴄᴋ",       callback_data="adm_running", style="primary")],
    ])
    await q.edit_message_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)

async def cb_admbact(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    parts = q.data.split("_",2)
    if len(parts) < 3:
        return
    action, bid = parts[1], parts[2]
    if action == "logs":
        logs_md = format_logs_md2(bid)
        await q.edit_message_text(
            logs_md,
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔄 Rᴇꜰʀᴇꜱʜ",    callback_data=f"admbact_logs_{bid}", style="primary"),
                 InlineKeyboardButton("📡 Lɪᴠᴇ Lᴏɢꜱ", callback_data=f"bact_livelogs_{bid}", style="primary")],
                [InlineKeyboardButton("🔙 Bᴀᴄᴋ",       callback_data=f"adm_rbot_{bid}", style="primary")],
            ]),
            parse_mode=ParseMode.MARKDOWN_V2,
        )
        return
    if action == "save":
        b = get_bot(bid)
        if not b:
            await q.answer("❌ Nᴏᴛ Fᴏᴜɴᴅ.", show_alert=True)
            return
        send_fp = get_sendable_file_path(b)
        if not send_fp:
            await q.answer("❌ Fɪʟᴇ Nᴏᴛ Fᴏᴜɴᴅ Oɴ Dɪꜱᴋ.", show_alert=True)
            return
        stored_fp = b.get("file_path","")
        _tmp_created = (send_fp != stored_fp and os.path.exists(send_fp))
        bk = os.path.join(BACKUP_DIR, str(b["user_id"]))
        os.makedirs(bk, exist_ok=True)
        try:
            shutil.copy2(send_fp, os.path.join(bk, b["file_name"]))
        except Exception:
            pass
        try:
            with open(send_fp,"rb") as f:
                await ctx.bot.send_document(
                    chat_id=OWNER_ID, document=f, filename=b["file_name"],
                    caption=f"💾 <b>Sᴀᴠᴇᴅ Fɪʟᴇ</b>\n👤 <code>{b['user_id']}</code>\n📄 <code>{h(b['file_name'])}</code>",
                    parse_mode=ParseMode.HTML,
                )
            await q.answer("✅ Fɪʟᴇ Sᴇɴᴛ Tᴏ Yᴏᴜʀ DM!", show_alert=True)
        except Exception as e:
            await q.answer(f"❌ {e}", show_alert=True)
        finally:
            if _tmp_created and os.path.exists(send_fp):
                try:
                    os.remove(send_fp)
                except Exception:
                    pass
        return
    if action == "transfer":
        set_st(ctx, "adm_transfer_bot", transfer_bid=bid)
        b = get_bot(bid)
        fname = b.get("file_name","") if b else bid
        await q.edit_message_text(
            f"👤 <b>Tʀᴀɴꜱꜰᴇʀ Bᴏᴛ Oᴡɴᴇʀꜱʜɪᴘ (Aᴅᴍɪɴ)</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <b>Bᴏᴛ:</b> <code>{h(fname)}</code>\n\n"
            f"<b>Sᴇɴᴅ Tʜᴇ Uꜱᴇʀ ID Oꜰ Tʜᴇ Nᴇᴡ Oᴡɴᴇʀ.</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data=f"adm_rbot_{bid}", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return
    if action == "stop":      proc_stop(bid)
    elif action == "restart": await asyncio.get_running_loop().run_in_executor(None, proc_restart, bid)
    elif action == "start":   await asyncio.get_running_loop().run_in_executor(None, proc_start, bid)
    b2 = get_bot(bid)
    msg = f"✅ <b>Aᴄᴛɪᴏɴ '{action}' Dᴏɴᴇ.</b>"
    await q.edit_message_text(msg, reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Rᴜɴɴɪɴɢ Bᴏᴛꜱ", callback_data="adm_running", style="primary")]]), parse_mode=ParseMode.HTML)


async def cb_adm_pending(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    pending = pending_bots()
    if not pending:
        await q.edit_message_text(
            "⏳ <b>Pᴇɴᴅɪɴɢ Aᴘᴘʀᴏᴠᴀʟꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Nᴏ Pᴇɴᴅɪɴɢ Uᴘʟᴏᴀᴅꜱ.</b>",
            reply_markup=kb_back("adm_panel"),
            parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for b in pending[:40]:
        uid_s = str(b.get("user_id"))
        u = get_user(int(uid_s))
        rows.append([InlineKeyboardButton(
            f"⏳ {h(b['file_name'])} — {h(user_display(uid_s, u))}",
            callback_data=f"adm_fdet_{uid_s}_{b['bot_id']}", style="primary",
        )])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")])
    await q.edit_message_text(
        f"⏳ <b>Pᴇɴᴅɪɴɢ Aᴘᴘʀᴏᴠᴀʟꜱ</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>{len(pending)}</b> <b>Uᴘʟᴏᴀᴅ(ꜱ) Aᴡᴀɪᴛɪɴɢ Rᴇᴠɪᴇᴡ:</b>",
        reply_markup=InlineKeyboardMarkup(rows),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_users_menu(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    users = all_users()
    total = len(users)
    premium_count = sum(
        1 for u in users.values() if u.get("plan", "free") not in ("free", None)
    )
    banned_count = len(_load().get("bans", []))
    custom_ram_count = sum(1 for u in users.values() if u.get("custom_ram_mb") is not None)
    rows = [
        [InlineKeyboardButton(f"👥 Aʟʟ Uꜱᴇʀꜱ ({total})",        callback_data="adm_users",         style="primary"),
         InlineKeyboardButton(f"💎 Pʀᴇᴍɪᴜᴍ Uꜱᴇʀꜱ ({premium_count})", callback_data="adm_premium_users", style="success")],
        [InlineKeyboardButton(f"🧠 Cᴜꜱᴛᴏᴍ RAM ({custom_ram_count})", callback_data="adm_customram_users", style="primary"),
         InlineKeyboardButton(f"🚫 Bᴀɴɴᴇᴅ Uꜱᴇʀꜱ ({banned_count})",   callback_data="adm_banned_users",  style="danger")],
        [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")],
    ]
    await q.edit_message_text(
        f"👥 <b>Uꜱᴇʀꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>{total}</b> <b>Rᴇɢɪꜱᴛᴇʀᴇᴅ Tᴏᴛᴀʟ.</b>\n"
        f"<b>Cʜᴏᴏꜱᴇ A Cᴀᴛᴇɢᴏʀʏ Tᴏ Vɪᴇᴡ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_customram_users(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    page = 0
    if q.data.startswith("adm_customram_users_page_"):
        try:
            page = int(q.data.split("adm_customram_users_page_", 1)[1])
        except ValueError:
            page = 0
    users = all_users()
    cram_items = [
        (uid, u) for uid, u in users.items()
        if u.get("custom_ram_mb") is not None
    ]
    if not cram_items:
        await q.edit_message_text(
            "🧠 <b>Nᴏ Uꜱᴇʀꜱ Wɪᴛʜ A Cᴜꜱᴛᴏᴍ RAM Aʟʟᴏᴡᴀɴᴄᴇ Yᴇᴛ.</b>",
            reply_markup=kb_back("adm_users_menu"), parse_mode=ParseMode.HTML,
        )
        return
    PAGE_SIZE = 20
    total_pages = max(1, (len(cram_items) + PAGE_SIZE - 1) // PAGE_SIZE)
    page = max(0, min(page, total_pages - 1))
    slice_ = cram_items[page * PAGE_SIZE:(page + 1) * PAGE_SIZE]
    rows = []
    for uid, u in slice_:
        cram = u.get("custom_ram_mb")
        cram_str = "Uɴʟɪᴍɪᴛᴇᴅ ♾️" if cram == UNLIMITED_SENTINEL else f"{cram} MB"
        rows.append([InlineKeyboardButton(f"🧠 {h(user_display(uid, u))} — {cram_str}", callback_data=f"adm_user_{uid}", style="primary")])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton("◀️ Pʀᴇᴠ", callback_data=f"adm_customram_users_page_{page-1}", style="primary"))
    if page < total_pages - 1:
        nav.append(InlineKeyboardButton("Nᴇxᴛ ▶️", callback_data=f"adm_customram_users_page_{page+1}", style="primary"))
    if nav:
        rows.append(nav)
    rows.append([InlineKeyboardButton("🔙 Uꜱᴇʀꜱ", callback_data="adm_users_menu", style="primary")])
    await q.edit_message_text(
        f"🧠 <b>Cᴜꜱᴛᴏᴍ RAM Uꜱᴇʀꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>{len(cram_items)}</b> <b>Uꜱᴇʀ(ꜱ) Wɪᴛʜ A Cᴜꜱᴛᴏᴍ RAM Oᴠᴇʀʀɪᴅᴇ  |  Pᴀɢᴇ</b> <b>{page+1}</b><b>/</b><b>{total_pages}</b><b>:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_users(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    page = 0
    if q.data.startswith("adm_users_page_"):
        try:
            page = int(q.data.split("adm_users_page_", 1)[1])
        except ValueError:
            page = 0
    users = all_users()
    if not users:
        await q.edit_message_text("👥 <b>Nᴏ Uꜱᴇʀꜱ Yᴇᴛ.</b>", reply_markup=kb_back("adm_users_menu"), parse_mode=ParseMode.HTML)
        return
    PAGE_SIZE = 20
    items = list(users.items())
    total_pages = max(1, (len(items) + PAGE_SIZE - 1) // PAGE_SIZE)
    page = max(0, min(page, total_pages - 1))
    slice_ = items[page * PAGE_SIZE:(page + 1) * PAGE_SIZE]
    rows = []
    for uid, u in slice_:
        p = u.get("plan","free")
        if p not in PLANS:
            p = "free"
        rows.append([InlineKeyboardButton(f"{PLANS[p]['emoji']} {h(user_display(uid, u))} [{p}]", callback_data=f"adm_user_{uid}", style="primary")])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton("◀️ Pʀᴇᴠ", callback_data=f"adm_users_page_{page-1}", style="primary"))
    if page < total_pages - 1:
        nav.append(InlineKeyboardButton("Nᴇxᴛ ▶️", callback_data=f"adm_users_page_{page+1}", style="primary"))
    if nav:
        rows.append(nav)
    rows.append([InlineKeyboardButton("🔍 Fɪɴᴅ Uꜱᴇʀ Bʏ ID", callback_data="adm_find_user_id", style="primary")])
    rows.append([InlineKeyboardButton("🔙 Uꜱᴇʀꜱ", callback_data="adm_users_menu", style="primary")])
    await q.edit_message_text(
        f"👥 <b>Aʟʟ Uꜱᴇʀꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>{len(users)}</b> <b>Rᴇɢɪꜱᴛᴇʀᴇᴅ  |  Pᴀɢᴇ</b> <b>{page+1}</b><b>/</b><b>{total_pages}</b><b>:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_premium_users(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    page = 0
    if q.data.startswith("adm_premium_users_page_"):
        try:
            page = int(q.data.split("adm_premium_users_page_", 1)[1])
        except ValueError:
            page = 0
    users = all_users()
    premium_items = [
        (uid, u) for uid, u in users.items()
        if u.get("plan", "free") not in ("free", None)
    ]
    if not premium_items:
        await q.edit_message_text(
            "💎 <b>Nᴏ Pʀᴇᴍɪᴜᴍ Uꜱᴇʀꜱ Yᴇᴛ.</b>",
            reply_markup=kb_back("adm_users_menu"), parse_mode=ParseMode.HTML,
        )
        return
    PAGE_SIZE = 20
    total_pages = max(1, (len(premium_items) + PAGE_SIZE - 1) // PAGE_SIZE)
    page = max(0, min(page, total_pages - 1))
    slice_ = premium_items[page * PAGE_SIZE:(page + 1) * PAGE_SIZE]
    rows = []
    for uid, u in slice_:
        p = u.get("plan", "free")
        if p not in PLANS:
            p = "free"
        rows.append([InlineKeyboardButton(f"{PLANS[p]['emoji']} {h(user_display(uid, u))} [{p}]", callback_data=f"adm_user_{uid}", style="success")])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton("◀️ Pʀᴇᴠ", callback_data=f"adm_premium_users_page_{page-1}", style="primary"))
    if page < total_pages - 1:
        nav.append(InlineKeyboardButton("Nᴇxᴛ ▶️", callback_data=f"adm_premium_users_page_{page+1}", style="primary"))
    if nav:
        rows.append(nav)
    rows.append([InlineKeyboardButton("🔙 Uꜱᴇʀꜱ", callback_data="adm_users_menu", style="primary")])
    await q.edit_message_text(
        f"💎 <b>Pʀᴇᴍɪᴜᴍ Uꜱᴇʀꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>{len(premium_items)}</b> <b>Oɴ A Pᴀɪᴅ Pʟᴀɴ  |  Pᴀɢᴇ</b> <b>{page+1}</b><b>/</b><b>{total_pages}</b><b>:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_banned_users(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    page = 0
    if q.data.startswith("adm_banned_users_page_"):
        try:
            page = int(q.data.split("adm_banned_users_page_", 1)[1])
        except ValueError:
            page = 0
    ban_ids = [str(b) for b in _load().get("bans", [])]
    if not ban_ids:
        await q.edit_message_text(
            "🚫 <b>Nᴏ Bᴀɴɴᴇᴅ Uꜱᴇʀꜱ.</b>",
            reply_markup=kb_back("adm_users_menu"), parse_mode=ParseMode.HTML,
        )
        return
    PAGE_SIZE = 20
    total_pages = max(1, (len(ban_ids) + PAGE_SIZE - 1) // PAGE_SIZE)
    page = max(0, min(page, total_pages - 1))
    slice_ = ban_ids[page * PAGE_SIZE:(page + 1) * PAGE_SIZE]
    rows = []
    for uid in slice_:
        u = get_user(int(uid)) if uid.isdigit() else None
        label = h(user_display(uid, u)) if u else f"User ({uid})"
        rows.append([InlineKeyboardButton(f"🚫 {label} [{uid}]", callback_data=f"adm_user_{uid}", style="danger")])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton("◀️ Pʀᴇᴠ", callback_data=f"adm_banned_users_page_{page-1}", style="primary"))
    if page < total_pages - 1:
        nav.append(InlineKeyboardButton("Nᴇxᴛ ▶️", callback_data=f"adm_banned_users_page_{page+1}", style="primary"))
    if nav:
        rows.append(nav)
    rows.append([InlineKeyboardButton("🔙 Uꜱᴇʀꜱ", callback_data="adm_users_menu", style="primary")])
    await q.edit_message_text(
        f"🚫 <b>Bᴀɴɴᴇᴅ Uꜱᴇʀꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>{len(ban_ids)}</b> <b>Bᴀɴɴᴇᴅ  |  Pᴀɢᴇ</b> <b>{page+1}</b><b>/</b><b>{total_pages}</b><b>:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_find_user_id(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_find_user_id")
    await q.edit_message_text(
        "🔍 <b>Fɪɴᴅ Uꜱᴇʀ Bʏ ID</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴇɴᴅ Tʜᴇ Tᴇʟᴇɢʀᴀᴍ Uꜱᴇʀ ID</b> <b>Yᴏᴜ Wᴀɴᴛ Tᴏ Lᴏᴏᴋ Uᴘ:</b>\n"
        "<b>Exᴀᴍᴘʟᴇ: <code>123456789</code></b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def _render_adm_user_det(q, uid_s: str):
    u = get_user(int(uid_s))
    if not u:
        await q.edit_message_text("❌ Uꜱᴇʀ Nᴏᴛ Fᴏᴜɴᴅ.", reply_markup=kb_back("adm_users"))
        return
    banned = is_banned(int(uid_s))
    p = u.get("plan","free")
    if p not in PLANS:
        p = "free"
    pl = PLANS[p]
    override = u.get("approval_override")
    approval_status = "Enabled (override)" if override is True else ("Disabled (override)" if override is False else "Default")
    custom_ram = u.get("custom_ram_mb")
    if custom_ram is not None:
        ram_lim_str = ("Uɴʟɪᴍɪᴛᴇᴅ ♾️" if custom_ram == UNLIMITED_SENTINEL else f"{custom_ram} <b>MB</b>") + " <b>(Cᴜꜱᴛᴏᴍ)</b>"
    else:
        ram_lim_str = ("Uɴʟɪᴍɪᴛᴇᴅ ♾️" if pl.get("ram_mb", 0) == UNLIMITED_SENTINEL else f"{pl.get('ram_mb', 0)} <b>MB</b>") + " <b>(Pʟᴀɴ Dᴇꜰᴀᴜʟᴛ)</b>"
    text = (
        f"👤 <b>Uꜱᴇʀ Pʀᴏꜰɪʟᴇ</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"👤 <b>Nᴀᴍᴇ:</b>     {h(user_display(uid_s, u))}\n"
        f"🆔 <b>ID:</b>       <code>{uid_s}</code>\n"
        f"👤 <b>Uꜱᴇʀɴᴀᴍᴇ:</b> <b>@</b>{h(u.get('username') or 'N/A')}\n"
        f"{pl['emoji']} <b>Pʟᴀɴ:</b>     <b>{pl['name']}</b>\n"
        f"📅 <b>Exᴘɪʀʏ:</b>   {fmt_expiry(u.get('expiry'))}\n"
        f"📁 <b>Fɪʟᴇꜱ:</b>    <b>{len(u.get('bots',[]))}</b>\n"
        f"🧠 <b>RAM Lɪᴍɪᴛ:</b> <b>{ram_lim_str}</b>\n"
        f"🛡 <b>Aᴘᴘʀᴏᴠᴀʟ:</b> <b>{approval_status}</b>\n"
        f"🚫 <b>Bᴀɴɴᴇᴅ:</b>   {'<b>Yes</b>' if banned else 'No'}"
    )
    ban_btn = (
        InlineKeyboardButton("✅ Uɴʙᴀɴ", callback_data=f"adm_unban_id_{uid_s}", style="success")
        if banned else
        InlineKeyboardButton("🚫 Bᴀɴ",   callback_data=f"adm_ban_id_{uid_s}", style="danger")
    )
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("📂 Vɪᴇᴡ Fɪʟᴇꜱ", callback_data=f"adm_ufiles_{uid_s}", style="primary"),
         InlineKeyboardButton("🎁 Gɪᴠᴇ Sᴜʙ",   callback_data=f"adm_givesub_{uid_s}", style="success")],
        [InlineKeyboardButton("✅ Eɴᴀʙʟᴇ Aᴘᴘʀᴏᴠᴀʟ",  callback_data=f"adm_set_approval_{uid_s}_on", style="success"),
         InlineKeyboardButton("❌ Dɪꜱᴀʙʟᴇ Aᴘᴘʀᴏᴠᴀʟ", callback_data=f"adm_set_approval_{uid_s}_off", style="primary")],
        [ban_btn,
         InlineKeyboardButton("🧠 Aᴅᴅ Cᴜꜱᴛᴏᴍ RAM", callback_data=f"adm_customram_set_{uid_s}", style="primary")],
        [InlineKeyboardButton("♻️ Rᴇᴠᴏᴋᴇ Cᴜꜱᴛᴏᴍ RAM", callback_data=f"adm_customram_revoke_{uid_s}", style="danger")],
        [InlineKeyboardButton("🔙 Uꜱᴇʀꜱ", callback_data="adm_users_menu", style="primary")],
    ])
    await q.edit_message_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)

async def cb_adm_user_det(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    uid_s = q.data.split("adm_user_",1)[1]
    await _render_adm_user_det(q, uid_s)

async def cb_adm_set_approval(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    rest = q.data.split("adm_set_approval_",1)[1]
    uid_s, flag = rest.rsplit("_",1)
    value = True if flag == "on" else False
    upd_user(int(uid_s), {"approval_override": value})
    status_word = "Enabled" if value else "Disabled"
    await q.edit_message_text(
        f"✅ <b>Aᴘᴘʀᴏᴠᴀʟ {status_word} Fᴏʀ Uꜱᴇʀ</b>\n\n"
        f"<code>{uid_s}</code> <b>— Aᴘᴘʀᴏᴠᴀʟ Iꜱ Nᴏᴡ</b> <b>{status_word.lower()}</b> <b>(Oᴠᴇʀʀɪᴅᴇ).</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🔙 Uꜱᴇʀ Pʀᴏꜰɪʟᴇ", callback_data=f"adm_user_{uid_s}", style="primary"),
             InlineKeyboardButton("👥 Aʟʟ Uꜱᴇʀꜱ",    callback_data="adm_users", style="primary")],
        ]), parse_mode=ParseMode.HTML,
    )


async def cb_adm_approval_toggle(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    current = get_setting("approval_required_all", True)
    await q.edit_message_text(
        f"✅ <b>Aᴅᴍɪɴ Aᴘᴘʀᴏᴠᴀʟ Tᴏɢɢʟᴇ</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Cᴜʀʀᴇɴᴛ Sᴛᴀᴛᴜꜱ:</b> {'🔒 <b>Enabled</b> (all free users need approval)' if current else '🔓 <b>Disabled</b> (no approval needed)'}\n\n"
        f"<b>Yᴏᴜ Cᴀɴ Aʟꜱᴏ Sᴇᴛ Pᴇʀ-ᴜꜱᴇʀ Oᴠᴇʀʀɪᴅᴇꜱ Fʀᴏᴍ Eᴀᴄʜ Uꜱᴇʀ'ꜱ Pʀᴏꜰɪʟᴇ.</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🔒 Eɴᴀʙʟᴇ (Aʟʟ Nᴇᴇᴅ Aᴘᴘʀᴏᴠᴀʟ)",  callback_data="adm_approval_set_on", style="success"),
             InlineKeyboardButton("🔓 Dɪꜱᴀʙʟᴇ (Nᴏ Aᴘᴘʀᴏᴠᴀʟ)",       callback_data="adm_approval_set_off", style="primary")],
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")],
        ]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_approval_set(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    flag = q.data.split("adm_approval_set_",1)[1]
    value = flag == "on"
    upd_settings({"approval_required_all": value})
    word = "Enabled" if value else "Disabled"
    await q.edit_message_text(
        f"✅ <b>Aᴘᴘʀᴏᴠᴀʟ {word} Fᴏʀ Aʟʟ</b>\n\n"
        f"<b>Aᴅᴍɪɴ Aᴘᴘʀᴏᴠᴀʟ Iꜱ Nᴏᴡ <b>{'required' if value else 'not required'}</b> Fᴏʀ Aʟʟ Uꜱᴇʀꜱ Bʏ Dᴇꜰᴀᴜʟᴛ.</b>",
        reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
    )


async def cb_adm_force_join(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    fj = get_setting("force_join", False)
    # Always show hardcoded channels first
    ch_list = "\n  <b>── Hᴀʀᴅᴄᴏᴅᴇᴅ (Aʟᴡᴀʏꜱ Oɴ) ──</b>"
    for ch in HARDCODED_FJ_CHANNELS:
        ch_list += f"\n  <b>•</b> <b>{h(ch.get('title',''))}</b> → {h(ch.get('username',''))} <b>—</b> <a href=\"{h(ch.get('link',''))}\">link</a>"
    # Admin-added channels
    db_channels = get_setting("force_join_channels", [])
    if not isinstance(db_channels, list):
        db_channels = []
    if db_channels:
        ch_list += "\n\n  <b>── Aᴅᴍɪɴ-Aᴅᴅᴇᴅ ──</b>"
        for i, ch in enumerate(db_channels):
            title = ch.get("title", ch.get("username", f"Channel {i+1}"))
            ch_list += f"\n  {i+1}<b>.</b> <b>{h(title)}</b> → {h(ch.get('username',''))} <b>—</b> <a href=\"{h(ch.get('link',''))}\">link</a>"
    else:
        ch_list += "\n\n  <b>Nᴏ Aᴅᴍɪɴ-ᴀᴅᴅᴇᴅ Cʜᴀɴɴᴇʟꜱ.</b>"
    await q.edit_message_text(
        f"🔒 <b>Fᴏʀᴄᴇ Jᴏɪɴ Sᴇᴛᴛɪɴɢꜱ</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Sᴛᴀᴛᴜꜱ:</b> {'🟢 <b>Enabled</b>' if fj else '🔴 <b>Disabled</b>'}\n\n"
        f"<b>Cʜᴀɴɴᴇʟꜱ:</b>\n{ch_list}\n\n"
        f"<b>Wʜᴇɴ Eɴᴀʙʟᴇᴅ, Uꜱᴇʀꜱ Mᴜꜱᴛ Jᴏɪɴ ALL Cʜᴀɴɴᴇʟꜱ Tᴏ Uꜱᴇ Tʜᴇ Bᴏᴛ.\n"
        f"Hᴀʀᴅᴄᴏᴅᴇᴅ Cʜᴀɴɴᴇʟꜱ Aʀᴇ Aʟᴡᴀʏꜱ Eɴꜰᴏʀᴄᴇᴅ Wʜᴇɴ Fᴏʀᴄᴇ Jᴏɪɴ Iꜱ ON.</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Eɴᴀʙʟᴇ",       callback_data="adm_fj_on", style="success"),
             InlineKeyboardButton("❌ Dɪꜱᴀʙʟᴇ",      callback_data="adm_fj_off", style="primary")],
            [InlineKeyboardButton("➕ Aᴅᴅ Cʜᴀɴɴᴇʟ",  callback_data="adm_fj_add_channel", style="success"),
             InlineKeyboardButton("🗑️ Rᴇᴍᴏᴠᴇ Cʜᴀɴɴᴇʟ", callback_data="adm_fj_remove_channel", style="danger")],
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")],
        ]),
        parse_mode=ParseMode.HTML,
        disable_web_page_preview=True,
    )

async def cb_adm_fj_toggle(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    flag = q.data == "adm_fj_on"
    upd_settings({"force_join": flag})
    word = "Enabled" if flag else "Disabled"
    await q.edit_message_text(
        f"✅ <b>Fᴏʀᴄᴇ Jᴏɪɴ {word}</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Fᴏʀᴄᴇ Jᴏɪɴ", callback_data="adm_force_join", style="success")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_fj_add_channel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_fj_add_channel_title")
    await q.edit_message_text(
        "➕ <b>Aᴅᴅ Fᴏʀᴄᴇ Jᴏɪɴ Cʜᴀɴɴᴇʟ — Sᴛᴇᴘ 1/2</b>\n\n"
        "<b>Sᴇɴᴅ Tʜᴇ Bᴜᴛᴛᴏɴ Tɪᴛʟᴇ</b> <b>Tʜᴀᴛ Uꜱᴇʀꜱ Wɪʟʟ Sᴇᴇ:</b>\n\n"
        "<b>Exᴀᴍᴘʟᴇ: <code>Updates Channel</code> Oʀ <code>Bots Hub</code></b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_force_join", style="success")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_fj_remove_channel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    db_channels = get_setting("force_join_channels", [])
    if not isinstance(db_channels, list):
        db_channels = []
    if not db_channels:
        await q.answer("Nᴏ Aᴅᴍɪɴ-ᴀᴅᴅᴇᴅ Cʜᴀɴɴᴇʟꜱ Tᴏ Rᴇᴍᴏᴠᴇ. Hᴀʀᴅᴄᴏᴅᴇᴅ Cʜᴀɴɴᴇʟꜱ Cᴀɴɴᴏᴛ Bᴇ Rᴇᴍᴏᴠᴇᴅ.", show_alert=True)
        return
    rows = []
    for i, ch in enumerate(db_channels):
        title = ch.get("title", ch.get("username", f"Channel {i+1}"))
        rows.append([InlineKeyboardButton(
            f"🗑️ {title} ({ch.get('username', '')})",
            callback_data=f"adm_fj_del_{i}"
        , style="danger")])
    rows.append([InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_force_join", style="success")])
    await q.edit_message_text(
        "🗑️ <b>Rᴇᴍᴏᴠᴇ Aᴅᴍɪɴ-Aᴅᴅᴇᴅ Fᴏʀᴄᴇ Jᴏɪɴ Cʜᴀɴɴᴇʟ</b>\n\n"
        "<b>Nᴏᴛᴇ: Hᴀʀᴅᴄᴏᴅᴇᴅ Cʜᴀɴɴᴇʟꜱ Cᴀɴɴᴏᴛ Bᴇ Rᴇᴍᴏᴠᴇᴅ Hᴇʀᴇ.</b>\n\n"
        "<b>Sᴇʟᴇᴄᴛ Cʜᴀɴɴᴇʟ Tᴏ Rᴇᴍᴏᴠᴇ:</b>",
        reply_markup=InlineKeyboardMarkup(rows),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_fj_del(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    idx = int(q.data.split("adm_fj_del_",1)[1])
    remove_force_join_channel(idx)
    await q.edit_message_text(
        "✅ <b>Cʜᴀɴɴᴇʟ Rᴇᴍᴏᴠᴇᴅ Fʀᴏᴍ Fᴏʀᴄᴇ Jᴏɪɴ Lɪꜱᴛ.</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Fᴏʀᴄᴇ Jᴏɪɴ", callback_data="adm_force_join", style="success")]]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_ban(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_ban")
    await q.edit_message_text(
        "🚫 <b>Bᴀɴ Uꜱᴇʀ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\nSᴇɴᴅ Tʜᴇ</b> <b>Uꜱᴇʀ ID</b> <b>Tᴏ Bᴀɴ:</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_unban(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_unban")
    await q.edit_message_text(
        "✅ <b>Uɴʙᴀɴ Uꜱᴇʀ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\nSᴇɴᴅ Tʜᴇ</b> <b>Uꜱᴇʀ ID</b> <b>Tᴏ Uɴʙᴀɴ:</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_ban_id(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    uid_s = q.data.split("adm_ban_id_",1)[1]
    ban_user(int(uid_s))
    try:
        await ctx.bot.send_message(
            chat_id=int(uid_s),
            text=(
                "<b>🚫 Aᴄᴄᴇꜱꜱ Rᴇᴠᴏᴋᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                "<b>Yᴏᴜ Hᴀᴠᴇ Bᴇᴇɴ Bᴀɴɴᴇᴅ Fʀᴏᴍ Tʜɪꜱ Bᴏᴛ.</b>\n\n"
                "<b>Aʟʟ Aᴄᴛɪᴏɴꜱ Aʀᴇ Nᴏᴡ Bʟᴏᴄᴋᴇᴅ. Cᴏɴᴛᴀᴄᴛ Tʜᴇ Oᴡɴᴇʀ Iꜰ Yᴏᴜ Bᴇʟɪᴇᴠᴇ Tʜɪꜱ Iꜱ A Mɪꜱᴛᴀᴋᴇ.</b>"
            ),
            parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass
    _bu = get_user(int(uid_s))
    _uname = f"@{h(_bu['username'])}" if _bu and _bu.get("username") else (h(_bu.get("first_name","")) if _bu else f"uid:{uid_s}")
    await q.edit_message_text(
        (
            "<b>🚫 Uꜱᴇʀ Bᴀɴɴᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"<b>👤 Uꜱᴇʀ:     {_uname}</b>\n"
            f"<b>🆔 Uꜱᴇʀ ID:  {uid_s}</b>\n"
            "<b>📊 Sᴛᴀᴛᴜꜱ:   Bᴀɴɴᴇᴅ</b>\n\n"
            "<b>Tʜᴇʏ'ᴠᴇ Bᴇᴇɴ Nᴏᴛɪꜰɪᴇᴅ Aɴᴅ Bʟᴏᴄᴋᴇᴅ Fʀᴏᴍ Aʟʟ Aᴄᴛɪᴏɴꜱ.</b>"
        ),
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🔙 Uꜱᴇʀ Pʀᴏꜰɪʟᴇ", callback_data=f"adm_user_{uid_s}", style="primary"),
             InlineKeyboardButton("👥 Aʟʟ Uꜱᴇʀꜱ",    callback_data="adm_users", style="primary")],
        ]), parse_mode=ParseMode.HTML,
    )

async def cb_adm_unban_id(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    uid_s = q.data.split("adm_unban_id_",1)[1]
    unban_user(int(uid_s))
    try:
        await ctx.bot.send_message(
            chat_id=int(uid_s),
            text=(
                "<b>✅ Aᴄᴄᴇꜱꜱ Rᴇꜱᴛᴏʀᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                "<b>Yᴏᴜ Hᴀᴠᴇ Bᴇᴇɴ Uɴʙᴀɴɴᴇᴅ Fʀᴏᴍ Tʜɪꜱ Bᴏᴛ.</b>\n\n"
                "<b>Wᴇʟᴄᴏᴍᴇ Bᴀᴄᴋ — Yᴏᴜ Cᴀɴ Uꜱᴇ Tʜᴇ Bᴏᴛ Aɢᴀɪɴ.</b>"
            ),
            parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass
    _bu = get_user(int(uid_s))
    _uname = f"@{h(_bu['username'])}" if _bu and _bu.get("username") else (h(_bu.get("first_name","")) if _bu else f"uid:{uid_s}")
    await q.edit_message_text(
        (
            "<b>✅ Uꜱᴇʀ Uɴʙᴀɴɴᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"<b>👤 Uꜱᴇʀ:     {_uname}</b>\n"
            f"<b>🆔 Uꜱᴇʀ ID:  {uid_s}</b>\n"
            "<b>📊 Sᴛᴀᴛᴜꜱ:   Aᴄᴛɪᴠᴇ</b>\n\n"
            "<b>Aᴄᴄᴇꜱꜱ Hᴀꜱ Bᴇᴇɴ Rᴇꜱᴛᴏʀᴇᴅ.</b>"
        ),
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🔙 Uꜱᴇʀ Pʀᴏꜰɪʟᴇ", callback_data=f"adm_user_{uid_s}", style="primary"),
             InlineKeyboardButton("👥 Aʟʟ Uꜱᴇʀꜱ",    callback_data="adm_users", style="primary")],
        ]), parse_mode=ParseMode.HTML,
    )


async def cb_adm_broadcast(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_broadcast")
    await q.edit_message_text(
        "📢 <b>Bʀᴏᴀᴅᴄᴀꜱᴛ Mᴇꜱꜱᴀɢᴇ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴇɴᴅ Yᴏᴜʀ Mᴇꜱꜱᴀɢᴇ Nᴏᴡ. 😶‍🌫️</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_bc_cancel(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer("Bʀᴏᴀᴅᴄᴀꜱᴛ Cᴀɴᴄᴇʟʟᴇᴅ.")
    clr_st(ctx)
    await q.edit_message_text(
        "❌ <b>Bʀᴏᴀᴅᴄᴀꜱᴛ Cᴀɴᴄᴇʟʟᴇᴅ.</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
        parse_mode=ParseMode.HTML,
    )

async def _do_broadcast(bot, src_chat: int, src_mid: int, src_preview: str, pm) -> None:
    """Background task: sends the broadcast to HOSTING BOT users only.

    Reads all_users() = d["users"] — people who /start'd this hosting bot.
    hosted_bot_users (end-users of each hosted bot) are NOT in this list and
    are NEVER included here.  Use Bot Broadcast (adm_bot_broadcast) for those.
    Bot owners of hosted bots are excluded from recipients.
    """
    bans = set(str(b) for b in _load().get("bans", []))
    # Collect IDs of hosted bot owners to exclude them
    bot_owner_ids = {str(b["user_id"]) for b in all_bots().values() if b.get("user_id")}
    recipients = []
    seen: set = set()
    # all_users() → d["users"] → HOSTING BOT users only
    for u_str in all_users().keys():
        try:
            u_int = int(u_str)
        except (TypeError, ValueError):
            continue
        if str(u_int) in bans or u_int in seen or str(u_int) in bot_owner_ids:
            continue
        seen.add(u_int)
        recipients.append(u_int)
    total = len(recipients)
    if not total:
        try:
            await pm.edit_text("⚠️ <b>Nᴏ Rᴇᴄɪᴘɪᴇɴᴛꜱ.</b>",
                               reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
        except Exception:
            pass
        return
    try:
        await pm.edit_text(
            f"📡 <b>Bʀᴏᴀᴅᴄᴀꜱᴛɪɴɢ…</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"👥 <b>Rᴇᴄɪᴘɪᴇɴᴛꜱ:</b> <b>{total}</b>\n📨 <b>Sᴇɴᴛ:</b> <b>0</b>",
            parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass
    sent = failed = blocked = 0
    sent_map: dict = {}
    failed_map: dict = {}
    last_progress = 0
    for idx, u_id in enumerate(recipients, 1):
        try:
            mid_obj = await bot.copy_message(chat_id=u_id, from_chat_id=src_chat, message_id=src_mid)
            sent_map[str(u_id)] = mid_obj.message_id
            sent += 1
        except Forbidden:
            blocked += 1
            failed += 1
            failed_map[str(u_id)] = "blocked"
        except RetryAfter as e:
            try:
                await asyncio.sleep(getattr(e, "retry_after", 2) + 0.5)
                mid_obj = await bot.copy_message(chat_id=u_id, from_chat_id=src_chat, message_id=src_mid)
                sent_map[str(u_id)] = mid_obj.message_id
                sent += 1
            except Exception as retry_err:
                failed += 1
                failed_map[str(u_id)] = str(retry_err)[:60]
        except Exception as exc:
            failed += 1
            failed_map[str(u_id)] = str(exc)[:60]
        await asyncio.sleep(0.04)
        if idx - last_progress >= 25 or idx == total:
            last_progress = idx
            try:
                await pm.edit_text(
                    f"📡 <b>Bʀᴏᴀᴅᴄᴀꜱᴛɪɴɢ…</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"👥 <b>Rᴇᴄɪᴘɪᴇɴᴛꜱ:</b> <b>{total}</b>\n"
                    f"📈 <b>Pʀᴏɢʀᴇꜱꜱ:</b> <b>{idx}/{total}</b>\n"
                    f"📨 <b>Sᴇɴᴛ:</b> <b>{sent}</b>  ❌ <b>Fᴀɪʟᴇᴅ:</b> <b>{failed}</b>",
                    parse_mode=ParseMode.HTML,
                )
            except Exception:
                pass
    broadcast_id = str(uuid.uuid4())[:8]
    try:
        save_broadcast(broadcast_id, src_preview, sent_map, failed_map if failed_map else None)
    except Exception:
        pass
    finish_kb_rows = [[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]
    if failed_map:
        finish_kb_rows.insert(0, [InlineKeyboardButton(
            f"📋 Fᴀɪʟᴇᴅ Lɪꜱᴛ ({len(failed_map)})", callback_data=f"adm_failed_bc_{broadcast_id}"
        , style="primary")])
    try:
        await pm.edit_text(
            f"📢 <b>Bʀᴏᴀᴅᴄᴀꜱᴛ Cᴏᴍᴘʟᴇᴛᴇ!</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"👥 <b>Rᴇᴄɪᴘɪᴇɴᴛꜱ:</b> <b>{total}</b>\n"
            f"✅ <b>Sᴇɴᴛ:</b>    <b>{sent}</b>\n"
            f"❌ <b>Fᴀɪʟᴇᴅ:</b>  <b>{failed}</b>\n"
            f"🚫 <b>Bʟᴏᴄᴋᴇᴅ:</b> <b>{blocked}</b>\n"
            f"🆔 <b>Bʀᴏᴀᴅᴄᴀꜱᴛ ID:</b> <code>{broadcast_id}</code>",
            reply_markup=InlineKeyboardMarkup(finish_kb_rows),
            parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass
    if failed_map:
        try:
            txt_lines = [
                f"Failed Broadcast Report",
                f"Broadcast ID : {broadcast_id}",
                f"Generated    : {_now_ist():%Y-%m-%d %H:%M:%S IST}",
                f"Total Failed : {len(failed_map)}",
                "=" * 60,
                "",
            ]
            for uid_s, reason in failed_map.items():
                txt_lines.append(uid_s)
            txt_content = "\n".join(txt_lines) + "\n"
            txt_bytes   = txt_content.encode("utf-8")
            await pm._bot.send_document(
                chat_id=OWNER_ID,
                document=BytesIO(txt_bytes),
                filename="applications.txt",
                caption=(
                    f"📋 <b>Fᴀɪʟᴇᴅ Bʀᴏᴀᴅᴄᴀꜱᴛ Rᴇᴄɪᴘɪᴇɴᴛꜱ</b>\n"
                    f"🆔 <code>{broadcast_id}</code>\n"
                    f"❌ <b>{len(failed_map)}</b> <b>Fᴀɪʟᴇᴅ Uꜱᴇʀ IDꜱ</b>"
                ),
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass


async def cb_adm_bc_send(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer("Sᴇɴᴅɪɴɢ…")
    if update.effective_user.id != OWNER_ID:
        return
    if get_st(ctx) != "adm_broadcast_confirm":
        clr_st(ctx)
        await q.edit_message_text("⚠️ <b>Sᴇꜱꜱɪᴏɴ Exᴘɪʀᴇᴅ.</b>",
                                   reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
        return
    src_chat    = ctx.user_data.get("bc_from_chat")
    src_mid     = ctx.user_data.get("bc_msg_id")
    src_preview = ctx.user_data.get("bc_preview", "[broadcast]")
    clr_st(ctx)
    if not src_chat or not src_mid:
        await q.edit_message_text("❌ <b>Sᴏᴜʀᴄᴇ Mᴇꜱꜱᴀɢᴇ Mɪꜱꜱɪɴɢ.</b>",
                                   reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
        return
    # Show "starting" immediately, then hand off to background task so this
    # handler returns and the admin can keep using the bot while broadcasting.
    pm = await q.edit_message_text(
        "📡 <b>Bʀᴏᴀᴅᴄᴀꜱᴛɪɴɢ…</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Rᴜɴɴɪɴɢ Iɴ Bᴀᴄᴋɢʀᴏᴜɴᴅ — Yᴏᴜ Cᴀɴ Sᴛɪʟʟ Uꜱᴇ Tʜᴇ Bᴏᴛ.</b>",
        parse_mode=ParseMode.HTML,
    )
    asyncio.create_task(
        _do_broadcast(ctx.bot, src_chat, src_mid, src_preview, pm)
    )


async def cb_adm_bot_broadcast(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    """Broadcast via hosted bot tokens to HOSTED BOT END-USERS only.

    Recipients = people who chatted with each hosted bot (stored in HOSTED_BOT_USERS_DIR).
    Hosting-bot owners / bot-uploaders in d["users"] are NOT included unless they
    also interacted with the hosted bot themselves.
    Use 📢 Broadcast (adm_broadcast) to reach hosting-bot users instead.
    """
    q = update.callback_query
    await q.answer()
    bots_list = _bb_pickable_bots()
    if not bots_list:
        await q.edit_message_text(
            "❌ <b>Nᴏ Hᴏꜱᴛᴇᴅ Bᴏᴛꜱ Wɪᴛʜ Rᴇᴀᴅᴀʙʟᴇ Tᴏᴋᴇɴꜱ Fᴏᴜɴᴅ.</b>\n\n"
            "<b>Sᴛᴀʀᴛ A Bᴏᴛ Tʜᴀᴛ Hᴀꜱ A Tᴏᴋᴇɴ Iɴ Iᴛꜱ Fɪʟᴇ Fɪʀꜱᴛ.</b>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for entry in bots_list[:15]:
        label = f"@{entry['username']}" if entry['username'] else entry.get('name','bot')
        rows.append([InlineKeyboardButton(f"🤖 {h(label)}", callback_data=f"adm_bb_pick_{entry['bid']}", style="primary")])
    rows.append([InlineKeyboardButton("📡 Aʟʟ Bᴏᴛꜱ", callback_data="adm_bb_pick_all", style="primary")])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")])
    await q.edit_message_text(
        "📡 <b>Bᴏᴛ Bʀᴏᴀᴅᴄᴀꜱᴛ — Hᴏꜱᴛᴇᴅ Bᴏᴛ Uꜱᴇʀꜱ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴇʟᴇᴄᴛ Wʜɪᴄʜ Hᴏꜱᴛᴇᴅ Bᴏᴛ(ꜱ) Tᴏ Bʀᴏᴀᴅᴄᴀꜱᴛ Tʜʀᴏᴜɢʜ:</b>\n\n"
        "<b>ℹ️ Tʜᴇ Mᴇꜱꜱᴀɢᴇ Iꜱ Sᴇɴᴛ Vɪᴀ Tʜᴇ Hᴏꜱᴛᴇᴅ Bᴏᴛ'ꜱ Oᴡɴ Tᴏᴋᴇɴ.\n"
        "Oɴʟʏ Uꜱᴇʀꜱ Wʜᴏ Cʜᴀᴛᴛᴇᴅ Wɪᴛʜ Tʜᴀᴛ Hᴏꜱᴛᴇᴅ Bᴏᴛ Rᴇᴄᴇɪᴠᴇ Iᴛ.\n"
        "Hᴏꜱᴛɪɴɢ-ʙᴏᴛ Oᴡɴᴇʀꜱ / Uᴘʟᴏᴀᴅᴇʀꜱ Aʀᴇ NOT Iɴᴄʟᴜᴅᴇᴅ Uɴʟᴇꜱꜱ Tʜᴇʏ\n"
        "Aʟꜱᴏ Iɴᴛᴇʀᴀᴄᴛᴇᴅ Wɪᴛʜ Tʜᴇ Hᴏꜱᴛᴇᴅ Bᴏᴛ Dɪʀᴇᴄᴛʟʏ.\n\n"
        "Uꜱᴇ 📢 Bʀᴏᴀᴅᴄᴀꜱᴛ Tᴏ Rᴇᴀᴄʜ Hᴏꜱᴛɪɴɢ-ʙᴏᴛ Uꜱᴇʀꜱ Iɴꜱᴛᴇᴀᴅ.</b>",
        reply_markup=InlineKeyboardMarkup(rows),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_bb_pick(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    rest = q.data.split("adm_bb_pick_",1)[1]
    if rest == "all":
        set_st(ctx, "adm_bb_msg", bb_target="all", bb_bid="")
        desc = "all hosted bots"
    else:
        b = get_bot(rest)
        if not b:
            await q.answer("❌ Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.", show_alert=True)
            return
        set_st(ctx, "adm_bb_msg", bb_target="one", bb_bid=rest)
        desc = f"<code>{h(b.get('file_name',''))}</code>"
    await q.edit_message_text(
        f"📡 <b>Bᴏᴛ Bʀᴏᴀᴅᴄᴀꜱᴛ — {desc}</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Sᴇɴᴅ Tʜᴇ Mᴇꜱꜱᴀɢᴇ Tᴏ Bʀᴏᴀᴅᴄᴀꜱᴛ.</b>\n\n"
        f"<b>Sᴜᴘᴘᴏʀᴛᴇᴅ: Tᴇxᴛ (Wɪᴛʜ Pʀᴇᴍɪᴜᴍ Eᴍᴏᴊɪ 💎), Sᴛɪᴄᴋᴇʀꜱ, GIFs/animations,\n"
        f"Pʜᴏᴛᴏꜱ, Vɪᴅᴇᴏꜱ, Vᴏɪᴄᴇ Mᴇꜱꜱᴀɢᴇꜱ, Aᴜᴅɪᴏ, Dᴏᴄᴜᴍᴇɴᴛꜱ.\n\n"
        f"Tʜᴇ Mᴇꜱꜱᴀɢᴇ Wɪʟʟ Bᴇ Sᴇɴᴛ Vɪᴀ Tʜᴇ Hᴏꜱᴛᴇᴅ Bᴏᴛ'ꜱ Tᴏᴋᴇɴ Tᴏ Aʟʟ Iᴛꜱ Kɴᴏᴡɴ Uꜱᴇʀꜱ.\n"
        f"Pʀᴇᴍɪᴜᴍ Eᴍᴏᴊɪ Aɴᴅ Aʟʟ Fᴏʀᴍᴀᴛᴛɪɴɢ Aʀᴇ Pʀᴇꜱᴇʀᴠᴇᴅ Aᴜᴛᴏᴍᴀᴛɪᴄᴀʟʟʏ.</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_del_broadcast(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    broadcasts = all_broadcasts()
    if not broadcasts:
        await q.edit_message_text(
            "🗑️ <b>Dᴇʟᴇᴛᴇ Bʀᴏᴀᴅᴄᴀꜱᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Nᴏ Bʀᴏᴀᴅᴄᴀꜱᴛꜱ Fᴏᴜɴᴅ.</b>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for bc in reversed(broadcasts):
        preview = bc.get("preview","")[:30]
        count   = len(bc.get("sent_map",{}))
        rows.append([InlineKeyboardButton(
            f"📢 [{bc['id']}] {bc.get('sent_at','')[:10]} — {preview}… ({count})",
            callback_data=f"adm_delbc_{bc['id']}", style="primary",
        )])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")])
    await q.edit_message_text(
        "🗑️ <b>Dᴇʟᴇᴛᴇ Bʀᴏᴀᴅᴄᴀꜱᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Sᴇʟᴇᴄᴛ A Bʀᴏᴀᴅᴄᴀꜱᴛ Tᴏ Dᴇʟᴇᴛᴇ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_delbc(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    broadcast_id = q.data.split("adm_delbc_",1)[1]
    bc = get_broadcast(broadcast_id)
    if not bc:
        await q.edit_message_text("❌ <b>Bʀᴏᴀᴅᴄᴀꜱᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_del_broadcast"), parse_mode=ParseMode.HTML)
        return
    sent_map = bc.get("sent_map",{})
    await q.edit_message_text(
        f"🗑️ <b>Cᴏɴꜰɪʀᴍ Dᴇʟᴇᴛᴇ Bʀᴏᴀᴅᴄᴀꜱᴛ?</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"🆔 <b>ID:</b> <code>{broadcast_id}</code>\n"
        f"👥 <b>Sᴇɴᴛ Tᴏ:</b> <b>{len(sent_map)}</b> <b>Uꜱᴇʀꜱ</b>\n\n"
        f"<b>Tʜɪꜱ Wɪʟʟ Dᴇʟᴇᴛᴇ Tʜᴇ Bʀᴏᴀᴅᴄᴀꜱᴛ Fʀᴏᴍ Aʟʟ Uꜱᴇʀꜱ' Cʜᴀᴛꜱ.</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Yᴇꜱ, Dᴇʟᴇᴛᴇ", callback_data=f"adm_delbc_confirm_{broadcast_id}", style="success"),
             InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ",       callback_data="adm_del_broadcast", style="danger")],
        ]), parse_mode=ParseMode.HTML,
    )

async def cb_adm_delbc_confirm(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    broadcast_id = q.data.split("adm_delbc_confirm_",1)[1]
    bc = get_broadcast(broadcast_id)
    if not bc:
        await q.edit_message_text("❌ <b>Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_del_broadcast"), parse_mode=ParseMode.HTML)
        return
    sent_map = bc.get("sent_map",{})
    pm = await q.edit_message_text(f"⏳ <b>Dᴇʟᴇᴛɪɴɢ Fʀᴏᴍ {len(sent_map)} Uꜱᴇʀꜱ…</b>", parse_mode=ParseMode.HTML)
    deleted = failed = 0
    for u_id_str, msg_id in sent_map.items():
        try:
            await ctx.bot.delete_message(chat_id=int(u_id_str), message_id=msg_id)
            deleted += 1
        except Exception:
            failed += 1
    del_broadcast_record(broadcast_id)
    await pm.edit_text(
        f"🗑️ <b>Bʀᴏᴀᴅᴄᴀꜱᴛ Dᴇʟᴇᴛᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"✅ <b>Dᴇʟᴇᴛᴇᴅ:</b> <b>{deleted}</b>\n❌ <b>Fᴀɪʟᴇᴅ:</b> <b>{failed}</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_failed_bc_list(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id != OWNER_ID:
        return
    broadcasts = all_broadcasts()
    if not broadcasts:
        await q.edit_message_text(
            "📋 <b>Fᴀɪʟᴇᴅ Bʀᴏᴀᴅᴄᴀꜱᴛ Lɪꜱᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Nᴏ Bʀᴏᴀᴅᴄᴀꜱᴛꜱ Fᴏᴜɴᴅ.</b>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for bc in reversed(broadcasts):
        failed_map = bc.get("failed_map", {})
        if not failed_map:
            continue
        preview = bc.get("preview", "")[:25]
        rows.append([InlineKeyboardButton(
            f"📋 [{bc['id']}] {bc.get('sent_at','')[:10]} — {preview}… ❌{len(failed_map)}",
            callback_data=f"adm_failed_bc_{bc['id']}", style="primary",
        )])
    if not rows:
        await q.edit_message_text(
            "📋 <b>Fᴀɪʟᴇᴅ Bʀᴏᴀᴅᴄᴀꜱᴛ Lɪꜱᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Nᴏ Bʀᴏᴀᴅᴄᴀꜱᴛꜱ Wɪᴛʜ Fᴀɪʟᴜʀᴇꜱ Fᴏᴜɴᴅ.</b>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )
        return
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")])
    await q.edit_message_text(
        "📋 <b>Fᴀɪʟᴇᴅ Bʀᴏᴀᴅᴄᴀꜱᴛ Lɪꜱᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴇʟᴇᴄᴛ A Bʀᴏᴀᴅᴄᴀꜱᴛ Tᴏ Sᴇᴇ Fᴀɪʟᴇᴅ IDꜱ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_failed_bc_detail(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id != OWNER_ID:
        return
    broadcast_id = q.data.split("adm_failed_bc_", 1)[1]
    bc = get_broadcast(broadcast_id)
    if not bc:
        await q.edit_message_text("❌ <b>Bʀᴏᴀᴅᴄᴀꜱᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>",
                                   reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
        return
    failed_map = bc.get("failed_map", {})
    if not failed_map:
        await q.edit_message_text(
            f"📋 <b>Fᴀɪʟᴇᴅ Lɪꜱᴛ</b> <b>—</b> <code>{broadcast_id}</code>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"<b>Nᴏ Fᴀɪʟᴇᴅ Rᴇᴄɪᴘɪᴇɴᴛꜱ Fᴏʀ Tʜɪꜱ Bʀᴏᴀᴅᴄᴀꜱᴛ.</b>",
            reply_markup=kb_back("adm_failed_bc_list"), parse_mode=ParseMode.HTML,
        )
        return
    lines = []
    for uid_s, reason in list(failed_map.items())[:50]:
        u = get_user(int(uid_s)) if uid_s.isdigit() else None
        name = ""
        uname = ""
        if u:
            name = u.get("first_name") or u.get("name") or ""
            uname = u.get("username") or ""
        tag = f"@{uname}" if uname else (f"({name})" if name else "")
        lines.append(f"<b>•</b> <code>{uid_s}</code> {h(tag)} <b>—</b> <b>{h(reason[:40])}</b>")
    extra = f"\n<b>…Aɴᴅ {len(failed_map)-50} Mᴏʀᴇ</b>" if len(failed_map) > 50 else ""
    await q.edit_message_text(
        f"📋 <b>Fᴀɪʟᴇᴅ Lɪꜱᴛ</b> <b>—</b> <code>{broadcast_id}</code>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"❌ <b>{len(failed_map)} Fᴀɪʟᴇᴅ Rᴇᴄɪᴘɪᴇɴᴛꜱ:</b>\n\n"
        + "\n".join(lines) + extra,
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("📥 Dᴏᴡɴʟᴏᴀᴅ Aꜱ .txt", callback_data=f"adm_failed_bc_txt_{broadcast_id}", style="primary")],
            [InlineKeyboardButton("🔙 Fᴀɪʟᴇᴅ BC Lɪꜱᴛ", callback_data="adm_failed_bc_list", style="primary")],
            [InlineKeyboardButton("🔙 Aᴅᴍɪɴ Pᴀɴᴇʟ",    callback_data="adm_panel", style="primary")],
        ]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_failed_bc_txt(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer("📥 Gᴇɴᴇʀᴀᴛɪɴɢ Fɪʟᴇ…")
    if update.effective_user.id != OWNER_ID:
        await q.answer("⛔ Oᴡɴᴇʀ Oɴʟʏ.", show_alert=True)
        return
    broadcast_id = q.data.split("adm_failed_bc_txt_", 1)[1]
    bc = get_broadcast(broadcast_id)
    if not bc:
        await q.answer("❌ Bʀᴏᴀᴅᴄᴀꜱᴛ Nᴏᴛ Fᴏᴜɴᴅ.", show_alert=True)
        return
    failed_map = bc.get("failed_map", {})
    if not failed_map:
        await q.answer("ℹ️ Nᴏ Fᴀɪʟᴇᴅ Rᴇᴄɪᴘɪᴇɴᴛꜱ Fᴏʀ Tʜɪꜱ Bʀᴏᴀᴅᴄᴀꜱᴛ.", show_alert=True)
        return
    try:
        lines_txt = [
            f"Failed Broadcast Report",
            f"Broadcast ID : {broadcast_id}",
            f"Generated    : {_now_ist():%Y-%m-%d %H:%M:%S IST}",
            f"Total Failed : {len(failed_map)}",
            "=" * 60,
            "",
        ]
        for uid_s, reason in failed_map.items():
            u = get_user(int(uid_s)) if uid_s.isdigit() else None
            name  = ""
            uname = ""
            if u:
                name  = u.get("first_name") or u.get("name") or ""
                uname = u.get("username") or ""
            tag = f"@{uname}" if uname else (f"({name})" if name else "no info")
            lines_txt.append(f"{uid_s:<15} {tag:<25} {reason}")
        txt_content = "\n".join(lines_txt) + "\n"
        txt_bytes   = txt_content.encode("utf-8")
        fname       = f"failed_bc_{broadcast_id[:12]}.txt"
        await ctx.bot.send_document(
            chat_id=update.effective_chat.id,
            document=BytesIO(txt_bytes),
            filename=fname,
            caption=(
                f"📋 <b>Fᴀɪʟᴇᴅ Bʀᴏᴀᴅᴄᴀꜱᴛ Rᴇᴄɪᴘɪᴇɴᴛꜱ</b>\n"
                f"🆔 <code>{broadcast_id}</code>\n"
                f"❌ <b>{len(failed_map)}</b> <b>Fᴀɪʟᴇᴅ Uꜱᴇʀꜱ</b>"
            ),
            parse_mode=ParseMode.HTML,
        )
    except Exception as e:
        await ctx.bot.send_message(
            chat_id=update.effective_chat.id,
            text=f"❌ <b>Fᴀɪʟᴇᴅ Tᴏ Gᴇɴᴇʀᴀᴛᴇ Fɪʟᴇ:</b> <code>{h(str(e))}</code>",
            parse_mode=ParseMode.HTML,
        )


async def cb_adm_delete_users(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    if update.effective_user.id != OWNER_ID:
        return
    set_st(ctx, "adm_delete_users")
    await q.edit_message_text(
        "🗑️ <b>Dᴇʟᴇᴛᴇ Oʟᴅ Uꜱᴇʀꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴇɴᴅ Tʜᴇ</b> <b>Uꜱᴇʀ ID(ꜱ)</b> <b>Tᴏ Dᴇʟᴇᴛᴇ Fʀᴏᴍ Tʜᴇ Dᴀᴛᴀʙᴀꜱᴇ.</b>\n\n"
        "<b>Sᴇᴘᴀʀᴀᴛᴇ Mᴜʟᴛɪᴘʟᴇ IDꜱ Wɪᴛʜ Sᴘᴀᴄᴇꜱ, Cᴏᴍᴍᴀꜱ, Oʀ Nᴇᴡʟɪɴᴇꜱ.\n"
        "Yᴏᴜ Cᴀɴ Aʟꜱᴏ Sᴇɴᴅ A <code>.txt</code> Fɪʟᴇ Wɪᴛʜ Oɴᴇ ID Pᴇʀ Lɪɴᴇ.</b>",
        reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
    )


async def cb_adm_del_custom_msg(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    msgs = all_custom_messages()
    if not msgs:
        await q.edit_message_text(
            "🗑️ <b>Dᴇʟᴇᴛᴇ Bᴏᴛ Mᴇꜱꜱᴀɢᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Nᴏ Tʀᴀᴄᴋᴇᴅ Mᴇꜱꜱᴀɢᴇꜱ Fᴏᴜɴᴅ.</b>\n\n"
            "<b>Yᴏᴜ Cᴀɴ Aʟꜱᴏ <b>Fᴏʀᴡᴀʀᴅ</b> A Bᴏᴛ Mᴇꜱꜱᴀɢᴇ Hᴇʀᴇ Tᴏ Sᴇᴀʀᴄʜ Aɴᴅ Dᴇʟᴇᴛᴇ Iᴛ.</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("📩 Fᴏʀᴡᴀʀᴅ Tᴏ Dᴇʟᴇᴛᴇ", callback_data="adm_del_msg_fwd_mode", style="danger")],
                [InlineKeyboardButton("🔙 Aᴅᴍɪɴ Pᴀɴᴇʟ",        callback_data="adm_panel", style="primary")],
            ]),
            parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for m in reversed(msgs):
        preview = m.get("preview","")[:30]
        count   = len(m.get("chat_map",{}))
        rows.append([InlineKeyboardButton(
            f"✉️ [{m['id']}] {m.get('sent_at','')[:10]} — {preview}… ({count})",
            callback_data=f"adm_delcm_{m['id']}", style="primary",
        )])
    rows.append([InlineKeyboardButton("📩 Fᴏʀᴡᴀʀᴅ Tᴏ Dᴇʟᴇᴛᴇ", callback_data="adm_del_msg_fwd_mode", style="danger")])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")])
    await q.edit_message_text(
        "🗑️ <b>Dᴇʟᴇᴛᴇ Bᴏᴛ Mᴇꜱꜱᴀɢᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴇʟᴇᴄᴛ A Mᴇꜱꜱᴀɢᴇ Tᴏ Dᴇʟᴇᴛᴇ Fʀᴏᴍ Aʟʟ Uꜱᴇʀꜱ, Oʀ Fᴏʀᴡᴀʀᴅ A Mᴇꜱꜱᴀɢᴇ Tᴏ Sᴇᴀʀᴄʜ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_del_msg_fwd_mode(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_del_msg_fwd")
    await q.edit_message_text(
        "📩 <b>Fᴏʀᴡᴀʀᴅ Bᴏᴛ Mᴇꜱꜱᴀɢᴇ Tᴏ Dᴇʟᴇᴛᴇ</b>\n"
        "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Fᴏʀᴡᴀʀᴅ Aɴʏ Mᴇꜱꜱᴀɢᴇ Tʜᴀᴛ Wᴀꜱ Sᴇɴᴛ Bʏ Tʜɪꜱ Bᴏᴛ.</b>\n\n"
        "<b>Tʜᴇ Bᴏᴛ Wɪʟʟ Sᴇᴀʀᴄʜ Aʟʟ Cʜᴀᴛꜱ Fᴏʀ Mᴀᴛᴄʜɪɴɢ Mᴇꜱꜱᴀɢᴇꜱ Aɴᴅ Dᴇʟᴇᴛᴇ Tʜᴇᴍ.</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_del_custom_msg", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_delcm(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    msg_id = q.data.split("adm_delcm_",1)[1]
    m = get_custom_message(msg_id)
    if not m:
        await q.edit_message_text("❌ <b>Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_del_custom_msg"), parse_mode=ParseMode.HTML)
        return
    chat_map = m.get("chat_map",{})
    await q.edit_message_text(
        f"🗑️ <b>Cᴏɴꜰɪʀᴍ Dᴇʟᴇᴛᴇ Mᴇꜱꜱᴀɢᴇ?</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"🆔 <b>ID:</b> <code>{msg_id}</code>\n"
        f"📝 <b>Pʀᴇᴠɪᴇᴡ:</b> {h(m.get('preview','')[:50])}\n"
        f"👥 <b>Sᴇɴᴛ Tᴏ:</b> <b>{len(chat_map)}</b> <b>Uꜱᴇʀꜱ</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Yᴇꜱ, Dᴇʟᴇᴛᴇ", callback_data=f"adm_delcm_confirm_{msg_id}", style="success"),
             InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ",       callback_data="adm_del_custom_msg", style="danger")],
        ]), parse_mode=ParseMode.HTML,
    )

async def cb_adm_delcm_confirm(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    msg_id = q.data.split("adm_delcm_confirm_",1)[1]
    record = None
    sent_map = {}
    for bc in all_broadcasts():
        if bc["id"] == msg_id:
            record = "broadcast"
            sent_map = bc.get("sent_map",{})
            break
    if not record:
        for cm in all_custom_messages():
            if cm["id"] == msg_id:
                record = "custom"
                sent_map = cm.get("chat_map",{})
                break
    if not record:
        await q.edit_message_text("❌ <b>Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_del_custom_msg"), parse_mode=ParseMode.HTML)
        return
    pm = await q.edit_message_text(f"⏳ <b>Dᴇʟᴇᴛɪɴɢ Fʀᴏᴍ {len(sent_map)} Cʜᴀᴛꜱ…</b>", parse_mode=ParseMode.HTML)
    deleted = failed = 0
    for u_id_str, mid in sent_map.items():
        try:
            await ctx.bot.delete_message(chat_id=int(u_id_str), message_id=mid)
            deleted += 1
        except Exception:
            failed += 1
    if record == "broadcast":
        del_broadcast_record(msg_id)
    else:
        del_custom_message_record(msg_id)
    await pm.edit_text(
        f"🗑️ <b>Mᴇꜱꜱᴀɢᴇ Dᴇʟᴇᴛᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"✅ <b>Dᴇʟᴇᴛᴇᴅ:</b> <b>{deleted}</b>\n❌ <b>Fᴀɪʟᴇᴅ:</b> <b>{failed}</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_force_del(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    fwd_msg_id = q.data.split("adm_force_del_",1)[1]
    try:
        fwd_int = int(fwd_msg_id)
    except (TypeError, ValueError):
        await q.edit_message_text("<b>❌ Iɴᴠᴀʟɪᴅ Mᴇꜱꜱᴀɢᴇ ID.</b>", reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
        return
    users_list = list(all_users().keys())
    pm = await q.edit_message_text(f"⏳ <b>Aᴛᴛᴇᴍᴘᴛɪɴɢ Tᴏ Dᴇʟᴇᴛᴇ Mᴇꜱꜱᴀɢᴇ {fwd_int} Fʀᴏᴍ {len(users_list)} Cʜᴀᴛꜱ…</b>", parse_mode=ParseMode.HTML)
    deleted = failed = 0
    for u_id_str in users_list:
        try:
            await ctx.bot.delete_message(chat_id=int(u_id_str), message_id=fwd_int)
            deleted += 1
        except Exception:
            failed += 1
    await pm.edit_text(
        f"🗑️ <b>Fᴏʀᴄᴇ Dᴇʟᴇᴛᴇ Cᴏᴍᴘʟᴇᴛᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"✅ <b>Dᴇʟᴇᴛᴇᴅ:</b> <b>{deleted}</b>\n❌ <b>Fᴀɪʟᴇᴅ:</b> <b>{failed}</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_create_code(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    await q.edit_message_text(
        "💎 <b>Cʀᴇᴀᴛᴇ Pʀᴇᴍɪᴜᴍ Cᴏᴅᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Sᴛᴇᴘ 1:</b> <b>Sᴇʟᴇᴄᴛ Pʟᴀɴ:</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🍼 Bᴀʙʏ",    callback_data="adm_cplan_baby", style="primary"),
             InlineKeyboardButton("⭐ Bᴀꜱɪᴄ",   callback_data="adm_cplan_basic", style="primary")],
            [InlineKeyboardButton("💎 Pʀᴇᴍɪᴜᴍ", callback_data="adm_cplan_premium", style="primary"),
             InlineKeyboardButton("⚡ Gᴏᴅ",     callback_data="adm_cplan_god", style="primary")],
            [InlineKeyboardButton("👑 Uʟᴛɪᴍᴀᴛᴇ",callback_data="adm_cplan_ultimate", style="primary"),
             InlineKeyboardButton("♾️ Lɪꜰᴇᴛɪᴍᴇ",callback_data="adm_cplan_lifetime", style="primary")],
            [InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ",   callback_data="adm_panel", style="danger")],
        ]), parse_mode=ParseMode.HTML,
    )

async def cb_adm_cplan(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    plan = q.data.split("adm_cplan_",1)[1]
    if plan not in PLANS:
        plan = "basic"
    set_st(ctx, "adm_code_days", code_plan=plan)
    pl = PLANS[plan]
    if plan == "lifetime":
        days_note = "<b>(Lɪꜰᴇᴛɪᴍᴇ Pʟᴀɴꜱ Dᴏɴ'ᴛ Exᴘɪʀᴇ — Eɴᴛᴇʀ Aɴʏ Nᴜᴍʙᴇʀ, e.g. 36500)</b>"
    else:
        days_note = "<b>Sᴇɴᴅ A Nᴜᴍʙᴇʀ (e.g. <code>30</code>)</b>"
    await q.edit_message_text(
        f"💎 <b>Cʀᴇᴀᴛᴇ Cᴏᴅᴇ — {pl['emoji']} {pl['name']}</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Sᴛᴇᴘ 2:</b> <b>Hᴏᴡ Mᴀɴʏ Dᴀʏꜱ?</b>\n{days_note}",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_code_do_auto(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    plan = ctx.user_data.get("code_plan","basic")
    days = ctx.user_data.get("code_days",30)
    max_uses = ctx.user_data.get("code_max_uses",1)
    if plan not in PLANS:
        plan = "basic"
    code = gen_code()
    save_code(code, plan, days, max_uses)
    clr_st(ctx)
    pl = PLANS[plan]
    duration_display = "Lɪꜰᴇᴛɪᴍᴇ ♾️" if plan == "lifetime" else f"{days} Dᴀʏꜱ"
    await q.edit_message_text(
        f"✅ <b>Cᴏᴅᴇ Gᴇɴᴇʀᴀᴛᴇᴅ!</b>\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"🎫 <b>Cᴏᴅᴇ:</b>      <code>{code}</code>\n"
        f"{pl['emoji']} <b>Pʟᴀɴ:</b>      <b>{pl['name']}</b>\n"
        f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b>  <b>{duration_display}</b>\n"
        f"👥 <b>Mᴀx Uꜱᴇꜱ:</b>  <b>{max_uses}</b>\n\n"
        f"<b>Sʜᴀʀᴇ Tʜɪꜱ Wɪᴛʜ Yᴏᴜʀ Cᴜꜱᴛᴏᴍᴇʀ.</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_code_do_custom(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    plan = ctx.user_data.get("code_plan","basic")
    days = ctx.user_data.get("code_days",30)
    max_uses = ctx.user_data.get("code_max_uses",1)
    set_st(ctx, "adm_code_enter_custom", code_plan=plan, code_days=days, code_max_uses=max_uses)
    await q.edit_message_text(
        "✏️ <b>Cᴜꜱᴛᴏᴍ Cᴏᴅᴇ</b>\n\n<b>Sᴇɴᴅ Tʜᴇ Cᴜꜱᴛᴏᴍ Cᴏᴅᴇ Tᴇxᴛ:</b>\n<b>Exᴀᴍᴘʟᴇ: <code>MYBOT-VIP-2025</code></b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_give_sub(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_givesub_uid")
    await q.edit_message_text(
        "🎁 <b>Gɪᴠᴇ Sᴜʙꜱᴄʀɪᴘᴛɪᴏɴ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴛᴇᴘ 1:</b> <b>Sᴇɴᴅ Tʜᴇ</b> <b>Uꜱᴇʀ ID</b><b>:</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_givesub_user(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    uid_s = q.data.split("adm_givesub_",1)[1]
    await q.edit_message_text(
        f"🎁 <b>Gɪᴠᴇ Sᴜʙꜱᴄʀɪᴘᴛɪᴏɴ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\nUꜱᴇʀ:</b> <code>{uid_s}</code>\n\n<b>Sᴇʟᴇᴄᴛ Pʟᴀɴ:</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("🍼 Bᴀʙʏ",    callback_data=f"adm_gsplan_baby_{uid_s}", style="primary"),
             InlineKeyboardButton("⭐ Bᴀꜱɪᴄ",   callback_data=f"adm_gsplan_basic_{uid_s}", style="primary")],
            [InlineKeyboardButton("💎 Pʀᴇᴍɪᴜᴍ", callback_data=f"adm_gsplan_premium_{uid_s}", style="primary"),
             InlineKeyboardButton("⚡ Gᴏᴅ",     callback_data=f"adm_gsplan_god_{uid_s}", style="primary")],
            [InlineKeyboardButton("👑 Uʟᴛɪᴍᴀᴛᴇ",callback_data=f"adm_gsplan_ultimate_{uid_s}", style="primary"),
             InlineKeyboardButton("♾️ Lɪꜰᴇᴛɪᴍᴇ",callback_data=f"adm_gsplan_lifetime_{uid_s}", style="primary")],
            [InlineKeyboardButton("🆓 Rᴇꜱᴇᴛ Fʀᴇᴇ",callback_data=f"adm_gsplan_free_{uid_s}", style="primary")],
            [InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ",   callback_data=f"adm_user_{uid_s}", style="danger")],
        ]), parse_mode=ParseMode.HTML,
    )

async def cb_adm_gsplan(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    rest = q.data.split("adm_gsplan_",1)[1]
    plan, uid_s = rest.split("_",1)
    if plan not in PLANS:
        plan = "free"
    if plan == "free":
        give_subscription(int(uid_s), "free", 0)
        try:
            await ctx.bot.send_message(
                chat_id=int(uid_s),
                text="📢 <b>Pʟᴀɴ Uᴘᴅᴀᴛᴇᴅ</b>\n\n<b>Yᴏᴜʀ Pʟᴀɴ Hᴀꜱ Bᴇᴇɴ Rᴇꜱᴇᴛ Tᴏ</b> <b>🆓 Fʀᴇᴇ</b> <b>Bʏ Tʜᴇ Oᴡɴᴇʀ.</b>",
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass
        await q.edit_message_text(
            f"✅ <b>Pʟᴀɴ Rᴇꜱᴇᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"👤 <b>Uꜱᴇʀ ID:</b> <code>{uid_s}</code>\n"
            f"🆓 <b>Pʟᴀɴ:</b> <b>Fʀᴇᴇ</b>\n\n"
            f"<b>Uꜱᴇʀ Nᴏᴛɪꜰɪᴇᴅ.</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔙 Uꜱᴇʀ Pʀᴏꜰɪʟᴇ", callback_data=f"adm_user_{uid_s}", style="primary"),
                 InlineKeyboardButton("👥 Aʟʟ Uꜱᴇʀꜱ",    callback_data="adm_users", style="primary")],
            ]), parse_mode=ParseMode.HTML,
        )
        return
    if plan == "lifetime":
        # Lifetime — give directly, no need for days
        give_subscription(int(uid_s), "lifetime", 0)
        pl = PLANS["lifetime"]
        try:
            await ctx.bot.send_message(
                chat_id=int(uid_s),
                text=(
                    f"🎉 <b>Sᴜʙꜱᴄʀɪᴘᴛɪᴏɴ Gʀᴀɴᴛᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"{pl['emoji']} <b>Pʟᴀɴ:</b>     <b>{pl['name']}</b>\n"
                    f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b> <b>Lɪꜰᴇᴛɪᴍᴇ ♾️ — Nᴇᴠᴇʀ Exᴘɪʀᴇꜱ</b>\n\n"
                    f"<b>Eɴᴊᴏʏ Uɴʟɪᴍɪᴛᴇᴅ Hᴏꜱᴛɪɴɢ Fᴏʀᴇᴠᴇʀ! 🚀</b>"
                ),
                reply_markup=kb_main(),
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass
        await q.edit_message_text(
            f"✅ <b>Sᴜʙꜱᴄʀɪᴘᴛɪᴏɴ Gʀᴀɴᴛᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"👤 <b>Uꜱᴇʀ ID:</b> <code>{uid_s}</code>\n"
            f"♾️ <b>Pʟᴀɴ:</b> <b>Uɴʟɪᴍɪᴛᴇᴅ Lɪꜰᴇᴛɪᴍᴇ</b>\n\n"
            f"<b>Uꜱᴇʀ Nᴏᴛɪꜰɪᴇᴅ.</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔙 Uꜱᴇʀ Pʀᴏꜰɪʟᴇ", callback_data=f"adm_user_{uid_s}", style="primary"),
                 InlineKeyboardButton("👥 Aʟʟ Uꜱᴇʀꜱ",    callback_data="adm_users", style="primary")],
            ]), parse_mode=ParseMode.HTML,
        )
        return
    pl = PLANS[plan]
    set_st(ctx, "adm_gsub_days", gs_plan=plan, gs_uid=uid_s)
    await q.edit_message_text(
        f"🎁 <b>Gɪᴠᴇ Sᴜʙ — {pl['emoji']} {pl['name']}</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Uꜱᴇʀ:</b> <code>{uid_s}</code>\n\n<b>Hᴏᴡ Mᴀɴʏ Dᴀʏꜱ?</b>\n<b>Sᴇɴᴅ A Nᴜᴍʙᴇʀ (e.g. <code>30</code>)</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data=f"adm_user_{uid_s}", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_custom_ram(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_customram_uid")
    await q.edit_message_text(
        "🧠 <b>Cᴜꜱᴛᴏᴍ RAM Aʟʟᴏᴡᴀɴᴄᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Aꜱꜱɪɢɴ A Cᴜꜱᴛᴏᴍ Pᴇʀ-ʙᴏᴛ RAM Lɪᴍɪᴛ Tᴏ Aɴʏ Uꜱᴇʀ, Oᴠᴇʀʀɪᴅɪɴɢ Tʜᴇɪʀ Pʟᴀɴ'ꜱ Dᴇꜰᴀᴜʟᴛ (Wᴏʀᴋꜱ Oɴ Fʀᴇᴇ Tᴏᴏ).</b>\n\n"
        "<b>Sᴛᴇᴘ 1:</b> <b>Sᴇɴᴅ Tʜᴇ</b> <b>Uꜱᴇʀ ID</b><b>:</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_customram_set(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    # Shortcut from a User Profile card — target is already known, so skip
    # straight to step 2 (asking only for the RAM amount).
    q = update.callback_query
    await q.answer()
    uid_s = q.data.split("adm_customram_set_",1)[1]
    target_uid = int(uid_s)
    u = get_user(target_uid)
    if not u:
        await q.edit_message_text("<b>❌ Uꜱᴇʀ Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_users_menu"), parse_mode=ParseMode.HTML)
        return
    current_plan = PLANS.get(u.get("plan","free"), PLANS["free"])
    current_custom = u.get("custom_ram_mb")
    current_str = f"{current_custom} MB (custom)" if current_custom else f"{current_plan.get('ram_mb','?')} MB (plan default)"
    set_st(ctx, "adm_customram_value", cram_uid=target_uid)
    await q.edit_message_text(
        f"🧠 <b>Cᴜꜱᴛᴏᴍ RAM Aʟʟᴏᴡᴀɴᴄᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Uꜱᴇʀ:</b> <code>{target_uid}</code> <b>(</b>{h(user_display(uid_s, u))}<b>)</b>\n"
        f"<b>Pʟᴀɴ:</b> {current_plan.get('emoji','')} {current_plan.get('name','Free')}\n"
        f"<b>Cᴜʀʀᴇɴᴛ RAM:</b> <b>{current_str}</b>\n\n"
        f"<b>Sᴇɴᴅ Tʜᴇ Nᴇᴡ RAM Lɪᴍɪᴛ Fᴏʀ Tʜɪꜱ Uꜱᴇʀ</b>\n"
        f"<b>e.g.</b> <code>512mb</code><b>,</b> <code>2gb</code><b>, Oʀ A Pʟᴀɪɴ Nᴜᴍʙᴇʀ Iɴ MB Lɪᴋᴇ</b> <code>768</code>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data=f"adm_user_{uid_s}", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_customram_revoke(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    uid_s = q.data.split("adm_customram_revoke_",1)[1]
    target_uid = int(uid_s)
    u = get_user(target_uid)
    if not u:
        await q.answer()
        await q.edit_message_text("<b>❌ Uꜱᴇʀ Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_users_menu"), parse_mode=ParseMode.HTML)
        return
    if u.get("custom_ram_mb") is None:
        await q.answer("Tʜɪꜱ Uꜱᴇʀ Hᴀꜱ Nᴏ Cᴜꜱᴛᴏᴍ RAM Sᴇᴛ.", show_alert=True)
        return
    await q.answer("Cᴜꜱᴛᴏᴍ RAM Rᴇᴠᴏᴋᴇᴅ ✅")
    upd_user(target_uid, {"custom_ram_mb": None})
    try:
        await ctx.bot.send_message(
            chat_id=target_uid,
            text=(
                "📢 <b>RAM Aʟʟᴏᴡᴀɴᴄᴇ Uᴘᴅᴀᴛᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                "<b>Yᴏᴜʀ Cᴜꜱᴛᴏᴍ RAM Oᴠᴇʀʀɪᴅᴇ Hᴀꜱ Bᴇᴇɴ</b> <b>Rᴇᴠᴏᴋᴇᴅ</b><b>.</b>\n"
                "<b>Yᴏᴜ'ʀᴇ Nᴏᴡ Bᴀᴄᴋ Oɴ Yᴏᴜʀ Pʟᴀɴ'ꜱ Dᴇꜰᴀᴜʟᴛ RAM Lɪᴍɪᴛ.</b>"
            ),
            parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass
    await _render_adm_user_det(q, uid_s)

async def cb_adm_files_pick(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    page = 0
    if q.data.startswith("adm_files_page_"):
        try:
            page = int(q.data.split("adm_files_page_", 1)[1])
        except ValueError:
            page = 0
    PAGE_SIZE = 20
    all_items = [(uid, u) for uid, u in all_users().items() if len(u.get("bots",[])) > 0]
    if not all_items:
        await q.edit_message_text("📂 <b>Nᴏ Fɪʟᴇꜱ Uᴘʟᴏᴀᴅᴇᴅ Yᴇᴛ.</b>", reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
        return
    total_pages = max(1, (len(all_items) + PAGE_SIZE - 1) // PAGE_SIZE)
    page = max(0, min(page, total_pages - 1))
    slice_ = all_items[page * PAGE_SIZE:(page + 1) * PAGE_SIZE]
    rows = []
    for uid, u in slice_:
        fc = len(u.get("bots",[]))
        rows.append([InlineKeyboardButton(f"📂 {h(user_display(uid, u))} ({fc})", callback_data=f"adm_ufiles_{uid}", style="primary")])
    nav = []
    if page > 0:
        nav.append(InlineKeyboardButton("◀️ Pʀᴇᴠ", callback_data=f"adm_files_page_{page-1}", style="primary"))
    if page < total_pages - 1:
        nav.append(InlineKeyboardButton("Nᴇxᴛ ▶️", callback_data=f"adm_files_page_{page+1}", style="primary"))
    if nav:
        rows.append(nav)
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")])
    await q.edit_message_text(
        f"📂 <b>Uꜱᴇʀ Fɪʟᴇꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>{len(all_items)}</b> <b>Uꜱᴇʀ(ꜱ) Wɪᴛʜ Fɪʟᴇꜱ  |  Pᴀɢᴇ</b> <b>{page+1}</b><b>/</b><b>{total_pages}</b>\n\n<b>Sᴇʟᴇᴄᴛ A Uꜱᴇʀ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML)

async def cb_adm_ufiles(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    sync_statuses()
    uid_s = q.data.split("adm_ufiles_",1)[1]
    bots  = user_bots(int(uid_s))
    msg = q.message
    # Detect whether the source message contains media (document, photo, etc.)
    # edit_message_text fails on media messages — send a new message instead.
    _has_media = bool(
        getattr(msg, "document", None) or
        getattr(msg, "photo", None) or
        getattr(msg, "video", None) or
        getattr(msg, "audio", None)
    )
    if not bots:
        text = f"<b>📂 Nᴏ Fɪʟᴇꜱ Fᴏʀ</b> <code>{uid_s}</code><b>.</b>"
        kb   = kb_back("adm_files_pick")
        if _has_media:
            await msg.reply_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
        else:
            await q.edit_message_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
        return
    rows = []
    for b in bots:
        label = f"⏳ {h(b['file_name'])} [Pending]" if b.get("pending") else f"{si(b['status'])} {h(b['file_name'])}"
        rows.append([InlineKeyboardButton(label, callback_data=f"adm_fdet_{uid_s}_{b['bot_id']}", style="primary")])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_files_pick", style="primary")])
    run = sum(1 for b in bots if b.get("status") == "running")
    text = (
        f"📂 <b>Fɪʟᴇꜱ — <code>{uid_s}</code></b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>📁 Tᴏᴛᴀʟ:</b> <b>{len(bots)}</b>  <b>•  🟢 Rᴜɴɴɪɴɢ:</b> <b>{run}</b>"
    )
    kb = InlineKeyboardMarkup(rows)
    if _has_media:
        await msg.reply_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)
    else:
        await q.edit_message_text(text, reply_markup=kb, parse_mode=ParseMode.HTML)

async def cb_adm_fdet(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    clr_st(ctx)   # cancel any pending reject-reason (or similar) prompt tied to this screen
    rest  = q.data.split("adm_fdet_",1)[1]
    uid_s, bid = rest.split("_",1)
    is_media_msg = bool(q.message and q.message.document)

    async def _render(txt: str, markup):
        """Edit caption if this is a media/document message, else edit text.
        Editing text on a caption-only message (or vice versa) is silently
        rejected by Telegram, which is why Cancel used to do nothing."""
        if is_media_msg:
            try:
                await q.edit_message_caption(txt, reply_markup=markup, parse_mode=ParseMode.HTML)
                return
            except Exception:
                pass
        try:
            await q.edit_message_text(txt, reply_markup=markup, parse_mode=ParseMode.HTML)
        except Exception:
            await ctx.bot.send_message(chat_id=q.message.chat_id, text=txt, reply_markup=markup, parse_mode=ParseMode.HTML)

    b = get_bot(bid)
    if not b:
        await _render("❌ Not found.", kb_back(f"adm_ufiles_{uid_s}"))
        return
    s   = b.get("status","stopped")
    pid = b.get("pid")
    pending = b.get("pending", False)
    proj = b.get("project_name","").strip()
    ipid = b.get("internal_pid")
    text = (
        f"📁 <b>Fɪʟᴇ Dᴇᴛᴀɪʟꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        + (f"🔢 <b>Bᴏᴛ #:</b>   <code>{ipid}</code>\n" if ipid else "")
        + f"📄 <b>Nᴀᴍᴇ:</b>   <code>{h(b['file_name'])}</code>\n"
        + (f"📁 <b>Pʀᴏᴊᴇᴄᴛ:</b> <code>{h(proj)}</code>\n" if proj else "")
        + f"👤 <b>Uꜱᴇʀ:</b>   <code>{uid_s}</code>\n"
        f"📊 <b>Sᴛᴀᴛᴜꜱ:</b> {'⏳ <b>Pending Approval</b>' if pending else si(s)}\n"
    )
    if s == "running" and not pending and pid and _alive(pid):
        text += f"⏱️ <b>Uᴘᴛɪᴍᴇ:</b> <code>{h(bot_uptime(b))}</code>\n"
    if pending:
        kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Aᴘᴘʀᴏᴠᴇ", callback_data=f"adm_approve_{uid_s}_{bid}", style="success"),
             InlineKeyboardButton("❌ Rᴇᴊᴇᴄᴛ",  callback_data=f"adm_reject_{uid_s}_{bid}", style="danger")],
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ",    callback_data=f"adm_ufiles_{uid_s}", style="primary")],
        ])
    else:
        run_btn = (
            InlineKeyboardButton("❌ Sᴛᴏᴘ", callback_data=f"adm_fact_stop_{uid_s}_{bid}", style="danger")
            if s == "running" else
            InlineKeyboardButton("▶️ Rᴜɴ",  callback_data=f"adm_fact_start_{uid_s}_{bid}", style="success")
        )
        kb = InlineKeyboardMarkup([
            [run_btn,
             InlineKeyboardButton("🔄 Rᴇꜱᴛᴀʀᴛ", callback_data=f"adm_fact_restart_{uid_s}_{bid}", style="primary")],
            [InlineKeyboardButton("📋 Lᴏɢꜱ",  callback_data=f"adm_fact_logs_{uid_s}_{bid}", style="primary"),
             InlineKeyboardButton("💾 Sᴀᴠᴇ",  callback_data=f"adm_fact_save_{uid_s}_{bid}", style="success")],
            [InlineKeyboardButton("🔁 Rᴇᴘʟᴀᴄᴇ Fɪʟᴇ", callback_data=f"adm_replace_pick_{bid}", style="primary"),
             InlineKeyboardButton("👤 Tʀᴀɴꜱꜰᴇʀ", callback_data=f"adm_fact_transfer_{uid_s}_{bid}", style="primary")],
            [InlineKeyboardButton("🗑️ Dᴇʟᴇᴛᴇ", callback_data=f"adm_fact_delete_{uid_s}_{bid}", style="danger")],
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ",   callback_data=f"adm_ufiles_{uid_s}", style="primary")],
        ])
    await _render(text, kb)


async def cb_adm_fact(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    rest          = q.data.split("adm_fact_",1)[1]
    action, rest2 = rest.split("_",1)
    uid_s, bid    = rest2.split("_",1)
    b = get_bot(bid)
    if not b:
        await q.edit_message_text("❌ Nᴏᴛ Fᴏᴜɴᴅ.", reply_markup=kb_back(f"adm_ufiles_{uid_s}"))
        return
    if action == "logs":
        logs_md = format_logs_md2(bid)
        await q.edit_message_text(
            logs_md,
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔄 Rᴇꜰʀᴇꜱʜ", callback_data=f"adm_fact_logs_{uid_s}_{bid}", style="primary"),
                 InlineKeyboardButton("🔙 Bᴀᴄᴋ",    callback_data=f"adm_fdet_{uid_s}_{bid}", style="primary")],
            ]),
            parse_mode=ParseMode.MARKDOWN_V2,
        )
        return
    if action == "transfer":
        set_st(ctx, "adm_transfer_bot", transfer_bid=bid)
        await q.edit_message_text(
            f"👤 <b>Tʀᴀɴꜱꜰᴇʀ Bᴏᴛ Oᴡɴᴇʀꜱʜɪᴘ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <b>Bᴏᴛ:</b> <code>{h(b.get('file_name',''))}</code>\n"
            f"👤 <b>Cᴜʀʀᴇɴᴛ Oᴡɴᴇʀ:</b> <code>{uid_s}</code>\n\n"
            f"<b>Sᴇɴᴅ Tʜᴇ Uꜱᴇʀ ID Oꜰ Tʜᴇ Nᴇᴡ Oᴡɴᴇʀ.</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data=f"adm_fdet_{uid_s}_{bid}", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return
    if action in ("start","stop","restart"):
        if action == "start":     _, msg = await asyncio.get_running_loop().run_in_executor(None, proc_start, bid)
        elif action == "stop":    _, msg = proc_stop(bid)
        else:                     _, msg = await asyncio.get_running_loop().run_in_executor(None, proc_restart, bid)
        await q.edit_message_text(
            msg,
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data=f"adm_fdet_{uid_s}_{bid}", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
    elif action == "delete":
        proc_stop(bid)
        remove_bot_file(b)
        del_bot(bid)
        await q.edit_message_text(
            f"🗑️ <b>Fɪʟᴇ Dᴇʟᴇᴛᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <b>Fɪʟᴇ:</b> <code>{h(b['file_name'])}</code>\n"
            f"👤 <b>Uꜱᴇʀ ID:</b> <code>{uid_s}</code>\n\n"
            f"<b>Rᴇᴍᴏᴠᴇᴅ Sᴜᴄᴄᴇꜱꜱꜰᴜʟʟʏ.</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Uꜱᴇʀ Fɪʟᴇꜱ", callback_data=f"adm_ufiles_{uid_s}", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
    elif action == "save":
        send_fp = get_sendable_file_path(b)
        if not send_fp:
            await q.edit_message_text("❌ Fɪʟᴇ Nᴏᴛ Fᴏᴜɴᴅ Oɴ Dɪꜱᴋ.", reply_markup=kb_back(f"adm_fdet_{uid_s}_{bid}"))
            return
        stored_fp = b.get("file_path","")
        _tmp_created = (send_fp != stored_fp and send_fp and os.path.exists(send_fp))
        bk = os.path.join(BACKUP_DIR, uid_s)
        os.makedirs(bk, exist_ok=True)
        try:
            shutil.copy2(send_fp, os.path.join(bk, b["file_name"]))
        except Exception:
            pass
        try:
            with open(send_fp,"rb") as f:
                await ctx.bot.send_document(
                    chat_id=OWNER_ID, document=f, filename=b["file_name"],
                    caption=f"💾 <b>Sᴀᴠᴇᴅ Fɪʟᴇ</b>\n👤 <code>{uid_s}</code>\n📄 <code>{h(b['file_name'])}</code>",
                    parse_mode=ParseMode.HTML,
                )
            await q.answer("✅ Fɪʟᴇ Sᴇɴᴛ!", show_alert=True)
        except Exception as e:
            await q.answer(f"❌ {e}", show_alert=True)
        finally:
            if _tmp_created and os.path.exists(send_fp):
                try:
                    os.remove(send_fp)
                except Exception:
                    pass


async def cb_adm_approve(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    rest = q.data.split("adm_approve_",1)[1]
    uid_s, bid = rest.split("_",1)
    b = get_bot(bid)
    if not b:
        deleted_msg = (
            "🗑️ <b>Bᴏᴛ Dᴇʟᴇᴛᴇᴅ Bʏ Uꜱᴇʀ</b>\n"
            "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"🆔 <b>Bᴏᴛ ID:</b> <code>{bid}</code>\n"
            f"👤 <b>Uꜱᴇʀ ID:</b> <code>{uid_s}</code>\n\n"
            "<b>Tʜᴇ Uꜱᴇʀ Dᴇʟᴇᴛᴇᴅ Tʜɪꜱ Bᴏᴛ Bᴇꜰᴏʀᴇ Yᴏᴜ Aᴘᴘʀᴏᴠᴇᴅ Iᴛ.\n"
            "Nᴏ Aᴄᴛɪᴏɴ Nᴇᴇᴅᴇᴅ.</b>"
        )
        result_kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]])
        is_media_msg = bool(q.message and q.message.document)
        if is_media_msg:
            try:
                await q.edit_message_caption(deleted_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
            except Exception:
                await ctx.bot.send_message(chat_id=OWNER_ID, text=deleted_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
        else:
            try:
                await q.edit_message_text(deleted_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
            except Exception:
                await ctx.bot.send_message(chat_id=OWNER_ID, text=deleted_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
        return
    upd_bot(bid, {"pending": False})
    approved_ext = file_ext(b.get("file_name", ""))
    is_runnable_file = approved_ext == ".py"
    is_media_msg = bool(q.message and q.message.document)
    if is_runnable_file:
        installing_msg = (
            "<b>✅ Aᴘᴘʀᴏᴠᴇᴅ Iɴꜱᴛᴀʟʟɪɴɢ Mᴏᴅᴜʟᴇꜱ\n"
            "🚀 Sᴛᴀʀᴛɪɴɢ Bᴏᴛ Sʜᴏʀᴛʟʏ....</b>"
        )
        try:
            if is_media_msg:
                await q.edit_message_caption(installing_msg, parse_mode=ParseMode.HTML)
            else:
                await q.edit_message_text(installing_msg, parse_mode=ParseMode.HTML)
        except Exception:
            pass
        ok, msg = await asyncio.get_running_loop().run_in_executor(None, proc_start, bid)
        user_notify = (
            f"✅ <b>Bᴏᴛ Aᴘᴘʀᴏᴠᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <b>Fɪʟᴇ:</b> <code>{h(b['file_name'])}</code>\n\n"
            f"{'🟢 <b>Your bot is now running!</b>' if ok else '⚠️ <b>Approved but failed to start:</b> ' + msg}\n\n"
            f"<b>Mᴀɴᴀɢᴇ Yᴏᴜʀ Bᴏᴛ Fʀᴏᴍ Mʏ Bᴏᴛꜱ.</b>"
        )
        owner_rec = get_user(int(uid_s))
        owner_uname = (owner_rec or {}).get("username")
        owner_dispname = (owner_rec or {}).get("first_name") or f"User {uid_s}"
        owner_display = f"@{owner_uname}" if owner_uname else owner_dispname
        owner_line = f'\n👤 <b>Oᴡɴᴇʀ:</b> <a href="tg://openmessage?user_id={uid_s}">{h(owner_display)}</a>'
        if ok:
            tok_for_lookup = get_decrypted_bot_token(b) or extract_bot_token(b.get("file_path", ""))
            approved_username = await auto_fetch_bot_username(tok_for_lookup)
            username_suffix = f"\n💌 <b>Bᴏᴛ Uꜱᴇʀɴᴀᴍᴇ:</b> <b>@</b>{h(approved_username)}" if approved_username else ""
            status_msg = f"✅ <b>Aᴘᴘʀᴏᴠᴇᴅ &amp; Sᴛᴀʀᴛᴇᴅ!</b>{username_suffix}{owner_line}"
        else:
            status_msg = f"✅ <b>Aᴘᴘʀᴏᴠᴇᴅ.</b> <b>Sᴛᴀʀᴛ Fᴀɪʟᴇᴅ:</b> {msg}{owner_line}"
    else:
        ok = True
        user_notify = (
            f"✅ <b>Fɪʟᴇ Aᴘᴘʀᴏᴠᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <b>Fɪʟᴇ:</b> <code>{h(b['file_name'])}</code>\n\n"
            f"💾 <b>Yᴏᴜʀ Fɪʟᴇ Hᴀꜱ Bᴇᴇɴ Sᴀᴠᴇᴅ Aɴᴅ Iꜱ Rᴇᴀᴅʏ Tᴏ Uꜱᴇ.</b>\n\n"
            f"<b>Mᴀɴᴀɢᴇ Yᴏᴜʀ Fɪʟᴇꜱ Fʀᴏᴍ Mʏ Bᴏᴛꜱ.</b>"
        )
        owner_rec = get_user(int(uid_s))
        owner_uname = (owner_rec or {}).get("username")
        owner_dispname = (owner_rec or {}).get("first_name") or f"User {uid_s}"
        owner_display = f"@{owner_uname}" if owner_uname else owner_dispname
        owner_line = f'\n👤 <b>Oᴡɴᴇʀ:</b> <a href="tg://openmessage?user_id={uid_s}">{h(owner_display)}</a>'
        status_msg = f"✅ <b>Aᴘᴘʀᴏᴠᴇᴅ &amp; Sᴀᴠᴇᴅ!</b> <b>(</b><code>{h(b['file_name'])}</code><b>)</b>{owner_line}"
    try:
        await ctx.bot.send_message(
            chat_id=int(uid_s),
            text=user_notify,
            reply_markup=kb_main(),
            parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass
    result_kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_bot_mgmt", style="primary")]])
    if is_media_msg:
        try:
            await q.edit_message_caption(status_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
        except Exception:
            await ctx.bot.send_message(chat_id=OWNER_ID, text=status_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
    else:
        try:
            await q.edit_message_text(status_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
        except Exception:
            await ctx.bot.send_message(chat_id=OWNER_ID, text=status_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)

async def cb_adm_reject(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    rest = q.data.split("adm_reject_",1)[1]
    uid_s, bid = rest.split("_",1)
    # Check if bot still exists before asking for a reason
    b = get_bot(bid)
    if not b:
        deleted_msg = (
            "🗑️ <b>Bᴏᴛ Dᴇʟᴇᴛᴇᴅ Bʏ Uꜱᴇʀ</b>\n"
            "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"🆔 <b>Bᴏᴛ ID:</b> <code>{bid}</code>\n"
            f"👤 <b>Uꜱᴇʀ ID:</b> <code>{uid_s}</code>\n\n"
            "<b>Tʜᴇ Uꜱᴇʀ Dᴇʟᴇᴛᴇᴅ Tʜɪꜱ Bᴏᴛ Bᴇꜰᴏʀᴇ Yᴏᴜ Rᴇᴊᴇᴄᴛᴇᴅ Iᴛ.\n"
            "Nᴏ Aᴄᴛɪᴏɴ Nᴇᴇᴅᴇᴅ.</b>"
        )
        result_kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]])
        is_media_msg = bool(q.message and q.message.document)
        if is_media_msg:
            try:
                await q.edit_message_caption(deleted_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
            except Exception:
                await ctx.bot.send_message(chat_id=OWNER_ID, text=deleted_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
        else:
            try:
                await q.edit_message_text(deleted_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
            except Exception:
                await ctx.bot.send_message(chat_id=OWNER_ID, text=deleted_msg, reply_markup=result_kb, parse_mode=ParseMode.HTML)
        return
    set_st(ctx, "adm_reject_reason", reject_uid=uid_s, reject_bid=bid,
           reject_msg_id=q.message.message_id, reject_chat_id=q.message.chat_id)
    is_media_msg = bool(q.message and q.message.document)
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("⏭ Sᴋɪᴘ Rᴇᴀꜱᴏɴ", callback_data=f"adm_reject_no_reason_{uid_s}_{bid}", style="danger")],
        [InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ",       callback_data=f"adm_fdet_{uid_s}_{bid}", style="danger")],
    ])
    if is_media_msg:
        try:
            await q.edit_message_caption(
                "❌ <b>Rᴇᴊᴇᴄᴛ Bᴏᴛ</b>\n\n<b>Sᴇɴᴅ Tʜᴇ Rᴇᴀꜱᴏɴ Fᴏʀ Rᴇᴊᴇᴄᴛɪᴏɴ, Oʀ Tᴀᴘ Sᴋɪᴘ Rᴇᴀꜱᴏɴ.</b>",
                reply_markup=kb, parse_mode=ParseMode.HTML,
            )
        except Exception:
            await ctx.bot.send_message(chat_id=OWNER_ID, text="❌ <b>Rᴇᴊᴇᴄᴛ Bᴏᴛ</b>\n\n<b>Sᴇɴᴅ Tʜᴇ Rᴇᴀꜱᴏɴ:</b>", reply_markup=kb, parse_mode=ParseMode.HTML)
    else:
        await q.edit_message_text(
            "❌ <b>Rᴇᴊᴇᴄᴛ Bᴏᴛ</b>\n\n<b>Sᴇɴᴅ Tʜᴇ Rᴇᴀꜱᴏɴ Fᴏʀ Rᴇᴊᴇᴄᴛɪᴏɴ, Oʀ Tᴀᴘ Sᴋɪᴘ Rᴇᴀꜱᴏɴ.</b>",
            reply_markup=kb, parse_mode=ParseMode.HTML,
        )

async def finalize_admin_rejection(ctx, uid_s: str, bid: str, reason: str = "") -> str:
    b = get_bot(bid)
    if not b:
        return (
            "🗑️ <b>Bᴏᴛ Dᴇʟᴇᴛᴇᴅ Bʏ Uꜱᴇʀ</b>\n"
            "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"🆔 <b>Bᴏᴛ ID:</b> <code>{bid}</code>\n"
            f"👤 <b>Uꜱᴇʀ ID:</b> <code>{uid_s}</code>\n\n"
            "<b>Tʜᴇ Uꜱᴇʀ Aʟʀᴇᴀᴅʏ Dᴇʟᴇᴛᴇᴅ Tʜɪꜱ Bᴏᴛ.\n"
            "Nᴏ Aᴄᴛɪᴏɴ Nᴇᴇᴅᴇᴅ.</b>"
        )
    bot_username = await auto_fetch_bot_username(
        get_decrypted_bot_token(b) or extract_bot_token(b.get("file_path",""))
    )
    proc_stop(bid)
    remove_bot_file(b)
    del_bot(bid)
    reason_block = f"\n\n📝 <b>Rᴇᴀꜱᴏɴ:</b>\n{quote_block(reason)}" if reason else "\n"
    try:
        await ctx.bot.send_message(
            chat_id=int(uid_s),
            text=(
                f"❌ <b>Bᴏᴛ Rᴇᴊᴇᴄᴛᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"📄 <b>Fɪʟᴇ:</b> <code>{h(b['file_name'])}</code>\n\n"
                f"<b>Yᴏᴜʀ Bᴏᴛ Wᴀꜱ Rᴇᴊᴇᴄᴛᴇᴅ Bʏ Tʜᴇ Oᴡɴᴇʀ.</b>"
                f"{reason_block}\n"
                f"<b>Cᴏɴᴛᴀᴄᴛ @{DEVELOPER_USERNAME} Fᴏʀ Mᴏʀᴇ Iɴꜰᴏ.</b>"
            ),
            reply_markup=kb_main(),
            parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass
    username_block = f"\n🤖 <b>Bᴏᴛ Uꜱᴇʀɴᴀᴍᴇ:</b> <b>@</b>{h(bot_username)}" if bot_username else ""
    return (
        f"❌ <b>Bᴏᴛ Rᴇᴊᴇᴄᴛᴇᴅ & Dᴇʟᴇᴛᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"📄 <b>Fɪʟᴇ:</b> <code>{h(b['file_name'])}</code>\n"
        f"👤 <b>Uꜱᴇʀ ID:</b> <code>{uid_s}</code>"
        f"{username_block}\n\n"
        f"📝 <b>Rᴇᴀꜱᴏɴ:</b>\n{quote_block(reason)}\n"
        f"<b>Fɪʟᴇ Dᴇʟᴇᴛᴇᴅ Aɴᴅ Uꜱᴇʀ Nᴏᴛɪꜰɪᴇᴅ.</b>"
    )

async def cb_adm_reject_no_reason(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    rest = q.data.split("adm_reject_no_reason_",1)[1]
    uid_s, bid = rest.split("_",1)
    clr_st(ctx)
    result_text = await finalize_admin_rejection(ctx, uid_s, bid)
    result_kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]])
    is_media_msg = bool(q.message and q.message.document)
    if is_media_msg:
        try:
            await q.edit_message_caption(result_text, reply_markup=result_kb, parse_mode=ParseMode.HTML)
        except Exception:
            await ctx.bot.send_message(chat_id=OWNER_ID, text=result_text, reply_markup=result_kb, parse_mode=ParseMode.HTML)
    else:
        try:
            await q.edit_message_text(result_text, reply_markup=result_kb, parse_mode=ParseMode.HTML)
        except Exception:
            await ctx.bot.send_message(chat_id=OWNER_ID, text=result_text, reply_markup=result_kb, parse_mode=ParseMode.HTML)


async def cb_adm_set_qr(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_set_qr_img")
    current      = get_setting("payment_qr", "")
    local_ok     = bool(current and os.path.exists(current))
    backup_msg_id = get_setting("qr_backup_msg_id", "")
    has_backup   = bool(backup_msg_id)
    status_line  = "✅ Set (local file OK)" if local_ok else ("❌ Mɪꜱꜱɪɴɢ Lᴏᴄᴀʟʟʏ" + (" — ☁️ backup available" if has_backup else ""))
    kb_rows = []
    if not local_ok and has_backup:
        kb_rows.append([InlineKeyboardButton("☁️ Rᴇꜱᴛᴏʀᴇ QR Fʀᴏᴍ Bᴀᴄᴋᴜᴘ", callback_data="adm_restore_qr", style="success")])
    kb_rows.append([InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")])
    await q.edit_message_text(
        f"🖼 <b>Sᴇᴛ Pᴀʏᴍᴇɴᴛ QR Cᴏᴅᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Cᴜʀʀᴇɴᴛ QR:</b> {status_line}\n\n"
        f"<b>Sᴇɴᴅ A Pʜᴏᴛᴏ</b> <b>Oꜰ Yᴏᴜʀ QR Cᴏᴅᴇ Tᴏ Uᴘᴅᴀᴛᴇ Iᴛ.</b>",
        reply_markup=InlineKeyboardMarkup(kb_rows),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_restore_qr(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer("☁️ Rᴇꜱᴛᴏʀɪɴɢ QR Fʀᴏᴍ Bᴀᴄᴋᴜᴘ…")
    if update.effective_user.id != OWNER_ID:
        await q.answer("⛔ Oᴡɴᴇʀ Oɴʟʏ.", show_alert=True)
        return
    backup_msg_id = get_setting("qr_backup_msg_id", "")
    if not backup_msg_id:
        await q.edit_message_text("❌ <b>Nᴏ Bᴀᴄᴋᴜᴘ QR Fᴏᴜɴᴅ Iɴ Cʟᴏᴜᴅ Cʜᴀɴɴᴇʟ.</b>",
                                   reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
        return
    try:
        msg = await ctx.bot.forward_message(
            chat_id=update.effective_chat.id,
            from_chat_id=CLOUD_STORAGE_CHAT_ID,
            message_id=int(backup_msg_id),
        )
        # Download the forwarded photo and save locally
        if msg.photo:
            best = max(msg.photo, key=lambda p: p.file_size)
            tg_file = await ctx.bot.get_file(best.file_id)
            qr_path = os.path.join(BASE_DIR, "payment_qr.jpg")
            await tg_file.download_to_drive(qr_path)
            upd_settings({"payment_qr": qr_path})
            try:
                await ctx.bot.delete_message(chat_id=update.effective_chat.id, message_id=msg.message_id)
            except Exception:
                pass
            await q.edit_message_text(
                "✅ <b>Pᴀʏᴍᴇɴᴛ QR Rᴇꜱᴛᴏʀᴇᴅ Fʀᴏᴍ Cʟᴏᴜᴅ Bᴀᴄᴋᴜᴘ!</b>",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
        else:
            await q.edit_message_text("❌ <b>Bᴀᴄᴋᴜᴘ Mᴇꜱꜱᴀɢᴇ Hᴀꜱ Nᴏ Pʜᴏᴛᴏ.</b>",
                                       reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
    except Exception as e:
        await q.edit_message_text(
            f"❌ <b>Rᴇꜱᴛᴏʀᴇ Fᴀɪʟᴇᴅ:</b> <code>{h(str(e))}</code>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )


async def cb_adm_set_upi(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_set_upi")
    current = get_setting("payment_upi","").strip()
    await q.edit_message_text(
        f"💳 <b>Sᴇᴛ UPI ID</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Cᴜʀʀᴇɴᴛ UPI:</b> {('<code>' + h(current) + '</code>') if current else '❌ Not set'}\n\n"
        f"<b>Sᴇɴᴅ Yᴏᴜʀ UPI ID</b> <b>Tᴏ Uᴘᴅᴀᴛᴇ Iᴛ.</b>\n<b>Exᴀᴍᴘʟᴇ: <code>yourname@upi</code></b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_pay_mode(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if update.effective_user.id not in ADMIN_IDS:
        await q.answer("⛔ Aᴅᴍɪɴꜱ Oɴʟʏ.", show_alert=True)
        return
    await q.answer()
    mode = _payment_mode()
    if q.data.startswith("adm_pay_mode_set_"):
        new_mode = q.data.rsplit("_", 1)[1]
        if new_mode in ("manual", "gateway") and new_mode != mode:
            upd_settings({"payment_mode": new_mode})
            mode = new_mode
    clr_st(ctx)
    qr_ok = bool(get_setting("payment_qr", "")) and os.path.exists(get_setting("payment_qr", ""))
    warn = ""
    if mode == "manual" and not qr_ok:
        warn = "\n⚠️ <b>Mᴀɴᴜᴀʟ QR Iꜱ Nᴏᴛ Sᴇᴛ</b> <b>— Uꜱᴇʀꜱ Cᴀɴ'ᴛ Bᴜʏ Uɴᴛɪʟ Yᴏᴜ Uꜱᴇ 🖼️ Sᴇᴛ QR.</b>\n"
    active = sum(1 for o in gw_all_orders().values() if not o.get("closed") and o.get("status") in ("pending", "failed"))
    mode_label = "⚡ FᴀᴍPᴀʏ Gᴀᴛᴇᴡᴀʏ (Aᴜᴛᴏ-ᴠᴇʀɪꜰʏ)" if mode == "gateway" else "🧾 Mᴀɴᴜᴀʟ (QR + Sᴄʀᴇᴇɴꜱʜᴏᴛ)"
    kb = InlineKeyboardMarkup([
        [InlineKeyboardButton(("✅ " if mode == "manual" else "") + "🧾 Mᴀɴᴜᴀʟ",
                              callback_data="adm_pay_mode_set_manual",
                              style="success" if mode == "manual" else "primary"),
         InlineKeyboardButton(("✅ " if mode == "gateway" else "") + "⚡ FᴀᴍPᴀʏ Gᴀᴛᴇᴡᴀʏ",
                              callback_data="adm_pay_mode_set_gateway",
                              style="success" if mode == "gateway" else "primary")],
        [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")],
    ])
    await _edit_or_resend(
        q,
        bold_plain(
        f"💱 <b>Pᴀʏᴍᴇɴᴛ Mᴏᴅᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Cᴜʀʀᴇɴᴛ:</b> <b>{mode_label}</b>\n"
        f"🔄 <b>Aᴄᴛɪᴠᴇ Gᴀᴛᴇᴡᴀʏ Oʀᴅᴇʀꜱ:</b> <b>{active}</b>\n"
        f"{warn}\n"
        f"🧾 <b>Mᴀɴᴜᴀʟ</b>\n"
        f"   <b>└ Uꜱᴇʀ Gᴇᴛꜱ Yᴏᴜʀ QR, Pᴀʏꜱ Aɴᴅ Sᴇɴᴅꜱ A Sᴄʀᴇᴇɴꜱʜᴏᴛ — Yᴏᴜ Vᴇʀɪꜰʏ Iᴛ.</b>\n\n"
        f"⚡ <b>FᴀᴍPᴀʏ Gᴀᴛᴇᴡᴀʏ</b>\n"
        f"   <b>└ A Fʀᴇꜱʜ QR Pᴇʀ Oʀᴅᴇʀ, Pᴀʏᴍᴇɴᴛ Dᴇᴛᴇᴄᴛᴇᴅ Aᴜᴛᴏᴍᴀᴛɪᴄᴀʟʟʏ Aɴᴅ Tʜᴇ Pʟᴀɴ</b> "
        f"<b>Aᴄᴛɪᴠᴀᴛᴇꜱ Iɴꜱᴛᴀɴᴛʟʏ. Uɴᴘᴀɪᴅ QRꜱ Exᴘɪʀᴇ Aꜰᴛᴇʀ 15 Mɪɴᴜᴛᴇꜱ.</b>\n\n"
        f"<b>Tᴀᴘ A Mᴏᴅᴇ Bᴇʟᴏᴡ Tᴏ Sᴡɪᴛᴄʜ.</b>"),
        reply_markup=kb, parse_mode=ParseMode.HTML,
    )


async def cb_adm_set_custom_uptime(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_set_custom_uptime")
    current = get_setting("custom_uptime","").strip()
    await q.edit_message_text(
        f"⏱️ <b>Sᴇᴛ Cᴜꜱᴛᴏᴍ Uᴘᴛɪᴍᴇ Mᴇꜱꜱᴀɢᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"<b>Cᴜʀʀᴇɴᴛ:</b> {('<code>' + h(current) + '</code>') if current else '❌ Not set'}\n\n"
        f"<b>Sᴇɴᴅ A Cᴜꜱᴛᴏᴍ Vᴀʟᴜᴇ</b> <b>Tᴏ Rᴇᴘʟᴀᴄᴇ Tʜᴇ</b> <b>Mᴀɪɴ Bᴏᴛ Uᴘᴛɪᴍᴇ</b> "
        f"<b>Sʜᴏᴡɴ Tᴏ Uꜱᴇʀꜱ Oɴ Tʜᴇɪʀ Bᴏᴛ Uᴘᴛɪᴍᴇ Pᴀɢᴇ.</b>\n\n"
        f"<b>Exᴀᴍᴘʟᴇ:</b> <code>99.9% uptime — Server: Mumbai 🇮🇳</code>\n\n"
        f"<b>Sᴇɴᴅ <code>clear</code> Tᴏ Gᴏ Bᴀᴄᴋ Tᴏ Sʜᴏᴡɪɴɢ Tʜᴇ Rᴇᴀʟ Uᴘᴛɪᴍᴇ.</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_payments(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    pending_pays = all_payment_pending()
    if not pending_pays:
        await q.edit_message_text(
            "💳 <b>Pᴇɴᴅɪɴɢ Pᴀʏᴍᴇɴᴛꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Nᴏ Pᴇɴᴅɪɴɢ Pᴀʏᴍᴇɴᴛ Vᴇʀɪꜰɪᴄᴀᴛɪᴏɴꜱ.</b>",
            reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
        )
        return
    rows = []
    for uid_s, pay in list(pending_pays.items())[:20]:
        u = get_user(int(uid_s))
        plan = pay.get("plan","?")
        pl = PLANS.get(plan, {})
        rows.append([InlineKeyboardButton(
            f"💳 {h(user_display(uid_s,u))} — {pl.get('name',plan)}",
            callback_data=f"adm_pay_view_{uid_s}", style="primary",
        )])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")])
    await q.edit_message_text(
        f"💳 <b>Pᴇɴᴅɪɴɢ Pᴀʏᴍᴇɴᴛꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>{len(pending_pays)} Pᴇɴᴅɪɴɢ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_pay_view(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    uid_s = q.data.split("adm_pay_view_",1)[1]
    pay = get_payment_pending(int(uid_s))
    if not pay:
        await q.edit_message_text("❌ <b>Pᴀʏᴍᴇɴᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_payments"), parse_mode=ParseMode.HTML)
        return
    plan = pay.get("plan","?")
    pl = PLANS.get(plan, {})
    u = get_user(int(uid_s))
    await q.edit_message_text(
        f"💳 <b>Pᴀʏᴍᴇɴᴛ Rᴇᴠɪᴇᴡ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"👤 <b>Uꜱᴇʀ:</b> {h(user_display(uid_s,u))}\n"
        f"🆔 <b>ID:</b> <code>{uid_s}</code>\n"
        f"💰 <b>Pʟᴀɴ:</b> {pl.get('emoji','')} <b>{pl.get('name',plan)} — {pl.get('price','?')}</b>\n\n"
        f"<b>Fᴏʀᴡᴀʀᴅ Tʜᴇ Pᴀʏᴍᴇɴᴛ Sᴄʀᴇᴇɴꜱʜᴏᴛ Tᴏ Sᴇᴇ Iᴛ, Tʜᴇɴ Vᴇʀɪꜰʏ Oʀ Dᴇɴʏ.</b>",
        reply_markup=InlineKeyboardMarkup([
            [InlineKeyboardButton("✅ Vᴇʀɪꜰʏ",   callback_data=f"adm_pay_verify_{uid_s}", style="success"),
             InlineKeyboardButton("❌ Dᴇɴʏ",     callback_data=f"adm_pay_deny_{uid_s}", style="danger")],
            [InlineKeyboardButton("🔙 Pᴀʏᴍᴇɴᴛꜱ", callback_data="adm_payments", style="primary")],
        ]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_pay_verify(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    uid_s = q.data.split("adm_pay_verify_",1)[1]
    pay = get_payment_pending(int(uid_s))
    if not pay:
        await q.edit_message_text("❌ <b>Pᴀʏᴍᴇɴᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_payments"), parse_mode=ParseMode.HTML)
        return
    plan = pay.get("plan","baby")
    if plan not in PLANS:
        plan = "baby"
    pl = PLANS[plan]
    # Lifetime gets no expiry; others get 30 days
    if plan == "lifetime":
        give_subscription(int(uid_s), plan, 0)
        duration_msg = "Lɪꜰᴇᴛɪᴍᴇ ♾️ — Nᴇᴠᴇʀ Exᴘɪʀᴇꜱ"
    else:
        give_subscription(int(uid_s), plan, 30)
        duration_msg = "30 days"
    del_payment_pending(int(uid_s))
    try:
        await ctx.bot.send_message(
            chat_id=int(uid_s),
            text=(
                f"✅ <b>Pᴀʏᴍᴇɴᴛ Vᴇʀɪꜰɪᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"{pl['emoji']} <b>Pʟᴀɴ:</b> <b>{pl['name']}</b>\n"
                f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b> <b>{duration_msg}</b>\n\n"
                f"<b>🎉 Wᴇʟᴄᴏᴍᴇ Tᴏ Yᴏᴜʀ Nᴇᴡ Pʟᴀɴ! Eɴᴊᴏʏ Pʀᴇᴍɪᴜᴍ Hᴏꜱᴛɪɴɢ!</b>"
            ),
            reply_markup=kb_main(),
            parse_mode=ParseMode.HTML,
        )
    except Exception:
        pass
    await q.edit_message_text(
        f"✅ <b>Pᴀʏᴍᴇɴᴛ Vᴇʀɪꜰɪᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"👤 <b>Uꜱᴇʀ ID:</b> <code>{uid_s}</code>\n"
        f"{pl['emoji']} <b>Pʟᴀɴ:</b> <b>{pl['name']}</b>\n"
        f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b> <b>{duration_msg}</b>\n\n"
        f"<b>Uꜱᴇʀ Nᴏᴛɪꜰɪᴇᴅ Aɴᴅ Uᴘɢʀᴀᴅᴇᴅ.</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Pᴀʏᴍᴇɴᴛꜱ", callback_data="adm_payments", style="primary")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_pay_deny(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    uid_s = q.data.split("adm_pay_deny_",1)[1]
    set_st(ctx, "adm_pay_deny_reason", deny_uid=uid_s)
    await q.edit_message_text(
        "❌ <b>Dᴇɴʏ Pᴀʏᴍᴇɴᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Sᴇɴᴅ Tʜᴇ Rᴇᴀꜱᴏɴ Fᴏʀ Dᴇɴɪᴀʟ:</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data=f"adm_pay_view_{uid_s}", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_replace_file(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    bots_db = all_bots()
    if not bots_db:
        await q.edit_message_text("❌ <b>Nᴏ Bᴏᴛꜱ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
        return
    rows = []
    for bid, b in list(bots_db.items())[:20]:
        uid_s = str(b.get("user_id",""))
        u = get_user(int(uid_s)) if uid_s else None
        rows.append([InlineKeyboardButton(
            f"🔄 {h(b['file_name'])} ({h(user_display(uid_s,u))})",
            callback_data=f"adm_replace_pick_{bid}", style="primary",
        )])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")])
    await q.edit_message_text(
        "🔄 <b>Rᴇᴘʟᴀᴄᴇ Fɪʟᴇ Sʏꜱᴛᴇᴍ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴇʟᴇᴄᴛ Tʜᴇ Bᴏᴛ Fɪʟᴇ Tᴏ Rᴇᴘʟᴀᴄᴇ:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )

async def cb_adm_replace_pick(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    bid = q.data.split("adm_replace_pick_",1)[1]
    b = get_bot(bid)
    if not b:
        await q.answer("❌ Nᴏᴛ Fᴏᴜɴᴅ.", show_alert=True)
        return
    set_st(ctx, "adm_replace_file_upload", replace_bid=bid)
    await q.edit_message_text(
        f"🔄 <b>Rᴇᴘʟᴀᴄᴇ Fɪʟᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"📄 <b>Cᴜʀʀᴇɴᴛ:</b> <code>{h(b['file_name'])}</code>\n\n"
        f"<b>Sᴇɴᴅ Tʜᴇ Nᴇᴡ Fɪʟᴇ Nᴏᴡ.</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_replace_file", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )

async def cb_adm_save_file_pick(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    bots_db = all_bots()
    if not bots_db:
        await q.edit_message_text("❌ <b>Nᴏ Bᴏᴛꜱ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
        return
    rows = []
    for bid, b in list(bots_db.items())[:20]:
        uid_s = str(b.get("user_id",""))
        u = get_user(int(uid_s)) if uid_s else None
        rows.append([InlineKeyboardButton(
            f"💾 {h(b['file_name'])} ({h(user_display(uid_s,u))})",
            callback_data=f"adm_fact_save_{uid_s}_{bid}", style="success",
        )])
    rows.append([InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")])
    await q.edit_message_text(
        "💾 <b>Sᴀᴠᴇ Fɪʟᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Sᴇʟᴇᴄᴛ Fɪʟᴇ Tᴏ Sᴀᴠᴇ Tᴏ Yᴏᴜʀ DM:</b>",
        reply_markup=InlineKeyboardMarkup(rows), parse_mode=ParseMode.HTML,
    )


async def cb_adm_github_import(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_github_url")
    await q.edit_message_text(
        "📥 <b>GɪᴛHᴜʙ Iᴍᴘᴏʀᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴇɴᴅ Tʜᴇ Rᴀᴡ GɪᴛHᴜʙ Fɪʟᴇ URL Tᴏ Iᴍᴘᴏʀᴛ:</b>\n\n"
        "<b>Exᴀᴍᴘʟᴇ:\n"
        "<code>https://raw.githubusercontent.com/user/repo/main/bot.py</code></b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )


async def cb_adm_add_users(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer()
    set_st(ctx, "adm_add_users")
    await q.edit_message_text(
        "➕ <b>Aᴅᴅ Oʟᴅ Uꜱᴇʀꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        "<b>Sᴇɴᴅ Uꜱᴇʀ IDꜱ Oʀ Uᴘʟᴏᴀᴅ A .txt Fɪʟᴇ.</b>\n\n"
        "<b>Aᴄᴄᴇᴘᴛᴇᴅ Fᴏʀᴍᴀᴛꜱ:</b>\n"
        "<b>• Mᴜʟᴛɪᴘʟᴇ IDꜱ:</b> <code>123456 789012 345678</code>\n"
        "<b>• Oɴᴇ Pᴇʀ Lɪɴᴇ</b>\n"
        "<b>•</b> <b>.txt Fɪʟᴇ</b> <b>Wɪᴛʜ IDꜱ (Oɴᴇ Pᴇʀ Lɪɴᴇ)</b>\n\n"
        "<b>Tʜᴇ Bᴏᴛ Wɪʟʟ Fᴇᴛᴄʜ Nᴀᴍᴇ, Uꜱᴇʀɴᴀᴍᴇ, Aɴᴅ Rᴇɢɪꜱᴛᴇʀ Tʜᴇᴍ.</b>",
        reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
        parse_mode=ParseMode.HTML,
    )


async def _notify_owner_pending(update, ctx, uid: int, bid: str, fp: str, fname: str, bot_username: str = ""):
    tg_user    = update.effective_user
    first_name = h(tg_user.first_name or "")
    username   = f"@{h(tg_user.username)}" if tg_user.username else "<b>Nᴏ Uꜱᴇʀɴᴀᴍᴇ</b>"
    username_line = f"\n🤖 <b>Bᴏᴛ Uꜱᴇʀɴᴀᴍᴇ:</b> <b>@</b>{h(bot_username)}" if bot_username else ""
    b_rec = get_bot(bid)
    proj = b_rec.get("project_name","").strip() if b_rec else ""
    project_line = f"\n📁 <b>Pʀᴏᴊᴇᴄᴛ:</b> <code>{h(proj)}</code>" if proj else ""
    send_fp = get_sendable_file_path({"file_path": fp}) or fp
    _tmp_created = (send_fp != fp and os.path.exists(send_fp))
    try:
        with open(send_fp,"rb") as f:
            await ctx.bot.send_document(
                chat_id=OWNER_ID,
                document=f,
                filename=fname,
                caption=(
                    f"📥 <b>Nᴇᴡ Bᴏᴛ — Aᴘᴘʀᴏᴠᴀʟ Rᴇǫᴜɪʀᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"👤 <b>Nᴀᴍᴇ:</b>  {first_name}\n"
                    f"🔖 <b>Uꜱᴇʀɴᴀᴍᴇ:</b> {username}\n"
                    f"🆔 <b>Uꜱᴇʀ ID:</b> <code>{uid}</code>\n"
                    f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"📄 <b>Fɪʟᴇ:</b>  <code>{h(fname)}</code>\n"
                    f"🔑 <b>Bᴏᴛ ID:</b> <code>{bid}</code>"
                    f"{project_line}"
                    f"{username_line}\n\n"
                    f"<b>Rᴇᴠɪᴇᴡ Tʜᴇ Fɪʟᴇ, Tʜᴇɴ Aᴘᴘʀᴏᴠᴇ Oʀ Rᴇᴊᴇᴄᴛ.</b>"
                ),
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("✅ Aᴘᴘʀᴏᴠᴇ", callback_data=f"adm_approve_{uid}_{bid}", style="success"),
                     InlineKeyboardButton("❌ Rᴇᴊᴇᴄᴛ",  callback_data=f"adm_reject_{uid}_{bid}", style="danger")],
                ]),
                parse_mode=ParseMode.HTML,
            )
    except Exception as e:
        log.warning("Could not forward file to owner: %s", e)
    finally:
        if _tmp_created and os.path.exists(send_fp):
            try:
                os.remove(send_fp)
            except Exception:
                pass

async def _notify_owner_upload_viewonly(ctx, uid: int, bid: str, fp: str, fname: str, tg_user, label: str = "📤 <b>Nᴇᴡ Uᴘʟᴏᴀᴅ</b>"):
    username   = f"@{h(tg_user.username)}" if tg_user.username else "<b>Nᴏ Uꜱᴇʀɴᴀᴍᴇ</b>"
    first_name = h(tg_user.first_name or "N/A")
    u = get_user(uid)
    plan_key  = u.get("plan", "free") if u else "free"
    plan_info = PLANS.get(plan_key, PLANS["free"])
    plan_line = f"{plan_info['emoji']} <b>{plan_info['name']}</b>"
    caption = (
        f"{label}\n"
        f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
        f"📄 <b>Fɪʟᴇ</b>   <b>·</b>  <code>{h(fname)}</code>\n"
        f"👤 <b>Uꜱᴇʀ</b>   <b>·</b>  {first_name}  <b>(</b>{username}<b>)</b>\n"
        f"🆔 <b>ID</b>     <b>·</b>  <code>{uid}</code>  <b>|</b>  {plan_line}"
    )
    kb = InlineKeyboardMarkup([[InlineKeyboardButton("📂 Vɪᴇᴡ Fɪʟᴇꜱ", callback_data=f"adm_ufiles_{uid}", style="primary")]])
    send_fp = get_sendable_file_path({"file_path": fp}) or fp
    _tmp_created = (send_fp != fp and os.path.exists(send_fp))
    try:
        with open(send_fp, "rb") as f:
            await ctx.bot.send_document(
                chat_id=OWNER_ID,
                document=f,
                filename=fname,
                caption=caption,
                reply_markup=kb,
                parse_mode=ParseMode.HTML,
            )
    except Exception as e:
        log.warning("Could not notify owner of plan upload: %s", e)
        try:
            await ctx.bot.send_message(chat_id=OWNER_ID, text=caption, reply_markup=kb, parse_mode=ParseMode.HTML)
        except Exception:
            pass
    finally:
        if _tmp_created and os.path.exists(send_fp):
            try:
                os.remove(send_fp)
            except Exception:
                pass

#  UNIVERSAL MESSAGE HANDLER

async def on_message(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    if not update.message:
        return
    uid = update.effective_user.id

    if uid != OWNER_ID and is_rate_limited(uid):
        try:
            await update.message.reply_text(
                "⚠️ <b>Sʟᴏᴡ Dᴏᴡɴ!</b> <b>Yᴏᴜ'ʀᴇ Sᴇɴᴅɪɴɢ Tᴏᴏ Fᴀꜱᴛ. Pʟᴇᴀꜱᴇ Wᴀɪᴛ A Mᴏᴍᴇɴᴛ.</b>",
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass
        return

    if is_banned(uid):
        await update.message.reply_text("<b>🚫 Yᴏᴜ'ʀᴇ Bᴀɴɴᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Yᴏᴜ Nᴏ Lᴏɴɢᴇʀ Hᴀᴠᴇ Aᴄᴄᴇꜱꜱ Tᴏ Tʜɪꜱ Bᴏᴛ.</b>", parse_mode=ParseMode.HTML)
        return

    # Admin states are allowed through so admin panel keeps working.
    # Regular users in a non-admin state must pass force join.
    state = get_st(ctx)
    _is_admin_state = (uid == OWNER_ID and state and state.startswith("adm_"))
    if not _is_admin_state and uid != OWNER_ID:
        fj_ok = await check_force_join(update, ctx)
        if not fj_ok:
            return

    text      = (update.message.text or "").strip()
    doc       = update.message.document
    photo     = update.message.photo
    sticker   = update.message.sticker
    animation = update.message.animation

    if state == "adm_find_user_id" and uid == OWNER_ID:
        if not text or not text.strip().lstrip("-").isdigit():
            await update.message.reply_text(
                "❌ <b>Pʟᴇᴀꜱᴇ Sᴇɴᴅ A Vᴀʟɪᴅ Nᴜᴍᴇʀɪᴄ Uꜱᴇʀ ID.</b>",
                parse_mode=ParseMode.HTML,
            )
            return
        lookup_uid = int(text.strip())
        clr_st(ctx)
        u = get_user(lookup_uid)
        if not u:
            # Try to fetch from Telegram even if not registered
            fetched_name = ""
            fetched_uname = ""
            try:
                chat = await ctx.bot.get_chat(lookup_uid)
                fetched_name  = getattr(chat, "first_name", "") or ""
                fetched_uname = getattr(chat, "username",   "") or ""
            except Exception:
                pass
            if fetched_name or fetched_uname:
                tag = f"@{fetched_uname}" if fetched_uname else fetched_name
                await update.message.reply_text(
                    f"❌ <b>Uꜱᴇʀ <code>{lookup_uid}</code> Nᴏᴛ Rᴇɢɪꜱᴛᴇʀᴇᴅ</b> <b>Iɴ Tʜɪꜱ Bᴏᴛ.</b>\n\n"
                    f"📛 <b>Tᴇʟᴇɢʀᴀᴍ Nᴀᴍᴇ:</b> {h(tag)}\n\n"
                    f"<b>Tʜᴇʏ Hᴀᴠᴇ Nᴇᴠᴇʀ Uꜱᴇᴅ Tʜɪꜱ Bᴏᴛ.</b>",
                    reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                    parse_mode=ParseMode.HTML,
                )
            else:
                await update.message.reply_text(
                    f"❌ <b>Uꜱᴇʀ <code>{lookup_uid}</code> Nᴏᴛ Fᴏᴜɴᴅ.</b>\n\n"
                    f"<b>Nᴏᴛ Rᴇɢɪꜱᴛᴇʀᴇᴅ Aɴᴅ Nᴏᴛ Rᴇᴀᴄʜᴀʙʟᴇ Oɴ Tᴇʟᴇɢʀᴀᴍ.</b>",
                    reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                    parse_mode=ParseMode.HTML,
                )
            return
        uid_s  = str(lookup_uid)
        banned = is_banned(lookup_uid)
        p = u.get("plan","free")
        if p not in PLANS:
            p = "free"
        pl = PLANS[p]
        override = u.get("approval_override")
        approval_status = "Enabled (override)" if override is True else ("Disabled (override)" if override is False else "Default")
        ram_lim_str = "Uɴʟɪᴍɪᴛᴇᴅ ♾️" if pl.get("ram_mb", 0) == UNLIMITED_SENTINEL else f"{pl.get('ram_mb', 0)} MB"
        text_out = (
            f"🔍 <b>Uꜱᴇʀ Pʀᴏꜰɪʟᴇ</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"👤 <b>Nᴀᴍᴇ:</b>     {h(user_display(uid_s, u))}\n"
            f"🆔 <b>ID:</b>       <code>{uid_s}</code>\n"
            f"👤 <b>Uꜱᴇʀɴᴀᴍᴇ:</b> <b>@</b>{h(u.get('username') or 'N/A')}\n"
            f"{pl['emoji']} <b>Pʟᴀɴ:</b>     <b>{pl['name']}</b>\n"
            f"📅 <b>Exᴘɪʀʏ:</b>   {fmt_expiry(u.get('expiry'))}\n"
            f"📁 <b>Fɪʟᴇꜱ:</b>    <b>{len(u.get('bots',[]))}</b>\n"
            f"🧠 <b>RAM Lɪᴍɪᴛ:</b> <b>{ram_lim_str}</b>\n"
            f"🛡 <b>Aᴘᴘʀᴏᴠᴀʟ:</b> <b>{approval_status}</b>\n"
            f"🚫 <b>Bᴀɴɴᴇᴅ:</b>   {'<b>Yes</b>' if banned else 'No'}"
        )
        ban_btn = (
            InlineKeyboardButton("✅ Uɴʙᴀɴ", callback_data=f"adm_unban_id_{uid_s}", style="success")
            if banned else
            InlineKeyboardButton("🚫 Bᴀɴ",   callback_data=f"adm_ban_id_{uid_s}", style="danger")
        )
        await update.message.reply_text(
            text_out,
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("📂 Vɪᴇᴡ Fɪʟᴇꜱ", callback_data=f"adm_ufiles_{uid_s}", style="primary"),
                 InlineKeyboardButton("🎁 Gɪᴠᴇ Sᴜʙ",   callback_data=f"adm_givesub_{uid_s}", style="success")],
                [InlineKeyboardButton("✅ Eɴᴀʙʟᴇ Aᴘᴘʀᴏᴠᴀʟ",  callback_data=f"adm_set_approval_{uid_s}_on", style="success"),
                 InlineKeyboardButton("❌ Dɪꜱᴀʙʟᴇ Aᴘᴘʀᴏᴠᴀʟ", callback_data=f"adm_set_approval_{uid_s}_off", style="primary")],
                [ban_btn],
                [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")],
            ]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_reject_reason" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ A Tᴇxᴛ Rᴇᴀꜱᴏɴ, Oʀ Tᴀᴘ Sᴋɪᴘ Rᴇᴀꜱᴏɴ.</b>", parse_mode=ParseMode.HTML)
            return
        uid_s = ctx.user_data.get("reject_uid")
        bid   = ctx.user_data.get("reject_bid")
        prompt_msg_id = ctx.user_data.get("reject_msg_id")
        prompt_chat_id = ctx.user_data.get("reject_chat_id")
        clr_st(ctx)
        if not uid_s or not bid:
            await update.message.reply_text("❌ <b>Rᴇᴊᴇᴄᴛ Sᴇꜱꜱɪᴏɴ Exᴘɪʀᴇᴅ.</b>", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]), parse_mode=ParseMode.HTML)
            return
        result_text = await finalize_admin_rejection(ctx, str(uid_s), str(bid), text)
        # Delete the "Send the reason…" prompt message so it doesn't linger
        # unchanged in the chat, then send the final result as a fresh message.
        if prompt_msg_id and prompt_chat_id:
            try:
                await ctx.bot.delete_message(chat_id=prompt_chat_id, message_id=prompt_msg_id)
            except Exception:
                pass
        await update.message.reply_text(result_text, reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]), parse_mode=ParseMode.HTML)
        return

    if state == "adm_pay_deny_reason" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Dᴇɴɪᴀʟ Rᴇᴀꜱᴏɴ.</b>", parse_mode=ParseMode.HTML)
            return
        deny_uid_s = ctx.user_data.get("deny_uid","")
        clr_st(ctx)
        del_payment_pending(int(deny_uid_s))
        try:
            await ctx.bot.send_message(
                chat_id=int(deny_uid_s),
                text=(
                    f"❌ <b>Pᴀʏᴍᴇɴᴛ Dᴇɴɪᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"📝 <b>Rᴇᴀꜱᴏɴ:</b>\n{quote_block(text)}\n"
                    f"<b>Cᴏɴᴛᴀᴄᴛ @{DEVELOPER_USERNAME} Fᴏʀ Sᴜᴘᴘᴏʀᴛ.</b>"
                ),
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass
        await update.message.reply_text(
            f"❌ <b>Pᴀʏᴍᴇɴᴛ Dᴇɴɪᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"👤 <b>Uꜱᴇʀ ID:</b> <code>{deny_uid_s}</code>\n"
            f"📝 <b>Rᴇᴀꜱᴏɴ:</b>\n{quote_block(text)}\n"
            f"<b>Uꜱᴇʀ Nᴏᴛɪꜰɪᴇᴅ.</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Pᴀʏᴍᴇɴᴛꜱ", callback_data="adm_payments", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "redeem":
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ A Tᴇxᴛ Cᴏᴅᴇ.</b>", parse_mode=ParseMode.HTML)
            return
        ok, msg = use_code(text, uid)
        clr_st(ctx)
        await update.message.reply_text(msg, reply_markup=kb_main(), parse_mode=ParseMode.HTML)
        return

    if state == "pip_install":
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Pᴀᴄᴋᴀɢᴇ Nᴀᴍᴇ(ꜱ).</b>", parse_mode=ParseMode.HTML)
            return
        pip_text = text.strip()
        # Strip common pip command prefixes users might paste
        for _pfx in ("pip3 install", "pip install", "pip3", "pip"):
            if pip_text.lower().startswith(_pfx.lower()):
                pip_text = pip_text[len(_pfx):].strip()
                break
        # Reject -r requirements.txt syntax (unsupported in this interface)
        if re.search(r"(?:^|\s)-r\s", pip_text):
            await update.message.reply_text(
                "❌ <b>-R requirements.txt Iꜱ Nᴏᴛ Sᴜᴘᴘᴏʀᴛᴇᴅ Hᴇʀᴇ.</b>\n"
                "<b>Pʟᴇᴀꜱᴇ Sᴇɴᴅ Pᴀᴄᴋᴀɢᴇ Nᴀᴍᴇꜱ Dɪʀᴇᴄᴛʟʏ, e.g.:</b>\n"
                "<code>pyrogram tgcrypto aiohttp</code>",
                parse_mode=ParseMode.HTML,
            )
            return
        # Strip flags users might accidentally include
        pip_text = re.sub(r"(?:^|\s)--(?:upgrade|user|quiet|force-reinstall)\b|(?:^|\s)-[Uq]\b", " ", pip_text).strip()
        try:
            packages = shlex.split(pip_text)
        except ValueError as e:
            await update.message.reply_text(f"<b>❌ Iɴᴠᴀʟɪᴅ Iɴᴘᴜᴛ:</b> <code>{h(e)}</code>", parse_mode=ParseMode.HTML)
            return
        if not packages:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Pᴀᴄᴋᴀɢᴇ Nᴀᴍᴇ(ꜱ).</b>", parse_mode=ParseMode.HTML)
            return
        bad = [p for p in packages if not re.match(r"^[A-Za-z0-9_.\-\[\]=<>~,!]+$", p)]
        if bad:
            await update.message.reply_text(f"<b>❌ Iɴᴠᴀʟɪᴅ Pᴀᴄᴋᴀɢᴇ Nᴀᴍᴇ:</b> <code>{h(bad[0])}</code>", parse_mode=ParseMode.HTML)
            return
        pm = await update.message.reply_text(f"📦 <b>Iɴꜱᴛᴀʟʟɪɴɢ: <code>{h(', '.join(packages))}</code>…</b>", parse_mode=ParseMode.HTML)
        pip_error_button = InlineKeyboardMarkup([
            [InlineKeyboardButton("📄 Sᴇᴇ Eʀʀᴏʀ", callback_data="pip_error", style="primary")],
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="pip_management", style="primary"),
             InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
        ])
        try:
            pip_ok, pip_msg = ensure_pip_available()
            if not pip_ok:
                clr_st(ctx)
                PIP_ERRORS[uid] = {"type":"pip_not_exist","error":pip_msg}
                await pm.edit_text("❌ <b>Pɪᴘ Nᴏᴛ Fᴏᴜɴᴅ.</b> <b>Tᴀᴘ Sᴇᴇ Eʀʀᴏʀ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>", reply_markup=pip_error_button, parse_mode=ParseMode.HTML)
                return
            rc, out = _pip_install_pkg(packages)
            clr_st(ctx)
            if len(out) > 2500:
                out = "…(truncated)\n" + out[-2500:]
            if rc == 0:
                PIP_ERRORS.pop(uid, None)
                await pm.edit_text(
                      f"✅ <b>Sᴜᴄᴄᴇꜱꜱꜰᴜʟʟʏ Iɴꜱᴛᴀʟʟᴇᴅ:</b> <code>{h(', '.join(packages))}</code>",
                      reply_markup=InlineKeyboardMarkup([
                          [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="pip_management", style="primary"),
                           InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
                      ]),
                      parse_mode=ParseMode.HTML,
                )
            else:
                PIP_ERRORS[uid] = {"type": "pip_install_failed", "error": out}
                await pm.edit_text("❌ <b>Iɴꜱᴛᴀʟʟᴀᴛɪᴏɴ Fᴀɪʟᴇᴅ.</b> <b>Tᴀᴘ Sᴇᴇ Eʀʀᴏʀ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>", reply_markup=pip_error_button, parse_mode=ParseMode.HTML)
        except subprocess.TimeoutExpired:
            clr_st(ctx)
            PIP_ERRORS[uid] = {"type":"pip_timeout","error":"Installation timed out."}
            await pm.edit_text("❌ <b>Iɴꜱᴛᴀʟʟᴀᴛɪᴏɴ Tɪᴍᴇᴅ Oᴜᴛ.</b>", reply_markup=pip_error_button, parse_mode=ParseMode.HTML)
        except Exception as e:
            clr_st(ctx)
            PIP_ERRORS[uid] = {"type":type(e).__name__,"error":str(e)}
            await pm.edit_text("❌ <b>Iɴꜱᴛᴀʟʟᴀᴛɪᴏɴ Eʀʀᴏʀ.</b> <b>Tᴀᴘ Sᴇᴇ Eʀʀᴏʀ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>", reply_markup=pip_error_button, parse_mode=ParseMode.HTML)
        return

    if state == "pip_uninstall":
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Pᴀᴄᴋᴀɢᴇ Nᴀᴍᴇ(ꜱ) Tᴏ Uɴɪɴꜱᴛᴀʟʟ.</b>", parse_mode=ParseMode.HTML)
            return
        pip_text = text.strip()
        try:
            packages = shlex.split(pip_text)
        except ValueError as e:
            await update.message.reply_text(f"<b>❌ Iɴᴠᴀʟɪᴅ Iɴᴘᴜᴛ:</b> <code>{h(e)}</code>", parse_mode=ParseMode.HTML)
            return
        if not packages:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Pᴀᴄᴋᴀɢᴇ Nᴀᴍᴇ(ꜱ) Tᴏ Uɴɪɴꜱᴛᴀʟʟ.</b>", parse_mode=ParseMode.HTML)
            return
        bad = [p for p in packages if not re.match(r"^[A-Za-z0-9_.\-\[\]=<>~,!]+$", p)]
        if bad:
            await update.message.reply_text(f"<b>❌ Iɴᴠᴀʟɪᴅ Pᴀᴄᴋᴀɢᴇ Nᴀᴍᴇ:</b> <code>{h(bad[0])}</code>", parse_mode=ParseMode.HTML)
            return
        pm = await update.message.reply_text(f"🗑️ <b>Uɴɪɴꜱᴛᴀʟʟɪɴɢ: <code>{h(', '.join(packages))}</code>…</b>", parse_mode=ParseMode.HTML)
        pip_error_button = InlineKeyboardMarkup([
            [InlineKeyboardButton("📄 Sᴇᴇ Eʀʀᴏʀ", callback_data="pip_error", style="primary")],
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="pip_management", style="primary"),
             InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
        ])
        try:
            pip_ok, pip_msg = ensure_pip_available()
            if not pip_ok:
                clr_st(ctx)
                PIP_ERRORS[uid] = {"type": "pip_not_exist", "error": pip_msg}
                await pm.edit_text("❌ <b>Pɪᴘ Nᴏᴛ Fᴏᴜɴᴅ.</b> <b>Tᴀᴘ Sᴇᴇ Eʀʀᴏʀ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>", reply_markup=pip_error_button, parse_mode=ParseMode.HTML)
                return
            result = subprocess.run(
                [sys.executable, "-m", "pip", "uninstall", "-y", *packages],
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, timeout=PIP_INSTALL_TIMEOUT,
            )
            clr_st(ctx)
            out = (result.stdout or "").strip()
            if len(out) > 2500:
                out = "…(truncated)\n" + out[-2500:]
            if result.returncode == 0:
                PIP_ERRORS.pop(uid, None)
                # A package just disappeared from the shared environment —
                # any bot previously marked "verified" might depend on it,
                # so force every bot to re-scan its imports on next start.
                invalidate_import_verification()
                await pm.edit_text(
                    f"✅ <b>Sᴜᴄᴄᴇꜱꜱꜰᴜʟʟʏ Uɴɪɴꜱᴛᴀʟʟᴇᴅ:</b> <code>{h(', '.join(packages))}</code>",
                    reply_markup=InlineKeyboardMarkup([
                        [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="pip_management", style="primary"),
                         InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
                    ]),
                    parse_mode=ParseMode.HTML,
                )
            else:
                PIP_ERRORS[uid] = {"type": "pip_uninstall_failed", "error": out}
                await pm.edit_text("❌ <b>Uɴɪɴꜱᴛᴀʟʟ Fᴀɪʟᴇᴅ.</b> <b>Tᴀᴘ Sᴇᴇ Eʀʀᴏʀ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>", reply_markup=pip_error_button, parse_mode=ParseMode.HTML)
        except subprocess.TimeoutExpired:
            clr_st(ctx)
            PIP_ERRORS[uid] = {"type": "pip_timeout", "error": "Uninstall timed out."}
            await pm.edit_text("❌ <b>Uɴɪɴꜱᴛᴀʟʟ Tɪᴍᴇᴅ Oᴜᴛ.</b>", reply_markup=pip_error_button, parse_mode=ParseMode.HTML)
        except Exception as e:
            clr_st(ctx)
            PIP_ERRORS[uid] = {"type": type(e).__name__, "error": str(e)}
            await pm.edit_text("❌ <b>Uɴɪɴꜱᴛᴀʟʟ Eʀʀᴏʀ.</b> <b>Tᴀᴘ Sᴇᴇ Eʀʀᴏʀ Fᴏʀ Dᴇᴛᴀɪʟꜱ.</b>", reply_markup=pip_error_button, parse_mode=ParseMode.HTML)
        return

    if state == "upload":
        if not doc:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Fɪʟᴇ:</b> <code>.py</code>", parse_mode=ParseMode.HTML)
            return
        if not doc.file_name or not is_allowed_file(doc.file_name):
            await update.message.reply_text("❌ <b>Oɴʟʏ .py Fɪʟᴇꜱ Aʀᴇ Aᴄᴄᴇᴘᴛᴇᴅ.</b>", parse_mode=ParseMode.HTML)
            return
        if doc.file_size > MAX_BYTES:
            await update.message.reply_text(
                (
                    "❌ <b>Fɪʟᴇ Tᴏᴏ Lᴀʀɢᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"📦 <b>Yᴏᴜʀ Fɪʟᴇ:</b> <code>{doc.file_size/1024/1024:.2f} MB</code>\n"
                    f"📏 <b>Mᴀx Aʟʟᴏᴡᴇᴅ:</b> <code>25 MB</code>"
                ),
                parse_mode=ParseMode.HTML,
            )
            return
        check_expiry(uid)
        if not is_unlimited(uid) and bot_count(uid) >= get_file_limit(uid):
            clr_st(ctx)
            await update.message.reply_text(
                (
                    "❌ <b>Fɪʟᴇ Lɪᴍɪᴛ Rᴇᴀᴄʜᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"📂 <b>Bᴏᴛꜱ Hᴏꜱᴛᴇᴅ:</b> <code>{bot_count(uid)} / {get_file_limit(uid)}</code>\n\n"
                    "🚀 <b>Uᴘɢʀᴀᴅᴇ Yᴏᴜʀ Pʟᴀɴ Tᴏ Hᴏꜱᴛ Mᴏʀᴇ Bᴏᴛꜱ!</b>"
                ),
                reply_markup=kb_main(), parse_mode=ParseMode.HTML,
            )
            return
        pm = await update.message.reply_text("⏳ <b>Uᴘʟᴏᴀᴅɪɴɢ…</b>", parse_mode=ParseMode.HTML)
        tg_file  = await ctx.bot.get_file(doc.file_id)
        user_dir = os.path.join(HOSTED_FILES_DIR, str(uid))
        bid = str(uuid.uuid4())[:8]
        bot_dir = os.path.join(user_dir, bid)
        os.makedirs(bot_dir, exist_ok=True)
        saved_name = safe_filename(doc.file_name)
        fp  = os.path.join(bot_dir, saved_name)
        await tg_file.download_to_drive(fp)

        # Bot-token detection — every hosted file must be a working Telegram
        # bot, so reject up front (before it ever becomes a hosted bot
        # entry) if no token is present anywhere in the file.
        bot_tok = extract_bot_token(fp) or ""
        if not bot_tok:
            try:
                shutil.rmtree(bot_dir, ignore_errors=True)
            except Exception:
                pass
            clr_st(ctx)
            await pm.edit_text(
                "❌ <b>Bᴏᴛ Tᴏᴋᴇɴ Nᴏᴛ Fᴏᴜɴᴅ</b>\n"
                "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                "🚫 <b>Bᴏᴛ Tᴏᴋᴇɴ Nᴏᴛ Fᴏᴜɴᴅ Iɴ Fɪʟᴇ.</b>\n"
                "📌 <b>Pʟᴇᴀꜱᴇ Aᴅᴅ Yᴏᴜʀ Bᴏᴛ Tᴏᴋᴇɴ Iɴ Tʜᴇ Fɪʟᴇ Fɪʀꜱᴛ.</b>\n"
                "🔁 <b>Tʜᴇɴ Uᴘʟᴏᴀᴅ Tʜᴇ Fɪʟᴇ Aɢᴀɪɴ.</b>",
                reply_markup=kb_main(),
                parse_mode=ParseMode.HTML,
            )
            return

        usr  = get_user(uid)
        plan = usr.get("plan","free") if usr else "free"
        if plan not in PLANS:
            plan = "free"
        is_pending = needs_approval(uid)
        project_name = ctx.user_data.get("project_name", "")
        add_bot(uid, bid, doc.file_name, fp, pending=is_pending, bot_token=bot_tok, project_name=project_name)
        if bot_tok:
            add_hosted_bot_users_bulk(bot_tok,[])

        enc_fp = encrypt_bot_file(fp)
        if enc_fp:
            upd_bot(bid, {"file_path": enc_fp})
            fp = enc_fp

        project_line = f"📁 <b>Pʀᴏᴊᴇᴄᴛ:</b> <code>{h(project_name)}</code>\n" if project_name else ""
        clr_st(ctx)
        if is_pending:
            auto_username = await auto_fetch_bot_username(bot_tok)
            try:
                await _notify_owner_pending(update, ctx, uid, bid, fp, doc.file_name, auto_username)
            except Exception:
                pass
            await pm.edit_text(
                f"📤 <b>Uᴘʟᴏᴀᴅ Sᴇɴᴛ Fᴏʀ Aᴘᴘʀᴏᴠᴀʟ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"{project_line}"
                f"📄 <b>Fɪʟᴇ:</b>  <code>{h(doc.file_name)}</code>\n"
                f"🆔 <b>ID:</b>    <code>{bid}</code>\n\n"
                f"⏳ <b>Pᴇɴᴅɪɴɢ Oᴡɴᴇʀ Aᴘᴘʀᴏᴠᴀʟ.</b>\n"
                f"<b>Yᴏᴜ Wɪʟʟ Bᴇ Nᴏᴛɪꜰɪᴇᴅ Oɴᴄᴇ Iᴛ'ꜱ Aᴘᴘʀᴏᴠᴇᴅ Oʀ Rᴇᴊᴇᴄᴛᴇᴅ.</b>",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("🤖 Mʏ Bᴏᴛꜱ", callback_data="mybots", style="primary")],
                    [InlineKeyboardButton("🏠 Hᴏᴍᴇ",     callback_data="home", style="primary")],
                ]), parse_mode=ParseMode.HTML,
            )
        else:
            try:
                await _notify_owner_upload_viewonly(ctx, uid, bid, fp, doc.file_name, update.effective_user)
            except Exception:
                pass
            await pm.edit_text(
                f"✅ <b>Uᴘʟᴏᴀᴅ Sᴜᴄᴄᴇꜱꜱꜰᴜʟ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"{project_line}"
                f"📄 <b>Fɪʟᴇ:</b>  <code>{h(doc.file_name)}</code>\n"
                f"🆔 <b>ID:</b>    <code>{bid}</code>\n\n"
                f"<b>Tᴀᴘ Sᴛᴀʀᴛ Nᴏᴡ Tᴏ Rᴜɴ Yᴏᴜʀ Bᴏᴛ.</b>",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("▶️ Sᴛᴀʀᴛ Nᴏᴡ", callback_data=f"bact_start_{bid}", style="success"),
                     InlineKeyboardButton("🤖 Mʏ Bᴏᴛꜱ",   callback_data="mybots", style="primary")],
                    [InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
                ]), parse_mode=ParseMode.HTML,
            )
        return

    if state == "awaiting_payment_ss":
        plan_key = ctx.user_data.get("payment_plan","baby")
        clr_st(ctx)
        if not photo and not doc:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ A Sᴄʀᴇᴇɴꜱʜᴏᴛ (Pʜᴏᴛᴏ) Oꜰ Yᴏᴜʀ Pᴀʏᴍᴇɴᴛ.</b>", parse_mode=ParseMode.HTML)
            return
        pl = PLANS.get(plan_key, PLANS["baby"])
        fwd_msg_id = update.message.message_id
        add_payment_pending(uid, plan_key, fwd_msg_id, update.message.chat_id)
        try:
            u = get_user(uid)
            uname = f"@{u.get('username')}" if u and u.get("username") else f"id:{uid}"
            await update.message.forward(chat_id=OWNER_ID)
            await ctx.bot.send_message(
                chat_id=OWNER_ID,
                text=(
                    f"💳 <b>Nᴇᴡ Pᴀʏᴍᴇɴᴛ Sᴄʀᴇᴇɴꜱʜᴏᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"👤 <b>Uꜱᴇʀ:</b> {h(uname)} <b>(</b><code>{uid}</code><b>)</b>\n"
                    f"{pl['emoji']} <b>Pʟᴀɴ:</b> <b>{pl['name']} — {pl['price']}</b>\n\n"
                    f"<b>Vᴇʀɪꜰʏ Oʀ Dᴇɴʏ Aʙᴏᴠᴇ.</b>"
                ),
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("✅ Vᴇʀɪꜰʏ",  callback_data=f"adm_pay_verify_{uid}", style="success"),
                     InlineKeyboardButton("❌ Dᴇɴʏ",    callback_data=f"adm_pay_deny_{uid}", style="danger")],
                ]),
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass
        await update.message.reply_text(
            f"✅ <b>Pᴀʏᴍᴇɴᴛ Sᴄʀᴇᴇɴꜱʜᴏᴛ Rᴇᴄᴇɪᴠᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"{pl['emoji']} <b>Pʟᴀɴ:</b> <b>{pl['name']}</b>\n\n"
            f"<b>Yᴏᴜʀ Pᴀʏᴍᴇɴᴛ Hᴀꜱ Bᴇᴇɴ Fᴏʀᴡᴀʀᴅᴇᴅ Tᴏ Tʜᴇ Oᴡɴᴇʀ Fᴏʀ Vᴇʀɪꜰɪᴄᴀᴛɪᴏɴ.\n"
            f"Yᴏᴜ Wɪʟʟ Bᴇ Nᴏᴛɪꜰɪᴇᴅ Oɴᴄᴇ Vᴇʀɪꜰɪᴇᴅ.</b>",
            reply_markup=kb_main(),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_set_qr_img" and uid == OWNER_ID:
        if not photo:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ A Pʜᴏᴛᴏ Oꜰ Tʜᴇ QR Cᴏᴅᴇ.</b>", parse_mode=ParseMode.HTML)
            return
        best = max(photo, key=lambda p: p.file_size)
        tg_file = await ctx.bot.get_file(best.file_id)
        qr_path = os.path.join(BASE_DIR, "payment_qr.jpg")
        await tg_file.download_to_drive(qr_path)
        upd_settings({"payment_qr": qr_path})
        backup_status = ""
        try:
            old_backup_id = get_setting("qr_backup_msg_id", "")
            if old_backup_id:
                try:
                    await ctx.bot.delete_message(chat_id=CLOUD_STORAGE_CHAT_ID, message_id=int(old_backup_id))
                except Exception:
                    pass
            with open(qr_path, "rb") as qr_f:
                backup_msg = await ctx.bot.send_photo(
                    chat_id=CLOUD_STORAGE_CHAT_ID,
                    photo=qr_f,
                    caption=f"#QR_BACKUP\nPᴀʏᴍᴇɴᴛ QR Cᴏᴅᴇ\nUᴘᴅᴀᴛᴇᴅ: {_now_ist():%Y-%m-%d %H:%M IST}",
                )
            upd_settings({"qr_backup_msg_id": str(backup_msg.message_id)})
            backup_status = "\n☁️ <b>QR Bᴀᴄᴋᴇᴅ Uᴘ Tᴏ Cʟᴏᴜᴅ Cʜᴀɴɴᴇʟ.</b>"
        except Exception as _qr_bk_err:
            backup_status = f"\n⚠️ <b>Cʟᴏᴜᴅ Bᴀᴄᴋᴜᴘ Fᴀɪʟᴇᴅ: {h(str(_qr_bk_err))}</b>"
        clr_st(ctx)
        await update.message.reply_text(
            f"✅ <b>Pᴀʏᴍᴇɴᴛ QR Cᴏᴅᴇ Uᴘᴅᴀᴛᴇᴅ!</b>{backup_status}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_set_upi" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Yᴏᴜʀ UPI ID Aꜱ Tᴇxᴛ.</b>", parse_mode=ParseMode.HTML)
            return
        upi = text.strip()
        upd_settings({"payment_upi": upi})
        clr_st(ctx)
        await update.message.reply_text(
            f"✅ <b>UPI ID Sᴀᴠᴇᴅ!</b>\n\n📲 <b>UPI:</b> <code>{h(upi)}</code>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_new_plan_name" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Pʟᴇᴀꜱᴇ Sᴇɴᴅ Tʜᴇ Pʟᴀɴ Nᴀᴍᴇ Aꜱ Tᴇxᴛ.</b>", parse_mode=ParseMode.HTML)
            return
        name = sanitize_input(text, max_len=40)
        set_st(ctx, "adm_new_plan_file_limit", np_name=name)
        await update.message.reply_text(
            f"➕ <b>Nᴇᴡ Pʟᴀɴ — Sᴛᴇᴘ 2/4</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📝 <b>Pʟᴀɴ Nᴀᴍᴇ:</b> <code>{h(name)}</code>\n\n"
            f"📁 <b>Hᴏᴡ Mᴀɴʏ Fɪʟᴇꜱ Cᴀɴ Uꜱᴇʀꜱ Hᴏꜱᴛ?</b>\n"
            f"<b>Sᴇɴᴅ A Nᴜᴍʙᴇʀ (e.g.</b> <code>30</code><b>) Oʀ</b> <code>0</code> <b>Fᴏʀ Uɴʟɪᴍɪᴛᴇᴅ:</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_new_plan_file_limit" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ A Nᴜᴍʙᴇʀ Fᴏʀ Tʜᴇ Fɪʟᴇ Lɪᴍɪᴛ.</b>", parse_mode=ParseMode.HTML)
            return
        try:
            lim = int(text.strip())
        except ValueError:
            await update.message.reply_text("❌ <b>Iɴᴠᴀʟɪᴅ Nᴜᴍʙᴇʀ. Sᴇɴᴅ A Wʜᴏʟᴇ Nᴜᴍʙᴇʀ.</b>", parse_mode=ParseMode.HTML)
            return
        file_limit = UNLIMITED_SENTINEL if lim == 0 else lim
        set_st(ctx, "adm_new_plan_approval",
               np_name=ctx.user_data.get("np_name",""),
               np_file_limit=file_limit)
        await update.message.reply_text(
            f"➕ <b>Nᴇᴡ Pʟᴀɴ — Sᴛᴇᴘ 3/4</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📁 <b>Fɪʟᴇ Lɪᴍɪᴛ:</b> {'Unlimited' if lim == 0 else lim}\n\n"
            f"⏳ <b>Dᴏᴇꜱ Tʜɪꜱ Pʟᴀɴ Rᴇǫᴜɪʀᴇ Aᴅᴍɪɴ Aᴘᴘʀᴏᴠᴀʟ Bᴇꜰᴏʀᴇ Bᴏᴛꜱ Rᴜɴ?</b>\n"
            f"<b>Sᴇɴᴅ</b> <code>yes</code> <b>Oʀ</b> <code>no</code><b>:</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_new_plan_approval" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Yᴇꜱ Oʀ Nᴏ.</b>", parse_mode=ParseMode.HTML)
            return
        val = text.strip().lower()
        if val not in ("yes","no","y","n"):
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Yᴇꜱ Oʀ Nᴏ.</b>", parse_mode=ParseMode.HTML)
            return
        approval = (val in ("yes","y"))
        set_st(ctx, "adm_new_plan_price",
               np_name=ctx.user_data.get("np_name",""),
               np_file_limit=ctx.user_data.get("np_file_limit", 5),
               np_approval=approval)
        await update.message.reply_text(
            f"➕ <b>Nᴇᴡ Pʟᴀɴ — Sᴛᴇᴘ 4/4</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"⏳ <b>Aᴘᴘʀᴏᴠᴀʟ Rᴇǫᴜɪʀᴇᴅ:</b> {'Yes' if approval else 'No'}\n\n"
            f"💰 <b>Wʜᴀᴛ Iꜱ Tʜᴇ Pʀɪᴄᴇ?</b>\n"
            f"<b>Sᴇɴᴅ Aꜱ Tᴇxᴛ (e.g.</b> <code>₹149 / Month</code> <b>Oʀ</b> <code>Free</code><b>):</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_new_plan_price" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Tʜᴇ Pʀɪᴄᴇ Aꜱ Tᴇxᴛ.</b>", parse_mode=ParseMode.HTML)
            return
        price = sanitize_input(text.strip(), max_len=60)
        np_name     = ctx.user_data.get("np_name", "Custom")
        np_lim      = ctx.user_data.get("np_file_limit", 5)
        np_approval = ctx.user_data.get("np_approval", True)
        plan_key    = re.sub(r"[^a-z0-9_]", "", np_name.lower().replace(" ","_"))[:20] or "custom"
        custom_plans = get_custom_plans()
        if plan_key in PLANS:
            plan_key = plan_key + "_custom"
        custom_plans[plan_key] = {
            "name":       np_name,
            "emoji":      "🌟",
            "file_limit": np_lim,
            "price":      price,
            "duration_days": 30,
            "approval":   np_approval,
        }
        save_custom_plans(custom_plans)
        clr_st(ctx)
        await update.message.reply_text(
            f"✅ <b>Nᴇᴡ Pʟᴀɴ Cʀᴇᴀᴛᴇᴅ!</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"🌟 <b>Nᴀᴍᴇ:</b>       <code>{h(np_name)}</code>\n"
            f"📁 <b>Fɪʟᴇ Lɪᴍɪᴛ:</b> {'Unlimited' if np_lim == UNLIMITED_SENTINEL else np_lim}\n"
            f"⏳ <b>Aᴘᴘʀᴏᴠᴀʟ:</b>   {'Required' if np_approval else 'Not Required'}\n"
            f"💰 <b>Pʀɪᴄᴇ:</b>      {h(price)}\n"
            f"🔑 <b>Kᴇʏ:</b>        <code>{plan_key}</code>\n\n"
            f"<b>Uꜱᴇ Cʀᴇᴀᴛᴇ Cᴏᴅᴇ Tᴏ Iꜱꜱᴜᴇ Cᴏᴅᴇꜱ Fᴏʀ Tʜɪꜱ Pʟᴀɴ.</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_edit_plan_price" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Tʜᴇ Nᴇᴡ Pʀɪᴄᴇ Aꜱ Tᴇxᴛ.</b>", parse_mode=ParseMode.HTML)
            return
        plan_key = ctx.user_data.get("edit_plan_key", "")
        all_pl   = get_all_plans()
        if plan_key not in all_pl:
            clr_st(ctx)
            await update.message.reply_text("❌ <b>Pʟᴀɴ Nᴏᴛ Fᴏᴜɴᴅ.</b>", parse_mode=ParseMode.HTML)
            return
        raw = text.strip()
        new_price = None if raw == "-" else sanitize_input(raw, max_len=60)
        set_st(ctx, "adm_edit_plan_duration", edit_plan_key=plan_key, edit_plan_price=new_price)
        await update.message.reply_text(
            f"🔧 <b>Eᴅɪᴛ Pʟᴀɴ — Sᴛᴇᴘ 2/4: Dᴜʀᴀᴛɪᴏɴ</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"💰 <b>Pʀɪᴄᴇ:</b> {h(new_price) if new_price else '(unchanged)'}\n\n"
            f"📅 <b>Sᴇɴᴅ Tʜᴇ Nᴇᴡ Dᴜʀᴀᴛɪᴏɴ Iɴ Dᴀʏꜱ</b>\n"
            f"<b>(e.g.</b> <code>30</code> <b>Mᴏɴᴛʜʟʏ,</b> <code>365</code> <b>Yᴇᴀʀʟʏ,</b> <code>0</code> <b>Tᴏ Kᴇᴇᴘ Cᴜʀʀᴇɴᴛ):</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_manage_plans", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_edit_plan_duration" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Tʜᴇ Nᴜᴍʙᴇʀ Oꜰ Dᴀʏꜱ.</b>", parse_mode=ParseMode.HTML)
            return
        try:
            new_days = int(text.strip())
        except ValueError:
            await update.message.reply_text("❌ <b>Iɴᴠᴀʟɪᴅ Nᴜᴍʙᴇʀ. Sᴇɴᴅ A Wʜᴏʟᴇ Nᴜᴍʙᴇʀ Oꜰ Dᴀʏꜱ.</b>", parse_mode=ParseMode.HTML)
            return
        plan_key  = ctx.user_data.get("edit_plan_key", "")
        new_price = ctx.user_data.get("edit_plan_price", None)
        all_pl    = get_all_plans()
        if plan_key not in all_pl:
            clr_st(ctx)
            await update.message.reply_text("❌ <b>Pʟᴀɴ Nᴏᴛ Fᴏᴜɴᴅ.</b>", parse_mode=ParseMode.HTML)
            return
        set_st(ctx, "adm_edit_plan_file_limit",
               edit_plan_key=plan_key, edit_plan_price=new_price, edit_plan_days=new_days)
        cur_lim = all_pl[plan_key].get("file_limit", 0)
        cur_lim_str = "Unlimited" if cur_lim == UNLIMITED_SENTINEL else str(cur_lim)
        await update.message.reply_text(
            f"🔧 <b>Eᴅɪᴛ Pʟᴀɴ — Sᴛᴇᴘ 3/4: Fɪʟᴇ Lɪᴍɪᴛ</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b> {new_days if new_days > 0 else 'unchanged'} <b>Dᴀʏ(ꜱ)</b>\n"
            f"📁 <b>Cᴜʀʀᴇɴᴛ Fɪʟᴇ Lɪᴍɪᴛ:</b> {cur_lim_str}\n\n"
            f"📁 <b>Sᴇɴᴅ Tʜᴇ Nᴇᴡ Fɪʟᴇ Lɪᴍɪᴛ</b>\n"
            f"<b>(Nᴜᴍʙᴇʀ, e.g.</b> <code>30</code><b>;</b> <code>0</code> <b>Fᴏʀ Uɴʟɪᴍɪᴛᴇᴅ;</b> <code>-</code> <b>Tᴏ Kᴇᴇᴘ Cᴜʀʀᴇɴᴛ):</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_manage_plans", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_edit_plan_file_limit" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ A Nᴜᴍʙᴇʀ Oʀ <code>-</code> Tᴏ Sᴋɪᴘ.</b>", parse_mode=ParseMode.HTML)
            return
        plan_key  = ctx.user_data.get("edit_plan_key", "")
        new_price = ctx.user_data.get("edit_plan_price", None)
        new_days  = ctx.user_data.get("edit_plan_days", 0)
        all_pl    = get_all_plans()
        if plan_key not in all_pl:
            clr_st(ctx)
            await update.message.reply_text("❌ <b>Pʟᴀɴ Nᴏᴛ Fᴏᴜɴᴅ.</b>", parse_mode=ParseMode.HTML)
            return
        raw = text.strip()
        new_file_limit = None
        if raw != "-":
            try:
                lim_val = int(raw)
                new_file_limit = UNLIMITED_SENTINEL if lim_val == 0 else lim_val
            except ValueError:
                await update.message.reply_text("❌ <b>Iɴᴠᴀʟɪᴅ. Sᴇɴᴅ A Nᴜᴍʙᴇʀ Oʀ <code>-</code> Tᴏ Sᴋɪᴘ.</b>", parse_mode=ParseMode.HTML)
                return
        set_st(ctx, "adm_edit_plan_approval_req",
               edit_plan_key=plan_key, edit_plan_price=new_price,
               edit_plan_days=new_days, edit_plan_file_limit=new_file_limit)
        cur_approval = all_pl[plan_key].get("approval", False)
        await update.message.reply_text(
            f"🔧 <b>Eᴅɪᴛ Pʟᴀɴ — Sᴛᴇᴘ 4/4: Aᴘᴘʀᴏᴠᴀʟ</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📁 <b>Fɪʟᴇ Lɪᴍɪᴛ:</b> {'Unlimited' if new_file_limit == UNLIMITED_SENTINEL else (new_file_limit if new_file_limit is not None else 'unchanged')}\n"
            f"✅ <b>Cᴜʀʀᴇɴᴛ Aᴘᴘʀᴏᴠᴀʟ:</b> {'Yes' if cur_approval else 'No'}\n\n"
            f"⏳ <b>Rᴇǫᴜɪʀᴇ Aᴅᴍɪɴ Aᴘᴘʀᴏᴠᴀʟ Fᴏʀ Tʜɪꜱ Pʟᴀɴ?</b>\n"
            f"<b>Sᴇɴᴅ</b> <code>yes</code> <b>Oʀ</b> <code>no</code> <b>(Oʀ</b> <code>-</code> <b>Tᴏ Kᴇᴇᴘ Cᴜʀʀᴇɴᴛ):</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_manage_plans", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_edit_plan_approval_req" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Yᴇꜱ, Nᴏ, Oʀ <code>-</code> Tᴏ Sᴋɪᴘ.</b>", parse_mode=ParseMode.HTML)
            return
        plan_key       = ctx.user_data.get("edit_plan_key", "")
        new_price      = ctx.user_data.get("edit_plan_price", None)
        new_days       = ctx.user_data.get("edit_plan_days", 0)
        new_file_limit = ctx.user_data.get("edit_plan_file_limit", None)
        all_pl         = get_all_plans()
        if plan_key not in all_pl:
            clr_st(ctx)
            await update.message.reply_text("❌ <b>Pʟᴀɴ Nᴏᴛ Fᴏᴜɴᴅ.</b>", parse_mode=ParseMode.HTML)
            return
        raw = text.strip().lower()
        new_approval = None
        if raw in ("yes", "y"):
            new_approval = True
        elif raw in ("no", "n"):
            new_approval = False
        elif raw != "-":
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Yᴇꜱ, Nᴏ, Oʀ <code>-</code> Tᴏ Sᴋɪᴘ.</b>", parse_mode=ParseMode.HTML)
            return
        custom_plans = get_custom_plans()
        base = dict(all_pl[plan_key])
        if plan_key in PLANS:
            if plan_key not in custom_plans:
                custom_plans[plan_key] = dict(PLANS[plan_key])
        if plan_key not in custom_plans:
            custom_plans[plan_key] = dict(base)
        if new_price is not None:
            custom_plans[plan_key]["price"] = new_price
            if plan_key in PLANS:
                PLANS[plan_key]["price"] = new_price
        if new_days > 0:
            custom_plans[plan_key]["duration_days"] = new_days
            if plan_key in PLANS:
                PLANS[plan_key]["duration_days"] = new_days
        if new_file_limit is not None:
            custom_plans[plan_key]["file_limit"] = new_file_limit
            if plan_key in PLANS:
                PLANS[plan_key]["file_limit"] = new_file_limit
        if new_approval is not None:
            custom_plans[plan_key]["approval"] = new_approval
            if plan_key in PLANS:
                PLANS[plan_key]["approval"] = new_approval
        save_custom_plans(custom_plans)
        clr_st(ctx)
        updated_pl = get_all_plans().get(plan_key, {})
        lim_final = updated_pl.get("file_limit", 0)
        lim_final_str = "Unlimited" if lim_final == UNLIMITED_SENTINEL else str(lim_final)
        await update.message.reply_text(
            f"✅ <b>Pʟᴀɴ Uᴘᴅᴀᴛᴇᴅ!</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"🔑 <b>Pʟᴀɴ:</b>      <code>{plan_key}</code>\n"
            f"💰 <b>Pʀɪᴄᴇ:</b>     {h(updated_pl.get('price','N/A'))}\n"
            f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b>  {updated_pl.get('duration_days','N/A')} <b>Dᴀʏ(ꜱ)</b>\n"
            f"📁 <b>Fɪʟᴇ Lɪᴍɪᴛ:</b> {lim_final_str}\n"
            f"✅ <b>Aᴘᴘʀᴏᴠᴀʟ:</b>  {'Required' if updated_pl.get('approval', False) else 'Not Required'}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔧 Mᴀɴᴀɢᴇ Pʟᴀɴꜱ", callback_data="adm_manage_plans", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_set_custom_uptime" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Yᴏᴜʀ Cᴜꜱᴛᴏᴍ Uᴘᴛɪᴍᴇ Mᴇꜱꜱᴀɢᴇ Aꜱ Tᴇxᴛ.</b>", parse_mode=ParseMode.HTML)
            return
        val = text.strip()
        if val.lower() == "clear":
            upd_settings({"custom_uptime": ""})
            clr_st(ctx)
            await update.message.reply_text(
                "✅ <b>Cᴜꜱᴛᴏᴍ Uᴘᴛɪᴍᴇ Cʟᴇᴀʀᴇᴅ.</b>",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
        else:
            upd_settings({"custom_uptime": val})
            clr_st(ctx)
            await update.message.reply_text(
                f"✅ <b>Cᴜꜱᴛᴏᴍ Uᴘᴛɪᴍᴇ Sᴀᴠᴇᴅ!</b>\n\n⏱️ <b>Mᴇꜱꜱᴀɢᴇ:</b> <code>{h(val)}</code>\n\n"
                f"<b>Uꜱᴇʀꜱ Wɪʟʟ Sᴇᴇ Tʜɪꜱ Iɴ Tʜᴇɪʀ Bᴏᴛ Uᴘᴛɪᴍᴇ Pᴀɢᴇ.</b>",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
        return

    if state == "adm_fj_add_channel_title" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ A Bᴜᴛᴛᴏɴ Tɪᴛʟᴇ Aꜱ Tᴇxᴛ.</b>", parse_mode=ParseMode.HTML)
            return
        title = sanitize_input(text.strip(), max_len=60)
        set_st(ctx, "adm_fj_add_channel_link", fj_title=title)
        await update.message.reply_text(
            f"➕ <b>Aᴅᴅ Fᴏʀᴄᴇ Jᴏɪɴ Cʜᴀɴɴᴇʟ — Sᴛᴇᴘ 2/2</b>\n\n"
            f"<b>Bᴜᴛᴛᴏɴ Tɪᴛʟᴇ:</b> <code>{h(title)}</code>\n\n"
            f"<b>Nᴏᴡ Sᴇɴᴅ Tʜᴇ Cʜᴀɴɴᴇʟ Lɪɴᴋ</b> <b>(Pᴜʙʟɪᴄ Oʀ Pʀɪᴠᴀᴛᴇ Iɴᴠɪᴛᴇ):</b>\n\n"
            f"<b>Exᴀᴍᴘʟᴇꜱ:\n"
            f"• <code>https://t.me/MyChannel</code> (Pᴜʙʟɪᴄ)\n"
            f"• <code>https://t.me/+AbcDefGhiJkl</code> (Pʀɪᴠᴀᴛᴇ Iɴᴠɪᴛᴇ)\n"
            f"• <code>@MyChannel</code> (Uꜱᴇʀɴᴀᴍᴇ Oɴʟʏ — Lɪɴᴋ Aᴜᴛᴏ-ɢᴇɴᴇʀᴀᴛᴇᴅ)</b>\n\n"
            f"<b>ℹ️ Fᴏʀ Pᴜʙʟɪᴄ Cʜᴀɴɴᴇʟꜱ:</b> <b>Bᴏᴛ Vᴇʀɪꜰɪᴇꜱ Jᴏɪɴ Vɪᴀ Tᴇʟᴇɢʀᴀᴍ API Aᴜᴛᴏᴍᴀᴛɪᴄᴀʟʟʏ.</b>\n"
            f"<b>ℹ️ Fᴏʀ Pʀɪᴠᴀᴛᴇ Cʜᴀɴɴᴇʟꜱ:</b> <b>Aᴅᴅ Tʜᴇ Bᴏᴛ Aꜱ Aᴅᴍɪɴ Tᴏ Tʜᴇ channel/group.</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_force_join", style="success")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_fj_add_channel_link" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Tʜᴇ Cʜᴀɴɴᴇʟ Lɪɴᴋ Oʀ @username.</b>", parse_mode=ParseMode.HTML)
            return
        raw = text.strip()
        title = ctx.user_data.get("fj_title", "Channel")
        if raw.startswith("@"):
            username = raw
            link = f"https://t.me/{raw.lstrip('@')}"
        elif raw.startswith("https://t.me/"):
            link = raw
            slug = raw.split("https://t.me/", 1)[1].split("/")[0]
            if slug.startswith("+"):
                username = raw  # use full link as identifier
            else:
                username = f"@{slug}"
        else:
            username = f"@{raw.lstrip('@')}"
            link = f"https://t.me/{raw.lstrip('@')}"
        add_force_join_channel_with_title(username, link, title)
        clr_st(ctx)
        await update.message.reply_text(
            f"✅ <b>Cʜᴀɴɴᴇʟ Aᴅᴅᴇᴅ Tᴏ Fᴏʀᴄᴇ Jᴏɪɴ!</b>\n\n"
            f"🏷 <b>Bᴜᴛᴛᴏɴ Tɪᴛʟᴇ:</b> <code>{h(title)}</code>\n"
            f"📢 <b>Cʜᴀɴɴᴇʟ:</b> <code>{h(username)}</code>\n"
            f"🔗 <b>Lɪɴᴋ:</b> {h(link)}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Fᴏʀᴄᴇ Jᴏɪɴ", callback_data="adm_force_join", style="success")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_ban" and uid == OWNER_ID:
        try:
            target = int(text)
            ban_user(target)
            clr_st(ctx)
            try:
                await ctx.bot.send_message(
                    chat_id=target,
                    text=(
                        "<b>🚫 Aᴄᴄᴇꜱꜱ Rᴇᴠᴏᴋᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                        "<b>Yᴏᴜ Hᴀᴠᴇ Bᴇᴇɴ Bᴀɴɴᴇᴅ Fʀᴏᴍ Tʜɪꜱ Bᴏᴛ.</b>\n\n"
                        "<b>Aʟʟ Aᴄᴛɪᴏɴꜱ Aʀᴇ Nᴏᴡ Bʟᴏᴄᴋᴇᴅ. Cᴏɴᴛᴀᴄᴛ Tʜᴇ Oᴡɴᴇʀ Iꜰ Yᴏᴜ Bᴇʟɪᴇᴠᴇ Tʜɪꜱ Iꜱ A Mɪꜱᴛᴀᴋᴇ.</b>"
                    ),
                    parse_mode=ParseMode.HTML,
                )
            except Exception:
                pass
            _bu = get_user(target)
            _uname = f"@{h(_bu['username'])}" if _bu and _bu.get("username") else (h(_bu.get("first_name","")) if _bu else f"uid:{target}")
            await update.message.reply_text(
                (
                    "<b>🚫 Uꜱᴇʀ Bᴀɴɴᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"<b>👤 Uꜱᴇʀ:     {_uname}</b>\n"
                    f"<b>🆔 Uꜱᴇʀ ID:  {target}</b>\n"
                    "<b>📊 Sᴛᴀᴛᴜꜱ:   Bᴀɴɴᴇᴅ</b>\n\n"
                    "<b>Tʜᴇʏ'ᴠᴇ Bᴇᴇɴ Nᴏᴛɪꜰɪᴇᴅ Aɴᴅ Bʟᴏᴄᴋᴇᴅ Fʀᴏᴍ Aʟʟ Aᴄᴛɪᴏɴꜱ.</b>"
                ),
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
        except ValueError:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Vᴀʟɪᴅ Nᴜᴍᴇʀɪᴄ Uꜱᴇʀ ID.</b>", parse_mode=ParseMode.HTML)
        return

    if state == "adm_unban" and uid == OWNER_ID:
        try:
            target = int(text)
            unban_user(target)
            clr_st(ctx)
            try:
                await ctx.bot.send_message(
                    chat_id=target,
                    text=(
                        "<b>✅ Aᴄᴄᴇꜱꜱ Rᴇꜱᴛᴏʀᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                        "<b>Yᴏᴜ Hᴀᴠᴇ Bᴇᴇɴ Uɴʙᴀɴɴᴇᴅ Fʀᴏᴍ Tʜɪꜱ Bᴏᴛ.</b>\n\n"
                        "<b>Wᴇʟᴄᴏᴍᴇ Bᴀᴄᴋ — Yᴏᴜ Cᴀɴ Uꜱᴇ Tʜᴇ Bᴏᴛ Aɢᴀɪɴ.</b>"
                    ),
                    parse_mode=ParseMode.HTML,
                )
            except Exception:
                pass
            _bu = get_user(target)
            _uname = f"@{h(_bu['username'])}" if _bu and _bu.get("username") else (h(_bu.get("first_name","")) if _bu else f"uid:{target}")
            await update.message.reply_text(
                (
                    "<b>✅ Uꜱᴇʀ Uɴʙᴀɴɴᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"<b>👤 Uꜱᴇʀ:     {_uname}</b>\n"
                    f"<b>🆔 Uꜱᴇʀ ID:  {target}</b>\n"
                    "<b>📊 Sᴛᴀᴛᴜꜱ:   Aᴄᴛɪᴠᴇ</b>\n\n"
                    "<b>Aᴄᴄᴇꜱꜱ Hᴀꜱ Bᴇᴇɴ Rᴇꜱᴛᴏʀᴇᴅ.</b>"
                ),
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
        except ValueError:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Vᴀʟɪᴅ Nᴜᴍᴇʀɪᴄ Uꜱᴇʀ ID.</b>", parse_mode=ParseMode.HTML)
        return

    if state == "adm_transfer_bot" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ Tʜᴇ Nᴇᴡ Oᴡɴᴇʀ'ꜱ Uꜱᴇʀ ID.</b>", parse_mode=ParseMode.HTML)
            return
        bid = ctx.user_data.get("transfer_bid","")
        try:
            new_uid = int(text.strip())
        except ValueError:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Vᴀʟɪᴅ Nᴜᴍᴇʀɪᴄ Uꜱᴇʀ ID.</b>", parse_mode=ParseMode.HTML)
            return
        b = get_bot(bid)
        if not b:
            clr_st(ctx)
            await update.message.reply_text("<b>❌ Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>", parse_mode=ParseMode.HTML)
            return
        ok, msg = transfer_bot_ownership(bid, new_uid)
        clr_st(ctx)
        if ok:
            await update.message.reply_text(
                f"✅ <b>Bᴏᴛ Tʀᴀɴꜱꜰᴇʀʀᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"📄 <b>Bᴏᴛ:</b> <code>{h(b.get('file_name',''))}</code>\n"
                f"👤 <b>Nᴇᴡ Oᴡɴᴇʀ:</b> <code>{new_uid}</code>",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
        else:
            await update.message.reply_text(
                f"❌ <b>Tʀᴀɴꜱꜰᴇʀ Fᴀɪʟᴇᴅ:</b> {h(msg)}",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
        return

    if state == "user_transfer_bot":
        if not text:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ Tʜᴇ Nᴇᴡ Oᴡɴᴇʀ'ꜱ Uꜱᴇʀ ID.</b>", parse_mode=ParseMode.HTML)
            return
        bid = ctx.user_data.get("transfer_bid","")
        b = get_bot(bid)
        if not b or b["user_id"] != uid:
            clr_st(ctx)
            await update.message.reply_text("<b>❌ Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("mybots"), parse_mode=ParseMode.HTML)
            return
        try:
            new_uid = int(text.strip())
        except ValueError:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Vᴀʟɪᴅ Nᴜᴍᴇʀɪᴄ Uꜱᴇʀ ID.</b>", parse_mode=ParseMode.HTML)
            return
        ok, msg = transfer_bot_ownership(bid, new_uid)
        clr_st(ctx)
        if ok:
            await update.message.reply_text(
                f"✅ <b>Bᴏᴛ Tʀᴀɴꜱꜰᴇʀʀᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"📄 <b>Bᴏᴛ:</b> <code>{h(b.get('file_name',''))}</code>\n"
                f"👤 <b>Nᴇᴡ Oᴡɴᴇʀ:</b> <code>{new_uid}</code>\n\n"
                f"<b>Tʜᴇ Bᴏᴛ Hᴀꜱ Bᴇᴇɴ Rᴇᴍᴏᴠᴇᴅ Fʀᴏᴍ Yᴏᴜʀ Aᴄᴄᴏᴜɴᴛ.</b>",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("🤖 Mʏ Bᴏᴛꜱ", callback_data="mybots", style="primary")],
                    [InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")],
                ]),
                parse_mode=ParseMode.HTML,
            )
        else:
            await update.message.reply_text(
                f"❌ <b>Tʀᴀɴꜱꜰᴇʀ Fᴀɪʟᴇᴅ:</b> {h(msg)}",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Mʏ Bᴏᴛꜱ", callback_data="mybots", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
        return

    if state == "adm_del_msg_fwd" and uid == OWNER_ID:
        msg = update.message
        clr_st(ctx)
        fwd_msg_id = None
        origin = getattr(msg,"forward_origin",None)
        if origin:
            fwd_msg_id = getattr(origin,"message_id",None)
        if not fwd_msg_id:
            fwd_msg_id = getattr(msg,"forward_from_message_id",None)
        fwd_text_content = (msg.text or msg.caption or "").strip()
        if not fwd_msg_id and not fwd_text_content:
            await update.message.reply_text(
                "❌ <b>Cᴏᴜʟᴅ Nᴏᴛ Rᴇᴀᴅ Tʜᴇ Oʀɪɢɪɴᴀʟ Mᴇꜱꜱᴀɢᴇ.</b>",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
            return
        found_record   = None
        found_sent_map = None
        found_preview  = ""
        try:
            fwd_int = int(fwd_msg_id) if fwd_msg_id else None
        except (TypeError, ValueError):
            fwd_int = None
        fwd_str = str(fwd_msg_id) if fwd_msg_id else ""
        for bc in all_broadcasts():
            sm = bc.get("sent_map",{})
            vals_str = [str(v) for v in sm.values()]
            if (fwd_int is not None and fwd_int in sm.values()) or (fwd_str and fwd_str in vals_str):
                found_record   = bc["id"]
                found_sent_map = sm
                found_preview  = bc.get("preview","")[:60]
                break
        if not found_record:
            for cm in all_custom_messages():
                sm = cm.get("chat_map",{})
                vals_str = [str(v) for v in sm.values()]
                if (fwd_int is not None and fwd_int in sm.values()) or (fwd_str and fwd_str in vals_str):
                    found_record   = cm["id"]
                    found_sent_map = sm
                    found_preview  = cm.get("preview","")[:60]
                    break
        if not found_record:
            if not fwd_msg_id:
                await update.message.reply_text(
                    "❌ <b>Mᴇꜱꜱᴀɢᴇ Nᴏᴛ Fᴏᴜɴᴅ Iɴ Rᴇᴄᴏʀᴅꜱ.</b>",
                    reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                    parse_mode=ParseMode.HTML,
                )
                return
            await update.message.reply_text(
                f"⚠️ <b>Mᴇꜱꜱᴀɢᴇ Nᴏᴛ Iɴ Rᴇᴄᴏʀᴅꜱ.</b>\n\n🆔 <b>Dᴇᴛᴇᴄᴛᴇᴅ ID:</b> <code>{fwd_msg_id}</code>\n\n<b>Tʀʏ Tᴏ Dᴇʟᴇᴛᴇ Aɴʏᴡᴀʏ?</b>",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("✅ Yᴇꜱ, Tʀʏ Dᴇʟᴇᴛᴇ", callback_data=f"adm_force_del_{fwd_msg_id}", style="danger"),
                     InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ",          callback_data="adm_panel", style="danger")],
                ]), parse_mode=ParseMode.HTML,
            )
            return
        await update.message.reply_text(
            f"🗑️ <b>Mᴇꜱꜱᴀɢᴇ Fᴏᴜɴᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📝 <b>Pʀᴇᴠɪᴇᴡ:</b> {h(found_preview)}\n"
            f"👥 <b>Sᴇɴᴛ Tᴏ:</b> <b>{len(found_sent_map)}</b> <b>Uꜱᴇʀꜱ</b>\n\n"
            f"<b>Dᴇʟᴇᴛᴇ Fʀᴏᴍ Aʟʟ Uꜱᴇʀꜱ' Cʜᴀᴛꜱ?</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("✅ Yᴇꜱ, Dᴇʟᴇᴛᴇ", callback_data=f"adm_delcm_confirm_{found_record}", style="success"),
                 InlineKeyboardButton("❌ Nᴏ, Cᴀɴᴄᴇʟ",  callback_data="adm_panel", style="danger")],
            ]), parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_bb_msg" and uid == OWNER_ID:
        msg = update.message
        # text, sticker, animation/GIF, photo, video, voice, audio, document.
        _has_content = bool(
            msg.text or msg.sticker or msg.animation or msg.photo
            or msg.video or msg.voice or msg.audio or msg.document
            or msg.caption
        )
        if not _has_content:
            await msg.reply_text(
                "❌ <b>Sᴇɴᴅ Tʜᴇ Cᴏɴᴛᴇɴᴛ Tᴏ Bʀᴏᴀᴅᴄᴀꜱᴛ Vɪᴀ Hᴏꜱᴛᴇᴅ Bᴏᴛꜱ.</b>\n\n"
                "<b>Sᴜᴘᴘᴏʀᴛᴇᴅ: Tᴇxᴛ (Wɪᴛʜ Pʀᴇᴍɪᴜᴍ Eᴍᴏᴊɪ), Sᴛɪᴄᴋᴇʀꜱ, GIFꜱ, "
                "Pʜᴏᴛᴏꜱ, Vɪᴅᴇᴏꜱ, Vᴏɪᴄᴇ, Aᴜᴅɪᴏ, Dᴏᴄᴜᴍᴇɴᴛꜱ.</b>",
                parse_mode=ParseMode.HTML,
            )
            return
        target = ctx.user_data.get("bb_target", "all")
        bb_bid = ctx.user_data.get("bb_bid", "")
        clr_st(ctx)
        if target == "one":
            b = get_bot(bb_bid)
            if not b:
                await msg.reply_text("❌ <b>Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
                return
            tok = get_decrypted_bot_token(b) or extract_bot_token(b.get("file_path", ""))
            if not tok:
                await msg.reply_text("❌ <b>Nᴏ Tᴏᴋᴇɴ Fᴏᴜɴᴅ Iɴ Tʜɪꜱ Bᴏᴛ'ꜱ Fɪʟᴇ.</b>", reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
                return
            info = hosted_bot_get_me(tok) or {}
            live_users = fetch_hosted_bot_users_from_updates(tok)
            if live_users:
                add_hosted_bot_users_bulk(tok, live_users)
            bot_owner_ids = {str(bv["user_id"]) for bv in all_bots().values() if bv.get("user_id")}
            recipients = [u for u in hosted_bot_users_list(tok) if str(u) not in bot_owner_ids]
            chosen = [{"bid": bb_bid, "token": tok,
                       "username": info.get("username", ""),
                       "name": info.get("first_name") or b.get("file_name", "bot"),
                       "recipients": recipients}]
        else:
            chosen = _bb_pickable_bots()
            if not chosen:
                await msg.reply_text("❌ <b>Nᴏ Hᴏꜱᴛᴇᴅ Bᴏᴛꜱ Wɪᴛʜ Rᴇᴀᴅᴀʙʟᴇ Tᴏᴋᴇɴꜱ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
                return
            bot_owner_ids = {str(bv["user_id"]) for bv in all_bots().values() if bv.get("user_id")}
            for c in chosen:
                live = fetch_hosted_bot_users_from_updates(c["token"])
                if live:
                    add_hosted_bot_users_bulk(c["token"], live)
                c["recipients"] = [u for u in hosted_bot_users_list(c["token"]) if str(u) not in bot_owner_ids]

        total_recipients = sum(len(c.get("recipients", [])) for c in chosen)
        _bb_preview = (msg.text or msg.caption or "")[:60]
        if not _bb_preview:
            if msg.sticker:
                _bb_preview = f"[Sticker: {msg.sticker.emoji or ''}]"
            elif msg.animation:
                _bb_preview = "[GIF/Animation]"
            elif msg.photo:
                _bb_preview = "[Photo]"
            elif msg.video:
                _bb_preview = "[Video]"
            elif msg.voice:
                _bb_preview = "[Voice]"
            elif msg.audio:
                _bb_preview = "[Audio]"
            elif msg.document:
                _bb_preview = f"[Document: {(msg.document.file_name or '')}]"
            else:
                _bb_preview = "[Media]"
        pm = await msg.reply_text(
            f"⏳ <b>Bʀᴏᴀᴅᴄᴀꜱᴛɪɴɢ Vɪᴀ {len(chosen)} Bᴏᴛ(ꜱ) Tᴏ ~{total_recipients} Uꜱᴇʀ(ꜱ)…</b>\n"
            f"<b>Cᴏɴᴛᴇɴᴛ: {h(_bb_preview)}</b>",
            parse_mode=ParseMode.HTML,
        )
        per_bot_stats = []
        grand_sent = grand_failed = 0
        for entry in chosen:
            ok = fail = 0
            tok = entry["token"]
            recipients = entry.get("recipients", [])
            for u_id in recipients:
                try:
                    sent_ok, _mid = hosted_bot_copy_msg(tok, int(u_id), msg)
                    if sent_ok:
                        ok += 1
                    else:
                        fail += 1
                except Exception:
                    fail += 1
                await asyncio.sleep(0.05)
            label = f"@{entry['username']}" if entry.get("username") else entry.get("name", "bot")
            per_bot_stats.append(f"<b>•</b> {h(label)} <b>— ✅</b> <b>{ok}</b>  ❌ <b>{fail}</b>  👥 {len(recipients)}")
            grand_sent   += ok
            grand_failed += fail

        summary = "\n".join(per_bot_stats[:20])
        await pm.edit_text(
            f"📡 <b>Bᴏᴛ Bʀᴏᴀᴅᴄᴀꜱᴛ Cᴏᴍᴘʟᴇᴛᴇ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"🤖 <b>Bᴏᴛꜱ:</b> <b>{len(chosen)}</b>\n"
            f"👥 <b>Tᴏᴛᴀʟ Rᴇᴄɪᴘɪᴇɴᴛꜱ:</b> <b>{total_recipients}</b>\n"
            f"✅ <b>Sᴇɴᴛ:</b>   <b>{grand_sent}</b>\n"
            f"❌ <b>Fᴀɪʟᴇᴅ:</b> <b>{grand_failed}</b>\n\n"
            f"<b>Pᴇʀ Bᴏᴛ:</b>\n{summary}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_broadcast" and uid == OWNER_ID:
        msg = update.message
        bans = set(str(b) for b in _load().get("bans",[]))
        recipient_count = sum(1 for u in all_users().keys() if str(u) not in bans)
        if recipient_count == 0:
            clr_st(ctx)
            await update.message.reply_text("⚠️ <b>Nᴏ Rᴇᴄɪᴘɪᴇɴᴛꜱ.</b>", reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]), parse_mode=ParseMode.HTML)
            return
        preview_src = (msg.text or msg.caption or "")
        preview = preview_src[:80] + ("…" if len(preview_src) > 80 else "") or "[media]"
        set_st(ctx, "adm_broadcast_confirm", bc_from_chat=msg.chat_id, bc_msg_id=msg.message_id, bc_preview=preview)
        await update.message.reply_text(
            f"✉️ <b>Cᴏɴꜰɪʀᴍ Bʀᴏᴀᴅᴄᴀꜱᴛ?</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📝 <b>Pʀᴇᴠɪᴇᴡ:</b> {h(preview)}\n"
            f"👥 <b>Rᴇᴄɪᴘɪᴇɴᴛꜱ:</b> <b>{recipient_count}</b>\n\n"
            f"<b>Sᴇɴᴅ Tᴏ Aʟʟ?</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("✅ Yᴇꜱ, Sᴇɴᴅ",   callback_data="adm_bc_send", style="primary"),
                 InlineKeyboardButton("❌ Nᴏ, Cᴀɴᴄᴇʟ",  callback_data="adm_bc_cancel", style="danger")],
            ]), parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_code_days" and uid == OWNER_ID:
        try:
            days = int(text)
            if days < 1:
                raise ValueError
        except ValueError:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Vᴀʟɪᴅ Nᴜᴍʙᴇʀ Oꜰ Dᴀʏꜱ.</b>", parse_mode=ParseMode.HTML)
            return
        plan = ctx.user_data.get("code_plan","basic")
        if plan not in PLANS:
            plan = "basic"
        set_st(ctx, "adm_code_max_uses", code_plan=plan, code_days=days)
        pl = PLANS[plan]
        await update.message.reply_text(
            f"💎 <b>{pl['emoji']} {pl['name']}</b> <b>—</b> <b>{days} Dᴀʏꜱ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"<b>Sᴛᴇᴘ 3:</b> <b>Mᴀx Uꜱᴇꜱ Pᴇʀ Cᴏᴅᴇ?</b>\n<b>Sᴇɴᴅ A Nᴜᴍʙᴇʀ (e.g. <code>1</code> Fᴏʀ Sɪɴɢʟᴇ Uꜱᴇ)</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_code_max_uses" and uid == OWNER_ID:
        try:
            max_uses = int(text)
            if max_uses < 1:
                raise ValueError
        except ValueError:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Vᴀʟɪᴅ Nᴜᴍʙᴇʀ (e.g. 1).</b>", parse_mode=ParseMode.HTML)
            return
        plan = ctx.user_data.get("code_plan","basic")
        days = ctx.user_data.get("code_days",30)
        if plan not in PLANS:
            plan = "basic"
        set_st(ctx, "adm_code_choose_type", code_plan=plan, code_days=days, code_max_uses=max_uses)
        pl = PLANS[plan]
        await update.message.reply_text(
            f"💎 <b>{pl['emoji']} {pl['name']}</b> <b>—</b> <b>{days} Dᴀʏꜱ</b> <b>—</b> <b>{max_uses} Uꜱᴇꜱ</b>\n"
            f"<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n<b>Sᴛᴇᴘ 4:</b> <b>Cʜᴏᴏꜱᴇ Cᴏᴅᴇ Tʏᴘᴇ:</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("✏️ Cᴜꜱᴛᴏᴍ Cᴏᴅᴇ",   callback_data="adm_code_do_custom", style="primary"),
                 InlineKeyboardButton("🎲 Aᴜᴛᴏ-Gᴇɴᴇʀᴀᴛᴇ", callback_data="adm_code_do_auto", style="primary")],
                [InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ",         callback_data="adm_panel", style="danger")],
            ]), parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_code_enter_custom" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Tʜᴇ Cᴏᴅᴇ Tᴇxᴛ.</b>", parse_mode=ParseMode.HTML)
            return
        custom = text.upper().strip()
        if not re.match(r"^[A-Z0-9\-]{3,30}$", custom):
            await update.message.reply_text("❌ <b>Iɴᴠᴀʟɪᴅ Fᴏʀᴍᴀᴛ.</b>\n<b>3–30 Cʜᴀʀꜱ: Lᴇᴛᴛᴇʀꜱ, Nᴜᴍʙᴇʀꜱ, Hʏᴘʜᴇɴꜱ.</b>", parse_mode=ParseMode.HTML)
            return
        if code_exists(custom):
            await update.message.reply_text(f"❌ <code>{custom}</code> <b>Aʟʀᴇᴀᴅʏ Exɪꜱᴛꜱ.</b>", parse_mode=ParseMode.HTML)
            return
        plan = ctx.user_data.get("code_plan","basic")
        days = ctx.user_data.get("code_days",30)
        max_uses = ctx.user_data.get("code_max_uses",1)
        if plan not in PLANS:
            plan = "basic"
        save_code(custom, plan, days, max_uses)
        clr_st(ctx)
        pl = PLANS[plan]
        duration_display = "Lɪꜰᴇᴛɪᴍᴇ ♾️" if plan == "lifetime" else f"{days} Dᴀʏꜱ"
        await update.message.reply_text(
            f"✅ <b>Cᴜꜱᴛᴏᴍ Cᴏᴅᴇ Cʀᴇᴀᴛᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"🎫 <b>Cᴏᴅᴇ:</b>     <code>{custom}</code>\n"
            f"{pl['emoji']} <b>Pʟᴀɴ:</b>     <b>{pl['name']}</b>\n"
            f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b> <b>{duration_display}</b>\n"
            f"👥 <b>Mᴀx Uꜱᴇꜱ:</b> <b>{max_uses}</b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_givesub_uid" and uid == OWNER_ID:
        try:
            target_uid = int(text)
        except ValueError:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Vᴀʟɪᴅ Nᴜᴍᴇʀɪᴄ Uꜱᴇʀ ID.</b>", parse_mode=ParseMode.HTML)
            return
        u = get_user(target_uid)
        if not u:
            await update.message.reply_text(
                f"<b>❌ Uꜱᴇʀ</b> <code>{target_uid}</code> <b>Nᴏᴛ Fᴏᴜɴᴅ Iɴ Dᴀᴛᴀʙᴀꜱᴇ.</b>",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
            clr_st(ctx)
            return
        clr_st(ctx)
        await update.message.reply_text(
            f"🎁 <b>Gɪᴠᴇ Sᴜʙꜱᴄʀɪᴘᴛɪᴏɴ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈\nUꜱᴇʀ:</b> <code>{target_uid}</code>\n\n<b>Sᴇʟᴇᴄᴛ Pʟᴀɴ:</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🍼 Bᴀʙʏ",    callback_data=f"adm_gsplan_baby_{target_uid}", style="primary"),
                 InlineKeyboardButton("⭐ Bᴀꜱɪᴄ",   callback_data=f"adm_gsplan_basic_{target_uid}", style="primary")],
                [InlineKeyboardButton("💎 Pʀᴇᴍɪᴜᴍ", callback_data=f"adm_gsplan_premium_{target_uid}", style="primary"),
                 InlineKeyboardButton("⚡ Gᴏᴅ",     callback_data=f"adm_gsplan_god_{target_uid}", style="primary")],
                [InlineKeyboardButton("👑 Uʟᴛɪᴍᴀᴛᴇ",callback_data=f"adm_gsplan_ultimate_{target_uid}", style="primary"),
                 InlineKeyboardButton("♾️ Lɪꜰᴇᴛɪᴍᴇ",callback_data=f"adm_gsplan_lifetime_{target_uid}", style="primary")],
                [InlineKeyboardButton("🆓 Rᴇꜱᴇᴛ Fʀᴇᴇ",callback_data=f"adm_gsplan_free_{target_uid}", style="primary")],
                [InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ",   callback_data="adm_panel", style="danger")],
            ]), parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_gsub_days" and uid == OWNER_ID:
        try:
            days = int(text)
            if days < 1:
                raise ValueError
        except ValueError:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Vᴀʟɪᴅ Nᴜᴍʙᴇʀ Oꜰ Dᴀʏꜱ.</b>", parse_mode=ParseMode.HTML)
            return
        plan    = ctx.user_data.get("gs_plan","basic")
        uid_s   = ctx.user_data.get("gs_uid","")
        if plan not in PLANS:
            plan = "basic"
        give_subscription(int(uid_s), plan, days)
        clr_st(ctx)
        pl = PLANS[plan]
        u = get_user(int(uid_s))
        username = (u.get("username") or uid_s) if u else uid_s
        duration_display = "Lɪꜰᴇᴛɪᴍᴇ ♾️" if plan == "lifetime" else f"{days} Dᴀʏꜱ"
        try:
            await ctx.bot.send_message(
                chat_id=int(uid_s),
                text=(
                    f"🎉 <b>Sᴜʙꜱᴄʀɪᴘᴛɪᴏɴ Gʀᴀɴᴛᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"{pl['emoji']} <b>Pʟᴀɴ:</b>     <b>{pl['name']}</b>\n"
                    f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b> <b>{duration_display}</b>\n\n"
                    f"<b>Eɴᴊᴏʏ Yᴏᴜʀ Pʀᴇᴍɪᴜᴍ Hᴏꜱᴛɪɴɢ! 🚀</b>"
                ),
                reply_markup=kb_main(),
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass
        await update.message.reply_text(
            f"✅ <b>Sᴜʙꜱᴄʀɪᴘᴛɪᴏɴ Gɪᴠᴇɴ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"<b>👤 Uꜱᴇʀ:</b> <code>{uid_s}</code> <b>(@</b>{h(str(username))}<b>)</b>\n"
            f"{pl['emoji']} <b>Pʟᴀɴ:</b>     <b>{pl['name']}</b>\n"
            f"📅 <b>Dᴜʀᴀᴛɪᴏɴ:</b> <b>{duration_display}</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔙 Uꜱᴇʀ Pʀᴏꜰɪʟᴇ", callback_data=f"adm_user_{uid_s}", style="primary"),
                 InlineKeyboardButton("👥 Aʟʟ Uꜱᴇʀꜱ",    callback_data="adm_users", style="primary")],
                [InlineKeyboardButton("🔙 Aᴅᴍɪɴ Pᴀɴᴇʟ",  callback_data="adm_panel", style="primary")],
            ]), parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_customram_uid" and uid == OWNER_ID:
        try:
            target_uid = int(text)
        except ValueError:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Vᴀʟɪᴅ Nᴜᴍᴇʀɪᴄ Uꜱᴇʀ ID.</b>", parse_mode=ParseMode.HTML)
            return
        u = get_user(target_uid)
        if not u:
            await update.message.reply_text(
                f"<b>❌ Uꜱᴇʀ</b> <code>{target_uid}</code> <b>Nᴏᴛ Fᴏᴜɴᴅ Iɴ Dᴀᴛᴀʙᴀꜱᴇ.</b>",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
            clr_st(ctx)
            return
        current_plan = PLANS.get(u.get("plan","free"), PLANS["free"])
        current_custom = u.get("custom_ram_mb")
        current_str = f"{current_custom} MB (custom)" if current_custom else f"{current_plan.get('ram_mb','?')} MB (plan default)"
        set_st(ctx, "adm_customram_value", cram_uid=target_uid)
        await update.message.reply_text(
            f"🧠 <b>Cᴜꜱᴛᴏᴍ RAM Aʟʟᴏᴡᴀɴᴄᴇ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"<b>Uꜱᴇʀ:</b> <code>{target_uid}</code>\n"
            f"<b>Pʟᴀɴ:</b> {current_plan.get('emoji','')} {current_plan.get('name','Free')}\n"
            f"<b>Cᴜʀʀᴇɴᴛ RAM:</b> <b>{current_str}</b>\n\n"
            f"<b>Sᴛᴇᴘ 2:</b> <b>Sᴇɴᴅ Tʜᴇ Nᴇᴡ RAM Lɪᴍɪᴛ Fᴏʀ Tʜɪꜱ Uꜱᴇʀ</b>\n"
            f"<b>e.g. <code>512mb</code>, <code>2gb</code>, Oʀ A Pʟᴀɪɴ Nᴜᴍʙᴇʀ Iɴ MB Lɪᴋᴇ <code>768</code></b>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("❌ Cᴀɴᴄᴇʟ", callback_data="adm_panel", style="danger")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_customram_value" and uid == OWNER_ID:
        target_uid = ctx.user_data.get("cram_uid")
        raw = text.strip().lower().replace(" ", "")
        m = re.match(r"^(\d+(?:\.\d+)?)(mb|gb|m|g)?$", raw)
        if not m or not target_uid:
            await update.message.reply_text(
                "<b>❌ Iɴᴠᴀʟɪᴅ Fᴏʀᴍᴀᴛ. Sᴇɴᴅ e.g.</b> <code>512mb</code><b>,</b> <code>2gb</code><b>, Oʀ</b> <code>768</code><b>.</b>",
                parse_mode=ParseMode.HTML,
            )
            return
        amount = float(m.group(1))
        unit = m.group(2) or "mb"
        ram_mb = int(round(amount * 1024)) if unit in ("gb", "g") else int(round(amount))
        if ram_mb < 32:
            await update.message.reply_text("<b>❌ RAM Mᴜꜱᴛ Bᴇ Aᴛ Lᴇᴀꜱᴛ 32 MB.</b>", parse_mode=ParseMode.HTML)
            return
        upd_user(target_uid, {"custom_ram_mb": ram_mb})
        clr_st(ctx)
        u = get_user(target_uid)
        username = (u.get("username") or str(target_uid)) if u else str(target_uid)
        try:
            await ctx.bot.send_message(
                chat_id=target_uid,
                text=(
                    f"📢 <b>RAM Aʟʟᴏᴡᴀɴᴄᴇ Uᴘᴅᴀᴛᴇᴅ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                    f"🧠 <b>Nᴇᴡ RAM Lɪᴍɪᴛ:</b> <b>{ram_mb} MB</b>\n\n"
                    f"<b>Tʜɪꜱ Aᴘᴘʟɪᴇꜱ Tᴏ Yᴏᴜʀ Hᴏꜱᴛᴇᴅ Bᴏᴛꜱ Rᴇɢᴀʀᴅʟᴇꜱꜱ Oꜰ Yᴏᴜʀ Cᴜʀʀᴇɴᴛ Pʟᴀɴ.</b>"
                ),
                parse_mode=ParseMode.HTML,
            )
        except Exception:
            pass
        await update.message.reply_text(
            f"✅ <b>Cᴜꜱᴛᴏᴍ RAM Aꜱꜱɪɢɴᴇᴅ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"<b>👤 Uꜱᴇʀ:</b> <code>{target_uid}</code> <b>(@</b>{h(str(username))}<b>)</b>\n"
            f"🧠 <b>RAM Lɪᴍɪᴛ:</b> <b>{ram_mb} MB</b>\n"
            f"<b>Oᴠᴇʀʀɪᴅᴇꜱ Pʟᴀɴ Dᴇꜰᴀᴜʟᴛ, Iɴᴄʟᴜᴅɪɴɢ Fʀᴇᴇ.</b>",
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔙 Uꜱᴇʀ Pʀᴏꜰɪʟᴇ", callback_data=f"adm_user_{target_uid}", style="primary"),
                 InlineKeyboardButton("👥 Aʟʟ Uꜱᴇʀꜱ",    callback_data="adm_users", style="primary")],
                [InlineKeyboardButton("🔙 Aᴅᴍɪɴ Pᴀɴᴇʟ",  callback_data="adm_panel", style="primary")],
            ]), parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_add_users" and uid == OWNER_ID:
        if doc and doc.file_name and doc.file_name.endswith(".txt"):
            pm = await update.message.reply_text("⏳ <b>Pʀᴏᴄᴇꜱꜱɪɴɢ Txᴛ Fɪʟᴇ…</b>", parse_mode=ParseMode.HTML)
            tg_file = await ctx.bot.get_file(doc.file_id)
            tmp_path = os.path.join(BASE_DIR, f"tmp_addusers_{uuid.uuid4().hex}.txt")
            await tg_file.download_to_drive(tmp_path)
            try:
                with open(tmp_path,"r",encoding="utf-8",errors="ignore") as f:
                    raw_content = f.read()
                os.remove(tmp_path)
            except Exception:
                raw_content = ""
            raw_ids = re.split(r"[\s,\n]+", raw_content.strip())
        elif text:
            pm = await update.message.reply_text("⏳ <b>Pʀᴏᴄᴇꜱꜱɪɴɢ…</b>", parse_mode=ParseMode.HTML)
            raw_ids = re.split(r"[\s,\n]+", text.strip())
        else:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Uꜱᴇʀ ID(ꜱ) Oʀ A .txt Fɪʟᴇ.</b>", parse_mode=ParseMode.HTML)
            return
        results = []
        added = already = failed = 0
        for raw in raw_ids:
            raw = raw.strip()
            if not raw or not raw.isdigit():
                continue
            try:
                t_uid = int(raw)
            except ValueError:
                failed += 1
                continue
            existing = get_user(t_uid)
            if existing:
                already += 1
                results.append(f"✅ <code>{t_uid}</code> <b>— Aʟʀᴇᴀᴅʏ (@</b>{h(existing.get('username') or 'N/A')}<b>,</b> {existing.get('plan','free')}<b>)</b>")
                continue
            fetched_username = ""
            fetched_name = ""
            try:
                chat = await ctx.bot.get_chat(t_uid)
                fetched_username = getattr(chat,"username","") or ""
                fetched_name = getattr(chat,"first_name","") or ""
            except Exception:
                pass
            ensure_user(t_uid, fetched_username, fetched_name)
            added += 1
            tag = f"@{fetched_username}" if fetched_username else f"({fetched_name or 'unknown'})"
            results.append(f"➕ <code>{t_uid}</code> <b>— Aᴅᴅᴇᴅ</b> {h(tag)}")
        clr_st(ctx)
        summary = "\n".join(results[:30])
        if len(results) > 30:
            summary += f"\n<b>…Aɴᴅ {len(results)-30} Mᴏʀᴇ</b>"
        await pm.edit_text(
            f"➕ <b>Aᴅᴅ Uꜱᴇʀꜱ Rᴇꜱᴜʟᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"✅ <b>Aᴅᴅᴇᴅ:</b> <b>{added}</b>  <b>•</b>  <b>Aʟʀᴇᴀᴅʏ:</b> <b>{already}</b>  <b>•  ❌</b> <b>Fᴀɪʟᴇᴅ:</b> <b>{failed}</b>\n\n"
            f"{summary}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "adm_delete_users" and uid == OWNER_ID:
        if doc and doc.file_name and doc.file_name.endswith(".txt"):
            pm = await update.message.reply_text("⏳ <b>Pʀᴏᴄᴇꜱꜱɪɴɢ Txᴛ Fɪʟᴇ…</b>", parse_mode=ParseMode.HTML)
            tg_file = await ctx.bot.get_file(doc.file_id)
            tmp_path = os.path.join(BASE_DIR, f"tmp_delusers_{uuid.uuid4().hex}.txt")
            await tg_file.download_to_drive(tmp_path)
            try:
                with open(tmp_path, "r", encoding="utf-8", errors="ignore") as f:
                    raw_content = f.read()
                os.remove(tmp_path)
            except Exception:
                raw_content = ""
            raw_ids = re.split(r"[\s,\n]+", raw_content.strip())
        elif text:
            pm = await update.message.reply_text("⏳ <b>Pʀᴏᴄᴇꜱꜱɪɴɢ…</b>", parse_mode=ParseMode.HTML)
            raw_ids = re.split(r"[\s,\n]+", text.strip())
        else:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Uꜱᴇʀ ID(ꜱ) Oʀ A .txt Fɪʟᴇ.</b>", parse_mode=ParseMode.HTML)
            return
        deleted = skipped = failed = 0
        results = []
        for raw in raw_ids:
            raw = raw.strip()
            if not raw or not raw.isdigit():
                continue
            try:
                t_uid = int(raw)
            except ValueError:
                failed += 1
                continue
            existing = get_user(t_uid)
            if not existing:
                skipped += 1
                results.append(f"⚠️ <code>{t_uid}</code> <b>— Nᴏᴛ Fᴏᴜɴᴅ, Sᴋɪᴘᴘᴇᴅ</b>")
                continue
            uname = existing.get("username") or ""
            fname = existing.get("first_name") or existing.get("name") or ""
            tag = f"@{uname}" if uname else (f"({fname})" if fname else "")
            del_user(t_uid)
            deleted += 1
            results.append(f"🗑️ <code>{t_uid}</code> {h(tag)} <b>— Dᴇʟᴇᴛᴇᴅ</b>")
        clr_st(ctx)
        summary = "\n".join(results[:30])
        if len(results) > 30:
            summary += f"\n<b>…Aɴᴅ {len(results)-30} Mᴏʀᴇ</b>"
        await pm.edit_text(
            f"🗑️ <b>Dᴇʟᴇᴛᴇ Uꜱᴇʀꜱ Rᴇꜱᴜʟᴛ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"✅ <b>Dᴇʟᴇᴛᴇᴅ:</b> <b>{deleted}</b>  <b>•  ⚠️</b> <b>Nᴏᴛ Fᴏᴜɴᴅ:</b> <b>{skipped}</b>  <b>•  ❌</b> <b>Fᴀɪʟᴇᴅ:</b> <b>{failed}</b>\n\n"
            f"{summary}",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "awaiting_restore_backup_file" and uid == OWNER_ID:
        if not doc:
            await update.message.reply_text(
                "❌ <b>Pʟᴇᴀꜱᴇ Sᴇɴᴅ Tʜᴇ Bᴀᴄᴋᴜᴘ .txt Fɪʟᴇ.</b>\n"
                "<b>Fᴏʀᴡᴀʀᴅ Iᴛ Fʀᴏᴍ Tʜᴇ Bᴀᴄᴋᴜᴘ Cʜᴀɴɴᴇʟ Oʀ Uᴘʟᴏᴀᴅ Iᴛ Dɪʀᴇᴄᴛʟʏ.</b>",
                parse_mode=ParseMode.HTML,
            )
            return
        await _do_restore_from_doc(update, ctx, doc)
        return

    if state == "adm_upload_backup_file" and uid == OWNER_ID:
        if not doc:
            await update.message.reply_text(
                "❌ <b>Pʟᴇᴀꜱᴇ Sᴇɴᴅ Tʜᴇ Bᴀᴄᴋᴜᴘ <code>.zip</code> Fɪʟᴇ.</b>\n"
                "<b>Fᴏʀᴡᴀʀᴅ Iᴛ Oʀ Uᴘʟᴏᴀᴅ Iᴛ Dɪʀᴇᴄᴛʟʏ.</b>",
                parse_mode=ParseMode.HTML,
            )
            return
        await _do_upload_backup_restore(update, ctx, doc)
        return

    if state == "adm_replace_file_upload" and uid == OWNER_ID:
        if not doc:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Tʜᴇ Rᴇᴘʟᴀᴄᴇᴍᴇɴᴛ Fɪʟᴇ.</b>", parse_mode=ParseMode.HTML)
            return
        bid = ctx.user_data.get("replace_bid","")
        b = get_bot(bid)
        if not b:
            clr_st(ctx)
            await update.message.reply_text("❌ <b>Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML)
            return
        if not doc.file_name or not is_allowed_file(doc.file_name):
            await update.message.reply_text("❌ <b>Oɴʟʏ .py Fɪʟᴇꜱ Aʀᴇ Aᴄᴄᴇᴘᴛᴇᴅ.</b>", parse_mode=ParseMode.HTML)
            return
        if doc.file_size > MAX_BYTES:
            await update.message.reply_text(f"❌ <b>Fɪʟᴇ Tᴏᴏ Lᴀʀɢᴇ!</b> <b>Mᴀx 25 MB.</b>", parse_mode=ParseMode.HTML)
            return
        pm = await update.message.reply_text("⏳ <b>Rᴇᴘʟᴀᴄɪɴɢ Fɪʟᴇ…</b>", parse_mode=ParseMode.HTML)

        # Download to a temp path first and check for a bot token BEFORE
        # touching the existing working file — if the new file has no
        # token (and the bot has none on record either), reject it and
        # leave the currently-running bot completely untouched.
        tmp_check_fp = os.path.join(BACKUP_DIR, f".replace_check_{uuid.uuid4().hex}_{safe_filename(doc.file_name)}")
        os.makedirs(BACKUP_DIR, exist_ok=True)
        tg_file = await ctx.bot.get_file(doc.file_id)
        await tg_file.download_to_drive(tmp_check_fp)
        new_tok = extract_bot_token(tmp_check_fp) or get_decrypted_bot_token(b)
        if not new_tok:
            try:
                os.remove(tmp_check_fp)
            except Exception:
                pass
            clr_st(ctx)
            await pm.edit_text(
                "❌ <b>Bᴏᴛ Tᴏᴋᴇɴ Nᴏᴛ Fᴏᴜɴᴅ</b>\n"
                "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                "🚫 <b>Bᴏᴛ Tᴏᴋᴇɴ Nᴏᴛ Fᴏᴜɴᴅ Iɴ Fɪʟᴇ.</b>\n"
                "📌 <b>Pʟᴇᴀꜱᴇ Aᴅᴅ Yᴏᴜʀ Bᴏᴛ Tᴏᴋᴇɴ Iɴ Tʜᴇ Fɪʟᴇ Fɪʀꜱᴛ.</b>\n"
                "🔁 <b>Tʜᴇɴ Uᴘʟᴏᴀᴅ Tʜᴇ Fɪʟᴇ Aɢᴀɪɴ.</b>",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
            return

        was_running = b.get("status") == "running"
        if was_running:
            proc_stop(bid)
        old_fp = b.get("file_path","")
        if old_fp and os.path.exists(old_fp):
            bk_dir = os.path.join(BACKUP_DIR, str(b["user_id"]))
            os.makedirs(bk_dir, exist_ok=True)
            try:
                shutil.copy2(old_fp, os.path.join(bk_dir, f"replaced_{b['file_name']}"))
            except Exception:
                pass
            os.remove(old_fp)
        new_name = safe_filename(doc.file_name)
        new_fp = os.path.join(os.path.dirname(old_fp), new_name) if old_fp else os.path.join(HOSTED_FILES_DIR, str(b["user_id"]), bid, safe_filename(doc.file_name))
        os.makedirs(os.path.dirname(new_fp), exist_ok=True)
        shutil.move(tmp_check_fp, new_fp)
        upd_bot(bid, {"file_path": new_fp, "file_name": doc.file_name, "bot_token": _encrypt_token(new_tok) if new_tok else ""})
        clr_st(ctx)
        if was_running:
            ok, msg = await asyncio.get_running_loop().run_in_executor(None, proc_start, bid)
            status_msg = f"✅ <b>Fɪʟᴇ Rᴇᴘʟᴀᴄᴇᴅ &amp; Bᴏᴛ Rᴇꜱᴛᴀʀᴛᴇᴅ!</b>" if ok else f"⚠️ <b>Fɪʟᴇ Rᴇᴘʟᴀᴄᴇᴅ, Bᴜᴛ Bᴏᴛ Fᴀɪʟᴇᴅ Tᴏ Rᴇꜱᴛᴀʀᴛ:</b>\n{msg}"
        else:
            status_msg = "✅ <b>Fɪʟᴇ Rᴇᴘʟᴀᴄᴇᴅ Sᴜᴄᴄᴇꜱꜱꜰᴜʟʟʏ!</b>"
        await pm.edit_text(
            f"{status_msg}\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
            f"📄 <b>Nᴇᴡ Fɪʟᴇ:</b> <code>{h(doc.file_name)}</code>",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")]]),
            parse_mode=ParseMode.HTML,
        )
        return

    if state == "user_replace_file_upload":
        if not doc:
            await update.message.reply_text("❌ <b>Sᴇɴᴅ Tʜᴇ Rᴇᴘʟᴀᴄᴇᴍᴇɴᴛ Fɪʟᴇ.</b>", parse_mode=ParseMode.HTML)
            return
        bid = ctx.user_data.get("replace_bid","")
        b = get_bot(bid)
        if not b or b["user_id"] != uid:
            clr_st(ctx)
            await update.message.reply_text("❌ <b>Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.</b>", reply_markup=kb_back("mybots"), parse_mode=ParseMode.HTML)
            return
        if not doc.file_name or not is_allowed_file(doc.file_name):
            await update.message.reply_text("❌ <b>Oɴʟʏ .py Fɪʟᴇꜱ Aʀᴇ Aᴄᴄᴇᴘᴛᴇᴅ.</b>", parse_mode=ParseMode.HTML)
            return
        if doc.file_size > MAX_BYTES:
            await update.message.reply_text(f"❌ <b>Fɪʟᴇ Tᴏᴏ Lᴀʀɢᴇ!</b> <b>Mᴀx 25 MB.</b>", parse_mode=ParseMode.HTML)
            return
        pm = await update.message.reply_text("⏳ <b>Rᴇᴘʟᴀᴄɪɴɢ Fɪʟᴇ…</b>", parse_mode=ParseMode.HTML)

        # Download to a temp path first and check for a bot token BEFORE
        # touching the existing working file — reject up front if no token
        # is present anywhere (and the bot has none on record either), so
        # the user's currently-working bot is never disturbed.
        tmp_check_fp = os.path.join(BACKUP_DIR, f".replace_check_{uuid.uuid4().hex}_{safe_filename(doc.file_name)}")
        os.makedirs(BACKUP_DIR, exist_ok=True)
        tg_file = await ctx.bot.get_file(doc.file_id)
        await tg_file.download_to_drive(tmp_check_fp)
        new_tok = extract_bot_token(tmp_check_fp) or get_decrypted_bot_token(b)
        if not new_tok:
            try:
                os.remove(tmp_check_fp)
            except Exception:
                pass
            clr_st(ctx)
            await pm.edit_text(
                "❌ <b>Bᴏᴛ Tᴏᴋᴇɴ Nᴏᴛ Fᴏᴜɴᴅ</b>\n"
                "<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                "🚫 <b>Bᴏᴛ Tᴏᴋᴇɴ Nᴏᴛ Fᴏᴜɴᴅ Iɴ Fɪʟᴇ.</b>\n"
                "📌 <b>Pʟᴇᴀꜱᴇ Aᴅᴅ Yᴏᴜʀ Bᴏᴛ Tᴏᴋᴇɴ Iɴ Tʜᴇ Fɪʟᴇ Fɪʀꜱᴛ.</b>\n"
                "🔁 <b>Tʜᴇɴ Uᴘʟᴏᴀᴅ Tʜᴇ Fɪʟᴇ Aɢᴀɪɴ.</b>",
                reply_markup=kb_main(),
                parse_mode=ParseMode.HTML,
            )
            return

        was_running = b.get("status") == "running"
        if was_running:
            proc_stop(bid)
        old_fp = b.get("file_path","")
        if old_fp and os.path.exists(old_fp):
            bk_dir = os.path.join(BACKUP_DIR, str(uid))
            os.makedirs(bk_dir, exist_ok=True)
            try:
                shutil.copy2(old_fp, os.path.join(bk_dir, f"replaced_{b['file_name']}"))
            except Exception:
                pass
            os.remove(old_fp)
        new_name = safe_filename(doc.file_name)
        new_fp = os.path.join(os.path.dirname(old_fp), new_name) if old_fp else os.path.join(HOSTED_FILES_DIR, str(uid), bid, new_name)
        os.makedirs(os.path.dirname(new_fp), exist_ok=True)
        shutil.move(tmp_check_fp, new_fp)
        clr_st(ctx)
        if needs_approval(uid):
            upd_bot(bid, {"file_path": new_fp, "file_name": doc.file_name,
                          "bot_token": _encrypt_token(new_tok) if new_tok else "",
                          "pending": True, "status": "stopped"})
            try:
                auto_username = await auto_fetch_bot_username(new_tok)
                await _notify_owner_pending(update, ctx, uid, bid, new_fp, doc.file_name, auto_username)
            except Exception:
                pass
            await pm.edit_text(
                f"⏳ <b>Fɪʟᴇ Sᴜʙᴍɪᴛᴛᴇᴅ Fᴏʀ Aᴘᴘʀᴏᴠᴀʟ</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"📄 <b>Nᴇᴡ Fɪʟᴇ:</b> <code>{h(doc.file_name)}</code>\n\n"
                f"<b>Yᴏᴜʀ Rᴇᴘʟᴀᴄᴇᴍᴇɴᴛ Fɪʟᴇ Iꜱ Pᴇɴᴅɪɴɢ Aᴅᴍɪɴ Aᴘᴘʀᴏᴠᴀʟ.\n"
                f"Yᴏᴜʀ Bᴏᴛ Wɪʟʟ Rᴇꜱᴛᴀʀᴛ Aᴜᴛᴏᴍᴀᴛɪᴄᴀʟʟʏ Oɴᴄᴇ Aᴘᴘʀᴏᴠᴇᴅ.</b>",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Mʏ Bᴏᴛꜱ", callback_data="mybots", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
        else:
            upd_bot(bid, {"file_path": new_fp, "file_name": doc.file_name,
                          "bot_token": _encrypt_token(new_tok) if new_tok else ""})
            try:
                await _notify_owner_upload_viewonly(ctx, uid, bid, new_fp, doc.file_name, update.effective_user, label="🔁 <b>Fɪʟᴇ Rᴇᴘʟᴀᴄᴇᴅ</b>")
            except Exception:
                pass
            if was_running:
                ok, msg_r = await asyncio.get_running_loop().run_in_executor(None, proc_start, bid)
                status_msg = "✅ <b>Fɪʟᴇ Rᴇᴘʟᴀᴄᴇᴅ &amp; Bᴏᴛ Rᴇꜱᴛᴀʀᴛᴇᴅ!</b>" if ok else f"⚠️ <b>Fɪʟᴇ Rᴇᴘʟᴀᴄᴇᴅ, Bᴜᴛ Bᴏᴛ Fᴀɪʟᴇᴅ Tᴏ Rᴇꜱᴛᴀʀᴛ:</b>\n{msg_r}"
            else:
                status_msg = "✅ <b>Fɪʟᴇ Rᴇᴘʟᴀᴄᴇᴅ Sᴜᴄᴄᴇꜱꜱꜰᴜʟʟʏ!</b>"
            await pm.edit_text(
                f"{status_msg}\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"📄 <b>Nᴇᴡ Fɪʟᴇ:</b> <code>{h(doc.file_name)}</code>",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton("🔙 Mʏ Bᴏᴛꜱ", callback_data="mybots", style="primary")]]),
                parse_mode=ParseMode.HTML,
            )
        return

    if state == "adm_github_url" and uid == OWNER_ID:
        if not text:
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A URL.</b>", parse_mode=ParseMode.HTML)
            return
        url = text.strip()
        url = re.sub(r"github\.com/([^/]+)/([^/]+)/blob/", r"raw.githubusercontent.com/\1/\2/", url)
        if not url.startswith("http"):
            await update.message.reply_text("<b>❌ Sᴇɴᴅ A Vᴀʟɪᴅ URL Sᴛᴀʀᴛɪɴɢ Wɪᴛʜ Hᴛᴛᴘ.</b>", parse_mode=ParseMode.HTML)
            return
        pm = await update.message.reply_text(f"⏳ <b>Dᴏᴡɴʟᴏᴀᴅɪɴɢ Fʀᴏᴍ GɪᴛHᴜʙ…</b>\n<code>{h(url)}</code>", parse_mode=ParseMode.HTML)
        clr_st(ctx)
        try:
            req = _urlreq.Request(url, headers={"User-Agent":"Mozilla/5.0"})
            with _urlreq.urlopen(req, timeout=30) as r:
                content = r.read()
            fname = url.split("/")[-1].split("?")[0] or "imported_bot.py"
            fname = safe_filename(fname)
            ext = file_ext(fname)
            if ext not in ALLOWED_EXTENSIONS:
                await pm.edit_text(
                    f"❌ <b>Fɪʟᴇ Tʏᴘᴇ Nᴏᴛ Aʟʟᴏᴡᴇᴅ:</b> <code>{h(ext)}</code>",
                    reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
                )
                return
            bot_dir = os.path.join(HOSTED_FILES_DIR, str(uid), str(uuid.uuid4())[:8])
            os.makedirs(bot_dir, exist_ok=True)
            save_fp = os.path.join(bot_dir, fname)
            with open(save_fp,"wb") as f:
                f.write(content)
            bid2 = os.path.basename(bot_dir)
            bot_tok = extract_bot_token(save_fp) or ""
            add_bot(uid, bid2, fname, save_fp, pending=False, bot_token=bot_tok)
            if bot_tok:
                add_hosted_bot_users_bulk(bot_tok,[])
            await pm.edit_text(
                f"✅ <b>GɪᴛHᴜʙ Iᴍᴘᴏʀᴛ Sᴜᴄᴄᴇꜱꜱꜰᴜʟ!</b>\n<b>┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈┈</b>\n"
                f"📄 <b>Fɪʟᴇ:</b> <code>{h(fname)}</code>\n"
                f"🆔 <b>Bᴏᴛ ID:</b> <code>{bid2}</code>\n"
                f"📦 <b>Sɪᴢᴇ:</b> {len(content)/1024:.1f} <b>KB</b>",
                reply_markup=InlineKeyboardMarkup([
                    [InlineKeyboardButton("▶️ Sᴛᴀʀᴛ Nᴏᴡ", callback_data=f"bact_start_{bid2}", style="success"),
                     InlineKeyboardButton("🤖 Mʏ Bᴏᴛꜱ",   callback_data="mybots", style="primary")],
                    [InlineKeyboardButton("🔙 Bᴀᴄᴋ", callback_data="adm_panel", style="primary")],
                ]), parse_mode=ParseMode.HTML,
            )
        except Exception as e:
            await pm.edit_text(
                f"❌ <b>GɪᴛHᴜʙ Iᴍᴘᴏʀᴛ Fᴀɪʟᴇᴅ</b>\n\n<code>{h(e)}</code>",
                reply_markup=kb_back("adm_panel"), parse_mode=ParseMode.HTML,
            )
        return

        return

    await update.message.reply_text(
        "👋 <b>Uꜱᴇ /start Tᴏ Oᴘᴇɴ Tʜᴇ Mᴇɴᴜ.</b>",
        reply_markup=kb_main(), parse_mode=ParseMode.HTML,
    )

#  LIVE LOG STREAMING

_live_log_tasks: dict = {}

async def _live_log_stream(bot, chat_id: int, message_id: int, bid: str, duration: int = 90):
    stop_kb = InlineKeyboardMarkup([
        [InlineKeyboardButton("⏹ Sᴛᴏᴘ Lɪᴠᴇ Lᴏɢꜱ", callback_data=f"bact_stoplive_{bid}", style="danger")],
        [InlineKeyboardButton("🔙 Bᴀᴄᴋ",           callback_data=f"bot_{bid}", style="primary")],
    ])
    elapsed = 0
    last_body = ""
    while elapsed < duration:
        await asyncio.sleep(3)
        elapsed += 3
        try:
            lp = _log_path(bid)
            if not os.path.exists(lp):
                body = "(No logs yet)"
            else:
                with open(lp, "r", encoding="utf-8", errors="replace") as f:
                    lines = f.readlines()
                tail = lines[-40:] if len(lines) > 40 else lines
                body = "".join(tail).strip() or "(Log file is empty)"
            if body == last_body:
                continue
            last_body = body
            body_safe = md2_code_escape(body)
            if len(body_safe) > 3200:
                body_safe = "…\\(truncated\\)\n" + body_safe[-3200:]
            remaining = duration - elapsed
            bcur = get_bot(bid)
            bname = bcur.get("file_name", bid) if bcur else bid
            status_line = _status_dot_plain(bcur.get("status", "") if bcur else "")
            header = (
                f"📡 *Live Logs — {md2_escape(bname)}*\n"
                f"{md2_escape(status_line)}  •  ⏳ {md2_escape(f'{remaining}s left')}\n"
                f"{md2_escape('┈' * 24)}"
            )
            text = f"{header}\n```\n{body_safe}\n```"
            await bot.edit_message_text(
                chat_id=chat_id,
                message_id=message_id,
                text=text,
                reply_markup=stop_kb,
                parse_mode=ParseMode.MARKDOWN_V2,
            )
        except asyncio.CancelledError:
            break
        except Exception:
            pass

    try:
        logs_md = format_logs_md2(bid)
        await bot.edit_message_text(
            chat_id=chat_id,
            message_id=message_id,
            text=logs_md,
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔄 Rᴇꜰʀᴇꜱʜ",    callback_data=f"bact_logs_{bid}", style="primary"),
                 InlineKeyboardButton("📡 Lɪᴠᴇ Lᴏɢꜱ", callback_data=f"bact_livelogs_{bid}", style="primary")],
                [InlineKeyboardButton("🔙 Bᴀᴄᴋ",       callback_data=f"bot_{bid}", style="primary")],
            ]),
            parse_mode=ParseMode.MARKDOWN_V2,
        )
    except Exception:
        pass
    _live_log_tasks.pop(bid, None)


async def cb_live_logs(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    bid = q.data.split("bact_livelogs_", 1)[1]
    b = get_bot(bid)
    if not b:
        await q.answer("❌ Bᴏᴛ Nᴏᴛ Fᴏᴜɴᴅ.", show_alert=True)
        return
    await q.answer("📡 Sᴛᴀʀᴛɪɴɢ Lɪᴠᴇ Lᴏɢ Sᴛʀᴇᴀᴍ…")

    old = _live_log_tasks.pop(bid, None)
    if old and not old.done():
        old.cancel()

    try:
        logs_md = format_logs_md2(bid)
        stop_kb = InlineKeyboardMarkup([
            [InlineKeyboardButton("⏹ Sᴛᴏᴘ Lɪᴠᴇ Lᴏɢꜱ", callback_data=f"bact_stoplive_{bid}", style="danger")],
            [InlineKeyboardButton("🔙 Bᴀᴄᴋ",           callback_data=f"bot_{bid}", style="primary")],
        ])
        msg = await q.edit_message_text(
            logs_md,
            reply_markup=stop_kb,
            parse_mode=ParseMode.MARKDOWN_V2,
        )
        message_id = msg.message_id if hasattr(msg, "message_id") else q.message.message_id
    except Exception:
        message_id = q.message.message_id

    task = asyncio.create_task(
        _live_log_stream(ctx.bot, q.message.chat_id, message_id, bid, duration=90)
    )
    _live_log_tasks[bid] = task


async def cb_stop_live_logs(update: Update, ctx: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    await q.answer("⏹ Lɪᴠᴇ Lᴏɢ Sᴛʀᴇᴀᴍ Sᴛᴏᴘᴘᴇᴅ.")
    bid = q.data.split("bact_stoplive_", 1)[1]
    old = _live_log_tasks.pop(bid, None)
    if old and not old.done():
        old.cancel()
    try:
        logs_md = format_logs_md2(bid)
        await q.edit_message_text(
            logs_md,
            reply_markup=InlineKeyboardMarkup([
                [InlineKeyboardButton("🔄 Rᴇꜰʀᴇꜱʜ",    callback_data=f"bact_logs_{bid}", style="primary"),
                 InlineKeyboardButton("📡 Lɪᴠᴇ Lᴏɢꜱ", callback_data=f"bact_livelogs_{bid}", style="primary")],
                [InlineKeyboardButton("🔙 Bᴀᴄᴋ",       callback_data=f"bot_{bid}", style="primary")],
            ]),
            parse_mode=ParseMode.MARKDOWN_V2,
        )
    except Exception:
        pass


#  ERROR HANDLER

async def on_error(update: object, ctx: ContextTypes.DEFAULT_TYPE):
    err = ctx.error
    if isinstance(err, (TimedOut, NetworkError)):
        return
    if isinstance(err, RetryAfter):
        return
    if isinstance(err, Forbidden):
        # Bot was blocked by user or kicked from chat — ignore silently
        return
    if isinstance(err, BadRequest):
        msg = str(err).lower()
        # Ignore known harmless Telegram API edge-cases
        harmless = [
            "not modified",
            "query is too old",
            "query id is invalid",
            "message is not modified",
            "message to delete not found",
            "message to edit not found",
            "message can't be deleted",
            "have no rights to send a message",
            "bot was blocked by the user",
            "user is deactivated",
            "chat not found",
            "bot is not a member",
            "wrong type of the web page content",
        ]
        if any(x in msg for x in harmless):
            return
        # Log but don't crash for other bad requests
        log.warning("BadRequest in handler: %s", err)
        if isinstance(update, Update):
            try:
                if update.callback_query:
                    try:
                        await update.callback_query.answer(
                            "⚠️ Aᴄᴛɪᴏɴ Fᴀɪʟᴇᴅ. Pʟᴇᴀꜱᴇ Gᴏ Bᴀᴄᴋ Aɴᴅ Tʀʏ Aɢᴀɪɴ.",
                            show_alert=False,
                        )
                    except Exception:
                        pass
                elif update.message:
                    await update.message.reply_text(
                        "⚠️ <b>Sᴏᴍᴇᴛʜɪɴɢ Wᴇɴᴛ Wʀᴏɴɢ.</b> <b>Pʟᴇᴀꜱᴇ Tʀʏ Aɢᴀɪɴ.</b>",
                        parse_mode=ParseMode.HTML,
                    )
            except Exception:
                pass
        return
    log.error("Unhandled exception in handler", exc_info=err)
    if isinstance(update, Update):
        try:
            if update.callback_query:
                try:
                    await update.callback_query.answer(
                        "⚠️ Aɴ Eʀʀᴏʀ Oᴄᴄᴜʀʀᴇᴅ. Pʟᴇᴀꜱᴇ Tʀʏ Aɢᴀɪɴ.",
                        show_alert=False,
                    )
                except Exception:
                    pass
                # Try to edit the message so it doesn't get stuck
                try:
                    await update.callback_query.edit_message_text(
                        "⚠️ <b>Sᴏᴍᴇᴛʜɪɴɢ Wᴇɴᴛ Wʀᴏɴɢ.</b> <b>Pʟᴇᴀꜱᴇ Tᴀᴘ 🏠 Hᴏᴍᴇ Tᴏ Cᴏɴᴛɪɴᴜᴇ.</b>",
                        reply_markup=InlineKeyboardMarkup([
                            [InlineKeyboardButton("🏠 Hᴏᴍᴇ", callback_data="home", style="primary")]
                        ]),
                        parse_mode=ParseMode.HTML,
                    )
                except Exception:
                    pass
            elif update.message:
                await update.message.reply_text(
                    "⚠️ <b>Sᴏᴍᴇᴛʜɪɴɢ Wᴇɴᴛ Wʀᴏɴɢ.</b> <b>Pʟᴇᴀꜱᴇ Tʀʏ Aɢᴀɪɴ Oʀ Uꜱᴇ /start.</b>",
                    reply_markup=kb_main(),
                    parse_mode=ParseMode.HTML,
                )
        except Exception:
            pass

#  MAIN

def main():
    _raise_host_rlimits()

    if not Bot_token or Bot_token == "YOUR_BOT_TOKEN_HERE":
        print("❌ No token set!\nSet the BOT_TOKEN environment variable.")
        raise SystemExit(1)

    # separate per-bot files in HOSTED_BOT_USERS_DIR (runs instantly if already done)
    _hbu_migrate_from_db()

    threading.Thread(target=_pre_install_basic_packages, daemon=True).start()

    app = ApplicationBuilder().token(Bot_token).build()
    app.add_error_handler(on_error)

    app.add_handler(CommandHandler("start",          cmd_start))
    app.add_handler(CommandHandler("profile",        cmd_profile))
    app.add_handler(CommandHandler("admin_panel",    cmd_admin))
    app.add_handler(CommandHandler("logs",           cmd_logs))
    app.add_handler(CommandHandler("fetch_backup",   cmd_fetch_backup))
    app.add_handler(CommandHandler("restore_backup", cmd_restore_backup))

    app.add_handler(MessageHandler(filters.ALL & ~filters.COMMAND, on_message))

    app.add_handler(CallbackQueryHandler(cb_fj_verify,       pattern="^fj_verify$"))
    app.add_handler(CallbackQueryHandler(cb_home,            pattern="^home$"))
    app.add_handler(CallbackQueryHandler(cb_profile_refresh, pattern="^profile_refresh$"))
    app.add_handler(CallbackQueryHandler(cb_plans,           pattern="^plans$"))
    app.add_handler(CallbackQueryHandler(cb_plans_buy,       pattern="^plans_buy$"))
    app.add_handler(CallbackQueryHandler(cb_buy_plan,        pattern=r"^buy_plan_\w+$"))
    app.add_handler(CallbackQueryHandler(cb_gw_paid,         pattern=r"^gw_paid_.+"))
    app.add_handler(CallbackQueryHandler(cb_gw_home,         pattern=r"^gw_home_.+"))
    app.add_handler(CallbackQueryHandler(cb_redeem,          pattern="^redeem$"))
    app.add_handler(CallbackQueryHandler(cb_help,            pattern="^help$"))
    app.add_handler(CallbackQueryHandler(cb_bot_uptime,      pattern="^bot_uptime$"))
    app.add_handler(CallbackQueryHandler(cb_user_stats,      pattern="^user_stats$"))
    app.add_handler(CallbackQueryHandler(cb_pip_management,  pattern="^pip_management$"))
    app.add_handler(CallbackQueryHandler(cb_pip_install,     pattern="^pip_install$"))
    app.add_handler(CallbackQueryHandler(cb_pip_uninstall,   pattern="^pip_uninstall$"))
    app.add_handler(CallbackQueryHandler(cb_pip_error,       pattern="^pip_error$"))
    app.add_handler(CallbackQueryHandler(cb_upload,          pattern="^upload$"))
    app.add_handler(CallbackQueryHandler(cb_mybots,          pattern="^mybots$"))
    app.add_handler(CallbackQueryHandler(cb_bot_detail,      pattern=r"^bot_[a-z0-9]+$"))
    app.add_handler(CallbackQueryHandler(cb_bot_action,      pattern=r"^bact_(start|stop|restart|logs|delete|save|replace|transfer)_.+"))
    app.add_handler(CallbackQueryHandler(cb_live_logs,       pattern=r"^bact_livelogs_.+"))
    app.add_handler(CallbackQueryHandler(cb_stop_live_logs,  pattern=r"^bact_stoplive_.+"))

    app.add_handler(CallbackQueryHandler(cb_adm_panel,        pattern="^adm_panel$"))
    app.add_handler(CallbackQueryHandler(cb_adm_stats,        pattern="^adm_stats$"))
    app.add_handler(CallbackQueryHandler(cb_adm_bot_mgmt,     pattern="^adm_bot_mgmt$"))
    app.add_handler(CallbackQueryHandler(cb_adm_start_all,    pattern="^adm_start_all$"))
    app.add_handler(CallbackQueryHandler(cb_adm_cancel_start_all, pattern="^adm_cancel_start_all$"))
    app.add_handler(CallbackQueryHandler(cb_adm_stop_all,     pattern="^adm_stop_all$"))
    app.add_handler(CallbackQueryHandler(cb_adm_stopped_bots, pattern="^adm_stopped_bots$"))
    app.add_handler(CallbackQueryHandler(cb_adm_error_bots,   pattern="^adm_error_bots$"))
    app.add_handler(CallbackQueryHandler(cb_adm_running,      pattern="^adm_running$"))
    app.add_handler(CallbackQueryHandler(cb_adm_rbot,         pattern=r"^adm_rbot_.+"))
    app.add_handler(CallbackQueryHandler(cb_admbact,          pattern=r"^admbact_(stop|restart|start|logs|save|transfer)_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_pending,      pattern="^adm_pending$"))
    app.add_handler(CallbackQueryHandler(cb_adm_users_menu,   pattern="^adm_users_menu$"))
    app.add_handler(CallbackQueryHandler(cb_adm_users,        pattern="^adm_users$"))
    app.add_handler(CallbackQueryHandler(cb_adm_users,        pattern=r"^adm_users_page_\d+$"))
    app.add_handler(CallbackQueryHandler(cb_adm_premium_users, pattern="^adm_premium_users$"))
    app.add_handler(CallbackQueryHandler(cb_adm_premium_users, pattern=r"^adm_premium_users_page_\d+$"))
    app.add_handler(CallbackQueryHandler(cb_adm_banned_users,  pattern="^adm_banned_users$"))
    app.add_handler(CallbackQueryHandler(cb_adm_banned_users,  pattern=r"^adm_banned_users_page_\d+$"))
    app.add_handler(CallbackQueryHandler(cb_adm_find_user_id, pattern="^adm_find_user_id$"))
    app.add_handler(CallbackQueryHandler(cb_adm_user_det,     pattern=r"^adm_user_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_set_approval, pattern=r"^adm_set_approval_.+_(on|off)$"))
    app.add_handler(CallbackQueryHandler(cb_adm_approval_toggle, pattern="^adm_approval_toggle$"))
    app.add_handler(CallbackQueryHandler(cb_adm_approval_set, pattern=r"^adm_approval_set_(on|off)$"))
    app.add_handler(CallbackQueryHandler(cb_adm_ban,          pattern="^adm_ban$"))
    app.add_handler(CallbackQueryHandler(cb_adm_unban,        pattern="^adm_unban$"))
    app.add_handler(CallbackQueryHandler(cb_adm_ban_id,       pattern=r"^adm_ban_id_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_unban_id,     pattern=r"^adm_unban_id_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_broadcast,    pattern="^adm_broadcast$"))
    app.add_handler(CallbackQueryHandler(cb_adm_bc_cancel,    pattern="^adm_bc_cancel$"))
    app.add_handler(CallbackQueryHandler(cb_adm_bc_send,      pattern="^adm_bc_send$"))
    app.add_handler(CallbackQueryHandler(cb_adm_bot_broadcast,pattern="^adm_bot_broadcast$"))
    app.add_handler(CallbackQueryHandler(cb_adm_bb_pick,      pattern=r"^adm_bb_pick_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_del_broadcast,pattern="^adm_del_broadcast$"))
    app.add_handler(CallbackQueryHandler(cb_adm_delbc,        pattern=r"^adm_delbc_[^c].+"))
    app.add_handler(CallbackQueryHandler(cb_adm_delbc_confirm,pattern=r"^adm_delbc_confirm_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_del_custom_msg,pattern="^adm_del_custom_msg$"))
    app.add_handler(CallbackQueryHandler(cb_adm_del_msg_fwd_mode,pattern="^adm_del_msg_fwd_mode$"))
    app.add_handler(CallbackQueryHandler(cb_adm_delcm,        pattern=r"^adm_delcm_[^c].+"))
    app.add_handler(CallbackQueryHandler(cb_adm_delcm_confirm,pattern=r"^adm_delcm_confirm_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_force_del,    pattern=r"^adm_force_del_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_create_code,  pattern="^adm_create_code$"))
    app.add_handler(CallbackQueryHandler(cb_adm_cplan,        pattern=r"^adm_cplan_\w+"))
    app.add_handler(CallbackQueryHandler(cb_code_do_auto,     pattern="^adm_code_do_auto$"))
    app.add_handler(CallbackQueryHandler(cb_adm_code_do_custom,pattern="^adm_code_do_custom$"))
    app.add_handler(CallbackQueryHandler(cb_adm_give_sub,     pattern="^adm_give_sub$"))
    app.add_handler(CallbackQueryHandler(cb_adm_custom_ram,   pattern="^adm_custom_ram$"))
    app.add_handler(CallbackQueryHandler(cb_adm_customram_users,  pattern="^adm_customram_users$"))
    app.add_handler(CallbackQueryHandler(cb_adm_customram_users,  pattern=r"^adm_customram_users_page_\d+$"))
    app.add_handler(CallbackQueryHandler(cb_adm_customram_set,    pattern=r"^adm_customram_set_\-?\d+$"))
    app.add_handler(CallbackQueryHandler(cb_adm_customram_revoke, pattern=r"^adm_customram_revoke_\-?\d+$"))
    app.add_handler(CallbackQueryHandler(cb_adm_givesub_user, pattern=r"^adm_givesub_[0-9]+$"))
    app.add_handler(CallbackQueryHandler(cb_adm_gsplan,       pattern=r"^adm_gsplan_\w+_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_files_pick,   pattern="^adm_files_pick$"))
    app.add_handler(CallbackQueryHandler(cb_adm_files_pick,   pattern=r"^adm_files_page_\d+$"))
    app.add_handler(CallbackQueryHandler(cb_adm_ufiles,       pattern=r"^adm_ufiles_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_fdet,         pattern=r"^adm_fdet_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_fact,         pattern=r"^adm_fact_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_save_file_pick,pattern="^adm_save_file_pick$"))
    app.add_handler(CallbackQueryHandler(cb_adm_approve,      pattern=r"^adm_approve_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_reject,       pattern=r"^adm_reject_[0-9]+.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_reject_no_reason,pattern=r"^adm_reject_no_reason_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_add_users,       pattern="^adm_add_users$"))
    app.add_handler(CallbackQueryHandler(cb_adm_failed_bc_list,  pattern="^adm_failed_bc_list$"))
    app.add_handler(CallbackQueryHandler(cb_adm_failed_bc_txt,   pattern=r"^adm_failed_bc_txt_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_failed_bc_detail,pattern=r"^adm_failed_bc_(?!list|txt).+"))
    app.add_handler(CallbackQueryHandler(cb_adm_delete_users,    pattern="^adm_delete_users$"))
    app.add_handler(CallbackQueryHandler(cb_adm_force_join,   pattern="^adm_force_join$"))
    app.add_handler(CallbackQueryHandler(cb_adm_fj_toggle,    pattern=r"^adm_fj_(on|off)$"))
    app.add_handler(CallbackQueryHandler(cb_adm_fj_add_channel,  pattern="^adm_fj_add_channel$"))
    app.add_handler(CallbackQueryHandler(cb_adm_fj_remove_channel,pattern="^adm_fj_remove_channel$"))
    app.add_handler(CallbackQueryHandler(cb_adm_fj_del,       pattern=r"^adm_fj_del_\d+$"))
    app.add_handler(CallbackQueryHandler(cb_adm_set_qr,       pattern="^adm_set_qr$"))
    app.add_handler(CallbackQueryHandler(cb_adm_restore_qr,   pattern="^adm_restore_qr$"))
    app.add_handler(CallbackQueryHandler(cb_adm_set_upi,      pattern="^adm_set_upi$"))
    app.add_handler(CallbackQueryHandler(cb_adm_pay_mode,     pattern=r"^adm_pay_mode(_set_(manual|gateway))?$"))
    app.add_handler(CallbackQueryHandler(cb_adm_set_custom_uptime, pattern="^adm_set_custom_uptime$"))
    app.add_handler(CallbackQueryHandler(cb_adm_payments,     pattern="^adm_payments$"))
    app.add_handler(CallbackQueryHandler(cb_adm_pay_view,     pattern=r"^adm_pay_view_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_pay_verify,   pattern=r"^adm_pay_verify_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_pay_deny,     pattern=r"^adm_pay_deny_[0-9]+$"))
    app.add_handler(CallbackQueryHandler(cb_adm_replace_file, pattern="^adm_replace_file$"))
    app.add_handler(CallbackQueryHandler(cb_adm_replace_pick, pattern=r"^adm_replace_pick_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_github_import,pattern="^adm_github_import$"))
    app.add_handler(CallbackQueryHandler(cb_adm_del_error_files, pattern="^adm_del_error_files$"))
    app.add_handler(CallbackQueryHandler(cb_adm_del_stopped_bots, pattern="^adm_del_stopped_bots$"))
    app.add_handler(CallbackQueryHandler(cb_adm_security_bots,  pattern="^adm_security_bots$"))
    app.add_handler(CallbackQueryHandler(cb_adm_secbot,         pattern=r"^adm_secbot_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_force_start,    pattern=r"^adm_force_start_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_new_plan,        pattern="^adm_new_plan$"))
    app.add_handler(CallbackQueryHandler(cb_adm_manage_plans,    pattern="^adm_manage_plans$"))
    app.add_handler(CallbackQueryHandler(cb_adm_mplan,           pattern=r"^adm_mplan_.+"))
    app.add_handler(CallbackQueryHandler(cb_adm_gen_backup,      pattern="^adm_gen_backup$"))
    app.add_handler(CallbackQueryHandler(cb_adm_gen_backup_yes,  pattern="^adm_gen_backup_yes$"))
    app.add_handler(CallbackQueryHandler(cb_adm_gen_backup_no,   pattern="^adm_gen_backup_no$"))
    app.add_handler(CallbackQueryHandler(cb_adm_upload_backup,   pattern="^adm_upload_backup$"))

    async def post_init(application):
        global _cloud_bot_ref, _cloud_lock
        _cloud_lock = asyncio.Lock()
        _cloud_bot_ref = application.bot

        restored = await load_state(application.bot)
        if not restored:
            d = _load()
            _restore_stats.update({
                "files":   sum(len(u.get("bots", [])) for u in d.get("users", {}).values()),
                "users":   len(d.get("users", {})),
                "premium": sum(1 for u in d.get("users", {}).values() if u.get("plan", "free") != "free"),
                "banned":  len(d.get("bans", [])),
            })

        print_startup_dashboard(
            _restore_stats["files"], _restore_stats["users"],
            _restore_stats["premium"], _restore_stats["banned"],
            restored,
        )

        try:
            await _gw_resume_orders(application.bot)
        except Exception as _gw_err:
            log.warning("gateway order resume failed: %s", _gw_err)

        asyncio.create_task(_send_expiry_warnings(application))
        asyncio.create_task(_cloud_hourly_backup(application))
        asyncio.create_task(_bio_enforcer_loop(application))
        asyncio.create_task(_ram_enforcer_loop(application))
        asyncio.create_task(_zombie_reaper_loop(application))
        asyncio.create_task(_auto_delete_stopped_bots_loop(application))

    app.post_init = post_init

    log.info("Bot polling. Ready!")
    app.run_polling(drop_pending_updates=True)

if __name__ == "__main__":
    import time as _time
    keep_alive()  # Step 1: start Flask keep-alive server

    _RESTART_DELAY = 5
    _attempt = 0
    while True:
        _attempt += 1
        print(f"[WATCHDOG] Starting bot (attempt {_attempt})…")
        try:
            main()
        except SystemExit:
            pass
        except KeyboardInterrupt:
            print("[WATCHDOG] Stopped by user.")
            break
        except Exception as _e:
            print(f"[WATCHDOG] Bot crashed: {_e}")
        print(f"[WATCHDOG] Bot stopped. Restarting in {_RESTART_DELAY}s…")
        _time.sleep(_RESTART_DELAY)

