"""Portable, versioned JSON cache for exact symmetric superfunction transition tables.

Replaces legacy Python 2 Sage ``.sobj`` pickles with human- and agent-readable,
cross-platform JSON (plain ``.json`` or gzipped ``.json.gz``) storing exact rational
and rational-function expansions for tables such as:

- ``Jack_m``, ``m_Jack``, ``Galpha_p``, ``p_Galpha`` over ``Q(alpha)``
- ``Macdo_m``, ``m_Macdo``, ``Gqt_p``, ``p_Gqt`` over ``Q(q,t)``
- ``Schur_m``, ``m_Schur``, ``SchurBar_m``, ``m_SchurBar``,
  ``SchurStar_m``, ``m_SchurStar``, ``SchurBarStar_m``, ``m_SchurBarStar``,
  ``p_m``, ``m_p``, ``e_m``, ``m_e``, ``h_m``, ``m_h`` over ``Q``

Canonical string expressions use ``^`` for powers (e.g. ``"(q^2*t - 1)/(t^2 - 1)"``) so
the same cache files can be parsed natively in C by FLINT, in Python/SymPy, and in
SageMath (``SageCompendium``).
"""

from __future__ import annotations

import gzip
import json
import os
import re
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any, Callable, Mapping

import flint
import sympy as sp

from .n1.flint_engine import (
    FlintRatAlpha,
    FlintRatQT,
    flint_alpha_to_sympy,
    flint_e_m_sector,
    flint_g_alpha_p_sector,
    flint_g_qt_p_sector,
    flint_h_m_sector,
    flint_jack_sector_raw,
    flint_macdonald_sector_raw,
    flint_p_m_sector,
    flint_qt_to_sympy,
    fmpq_to_sympy,
    sympy_to_flint_alpha,
    sympy_to_flint_qt,
    sympy_to_fmpq,
)
from .n1.pieri import (
    pieri_s_m_sector_raw,
    pieri_sbar_m_sector_raw,
    pieri_sbarstar_m_sector_raw,
    pieri_sstar_m_sector_raw,
)
from .n1.superpartition import Superpartition

SCHEMA_VERSION = "1.0"
CACHE_FORMAT = "superpoly-sector-table"

DEFAULT_CACHE_DIR = Path(__file__).resolve().parents[2] / "data" / "cache"

TABLE_DOMAINS: dict[str, str] = {
    "Jack_m": "Q(alpha)",
    "m_Jack": "Q(alpha)",
    "Galpha_p": "Q(alpha)",
    "p_Galpha": "Q(alpha)",
    "Macdo_m": "Q(q,t)",
    "m_Macdo": "Q(q,t)",
    "Gqt_p": "Q(q,t)",
    "p_Gqt": "Q(q,t)",
    "Schur_m": "Q",
    "m_Schur": "Q",
    "SchurBar_m": "Q",
    "m_SchurBar": "Q",
    "SchurStar_m": "Q",
    "m_SchurStar": "Q",
    "SchurBarStar_m": "Q",
    "m_SchurBarStar": "Q",
    "p_m": "Q",
    "m_p": "Q",
    "e_m": "Q",
    "m_e": "Q",
    "h_m": "Q",
    "m_h": "Q",
}

DOMAIN_VARIABLES: dict[str, list[str]] = {
    "Q": [],
    "Q(alpha)": ["alpha"],
    "Q(q,t)": ["q", "t"],
}

_SECTOR_FILE_RE = re.compile(r"^sector_(\d+)_(\d+)\.json(\.gz)?$")


# ---------------------------------------------------------------------------
# Exact superpartition & coefficient codecs
# ---------------------------------------------------------------------------


def encode_superpartition(spart: Superpartition) -> str:
    """Encode ``Superpartition((2, 0), (3, 1))`` as canonical string ``'[2,0];[3,1]'``."""
    f = ",".join(str(x) for x in spart.fermionic)
    b = ",".join(str(x) for x in spart.bosonic)
    return f"[{f}];[{b}]"


def decode_superpartition(key: str) -> Superpartition:
    """Decode canonical string ``'[2,0];[3,1]'`` back into a ``Superpartition``."""
    parts = key.split(";")
    if len(parts) != 2:
        raise ValueError(f"Invalid encoded superpartition key: {key!r}")
    f_raw = parts[0].strip()
    b_raw = parts[1].strip()
    if not (f_raw.startswith("[") and f_raw.endswith("]") and b_raw.startswith("[") and b_raw.endswith("]")):
        raise ValueError(f"Invalid encoded superpartition key: {key!r}")
    f_body = f_raw[1:-1].strip()
    b_body = b_raw[1:-1].strip()
    ferm = tuple(int(x) for x in f_body.split(",")) if f_body else ()
    bos = tuple(int(x) for x in b_body.split(",")) if b_body else ()
    return Superpartition(ferm, bos)


def encode_coeff(val: Any, domain: str) -> str:
    """Encode an exact scalar/rational-function value into a canonical portable string."""
    if domain == "Q":
        if isinstance(val, flint.fmpq):
            return str(val)
        if isinstance(val, (int, flint.fmpz)):
            return str(int(val))
        if isinstance(val, Fraction):
            return str(flint.fmpq(val.numerator, val.denominator))
        if isinstance(val, str):
            return str(flint.fmpq(val))
        return str(sympy_to_fmpq(val))
    if domain == "Q(alpha)":
        if isinstance(val, FlintRatAlpha):
            return val.to_str()
        if isinstance(val, str):
            return FlintRatAlpha.from_str(val).to_str()
        if isinstance(val, (int, flint.fmpz, flint.fmpq)):
            return FlintRatAlpha(val).to_str()
        return sympy_to_flint_alpha(val).to_str()
    if domain == "Q(q,t)":
        if isinstance(val, FlintRatQT):
            return val.to_str()
        if isinstance(val, str):
            return FlintRatQT.from_str(val).to_str()
        if isinstance(val, (int, flint.fmpz, flint.fmpq)):
            return FlintRatQT(val).to_str()
        return sympy_to_flint_qt(val).to_str()
    raise ValueError(f"Unknown coefficient domain {domain!r}")


def decode_coeff(s: str, domain: str, backend: str = "flint") -> Any:
    """Decode a canonical string back into FLINT, SymPy, or raw string."""
    if backend == "raw":
        return s
    if domain == "Q":
        qval = flint.fmpq(s)
        if backend == "flint":
            return qval
        if backend == "sympy":
            return fmpq_to_sympy(qval)
    elif domain == "Q(alpha)":
        aval = FlintRatAlpha.from_str(s)
        if backend == "flint":
            return aval
        if backend == "sympy":
            return flint_alpha_to_sympy(aval)
    elif domain == "Q(q,t)":
        qtval = FlintRatQT.from_str(s)
        if backend == "flint":
            return qtval
        if backend == "sympy":
            return flint_qt_to_sympy(qtval)
    else:
        raise ValueError(f"Unknown coefficient domain {domain!r}")
    raise ValueError(f"Unknown backend {backend!r}; expected 'flint', 'sympy', or 'raw'")


def _default_compute_table(table: str, n: int, m: int) -> dict[Superpartition, dict[Superpartition, Any]]:
    """Built-in FLINT/Pieri compute providers for standard superfunction tables."""
    providers: dict[str, Callable[[int, int], tuple[dict, dict]]] = {
        "Jack_m": flint_jack_sector_raw,
        "m_Jack": flint_jack_sector_raw,
        "Macdo_m": flint_macdonald_sector_raw,
        "m_Macdo": flint_macdonald_sector_raw,
        "Galpha_p": flint_g_alpha_p_sector,
        "p_Galpha": flint_g_alpha_p_sector,
        "Gqt_p": flint_g_qt_p_sector,
        "p_Gqt": flint_g_qt_p_sector,
        "Schur_m": pieri_s_m_sector_raw,
        "m_Schur": pieri_s_m_sector_raw,
        "SchurBar_m": pieri_sbar_m_sector_raw,
        "m_SchurBar": pieri_sbar_m_sector_raw,
        "SchurStar_m": pieri_sstar_m_sector_raw,
        "m_SchurStar": pieri_sstar_m_sector_raw,
        "SchurBarStar_m": pieri_sbarstar_m_sector_raw,
        "m_SchurBarStar": pieri_sbarstar_m_sector_raw,
        "p_m": flint_p_m_sector,
        "m_p": flint_p_m_sector,
        "e_m": flint_e_m_sector,
        "m_e": flint_e_m_sector,
        "h_m": flint_h_m_sector,
        "m_h": flint_h_m_sector,
    }
    if table not in providers:
        raise ValueError(
            f"No built-in compute provider for table {table!r}; pass an explicit compute_fn"
        )
    fwd, inv = providers[table](n, m)
    is_inverse = table.startswith(("m_", "p_G"))
    return inv if is_inverse else fwd


# ---------------------------------------------------------------------------
# SuperpolyCache
# ---------------------------------------------------------------------------


class SuperpolyCache:
    """Portable, versioned JSON cache for exact N=1 symmetric superfunction sector tables.

    Stores each ``(table, n, m)`` sector in ``<root>/<table>/sector_<n>_<m>.json``
    (or ``.json.gz`` when ``compress=True``). Reads transparently detect plain or gzipped
    files. Writes are atomic via temporary file + ``os.replace``.
    """

    def __init__(self, root: str | Path | None = None, *, compress: bool = False) -> None:
        self.root = Path(root) if root is not None else DEFAULT_CACHE_DIR
        self.compress = compress

    def _validate_table_name(self, table: str) -> str:
        if not table or "/" in table or "\\" in table or ".." in table:
            raise ValueError(f"Invalid table name: {table!r}")
        return table

    def sector_path(
        self, table: str, n: int, m: int, *, compress: bool | None = None
    ) -> Path:
        """Return canonical path for ``(table, n, m)``."""
        table = self._validate_table_name(table)
        use_gz = self.compress if compress is None else compress
        ext = ".json.gz" if use_gz else ".json"
        return self.root / table / f"sector_{n}_{m}{ext}"

    def _find_existing_path(self, table: str, n: int, m: int) -> Path | None:
        p_plain = self.sector_path(table, n, m, compress=False)
        p_gz = self.sector_path(table, n, m, compress=True)
        if self.compress:
            if p_gz.is_file():
                return p_gz
            if p_plain.is_file():
                return p_plain
        else:
            if p_plain.is_file():
                return p_plain
            if p_gz.is_file():
                return p_gz
        return None

    def has_sector(self, table: str, n: int, m: int) -> bool:
        """Return True if sector ``(n, m)`` is cached on disk (plain or gzipped)."""
        return self._find_existing_path(table, n, m) is not None

    def list_sectors(
        self, table: str | None = None
    ) -> list[tuple[int, int]] | dict[str, list[tuple[int, int]]]:
        """List cached ``(n, m)`` sectors for one table or for all tables in the cache."""
        if table is not None:
            tdir = self.root / self._validate_table_name(table)
            if not tdir.is_dir():
                return []
            sectors: set[tuple[int, int]] = set()
            for entry in tdir.iterdir():
                m_re = _SECTOR_FILE_RE.match(entry.name)
                if m_re:
                    sectors.add((int(m_re.group(1)), int(m_re.group(2))))
            return sorted(sectors)

        if not self.root.is_dir():
            return {}
        out: dict[str, list[tuple[int, int]]] = {}
        for sub in sorted(self.root.iterdir()):
            if sub.is_dir():
                secs = self.list_sectors(sub.name)
                assert isinstance(secs, list)
                if secs:
                    out[sub.name] = secs
        return out

    def save_sector(
        self,
        table: str,
        n: int,
        m: int,
        data: Mapping[Superpartition, Mapping[Superpartition, Any]],
        *,
        domain: str | None = None,
        compress: bool | None = None,
        metadata: Mapping[str, Any] | None = None,
    ) -> Path:
        """Serialize and atomically write a sector table to plain or gzipped JSON."""
        table = self._validate_table_name(table)
        dom = domain or TABLE_DOMAINS.get(table)
        if dom is None:
            raise ValueError(
                f"Unknown domain for custom table {table!r}; specify domain='Q' | 'Q(alpha)' | 'Q(q,t)'"
            )
        if dom not in DOMAIN_VARIABLES:
            raise ValueError(f"Unsupported domain {dom!r}; expected one of {tuple(DOMAIN_VARIABLES)}")

        entries: dict[str, dict[str, str]] = {}
        for sp_src, row in data.items():
            encoded_row: dict[str, str] = {}
            for sp_dst, coeff in row.items():
                c_str = encode_coeff(coeff, dom)
                if c_str != "0":
                    encoded_row[encode_superpartition(sp_dst)] = c_str
            entries[encode_superpartition(sp_src)] = encoded_row

        payload: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "format": CACHE_FORMAT,
            "table": table,
            "sector": [int(n), int(m)],
            "domain": dom,
            "variables": list(DOMAIN_VARIABLES[dom]),
            "dimension": len(entries),
            "entries": entries,
        }
        if metadata:
            payload["metadata"] = dict(metadata)

        use_gz = self.compress if compress is None else compress
        dest = self.sector_path(table, n, m, compress=use_gz)
        dest.parent.mkdir(parents=True, exist_ok=True)

        # Atomic write in destination directory
        fd, tmp_name = tempfile.mkstemp(dir=dest.parent, prefix=f".{dest.name}.", suffix=".tmp")
        tmp_path = Path(tmp_name)
        try:
            os.close(fd)
            if use_gz:
                with gzip.open(tmp_path, "wt", encoding="utf-8") as fh:
                    json.dump(payload, fh, indent=2, sort_keys=False)
            else:
                with open(tmp_path, "w", encoding="utf-8") as fh:
                    json.dump(payload, fh, indent=2, sort_keys=False)
                    fh.write("\n")
            os.replace(tmp_path, dest)
        except Exception:
            if tmp_path.exists():
                tmp_path.unlink()
            raise
        return dest

    def read_payload(self, table: str, n: int, m: int) -> dict[str, Any]:
        """Read and validate the raw JSON envelope for ``(table, n, m)``."""
        path = self._find_existing_path(table, n, m)
        if path is None:
            raise FileNotFoundError(
                f"Cached sector ({n}, {m}) for table {table!r} not found in {self.root}"
            )
        if path.suffix == ".gz":
            with gzip.open(path, "rt", encoding="utf-8") as fh:
                payload = json.load(fh)
        else:
            with open(path, "r", encoding="utf-8") as fh:
                payload = json.load(fh)

        if payload.get("format") != CACHE_FORMAT:
            raise ValueError(f"Unexpected cache format in {path}: {payload.get('format')!r}")
        ver = payload.get("schema_version")
        if ver != SCHEMA_VERSION:
            raise ValueError(
                f"Unsupported schema_version {ver!r} in {path} (expected {SCHEMA_VERSION!r})"
            )
        if tuple(payload.get("sector", ())) != (int(n), int(m)):
            raise ValueError(
                f"Sector mismatch in {path}: expected {(n, m)}, found {payload.get('sector')!r}"
            )
        return payload

    def load_sector(
        self,
        table: str,
        n: int,
        m: int,
        *,
        backend: str = "flint",
    ) -> dict[Superpartition, dict[Superpartition, Any]]:
        """Load a cached sector table as ``{Superpartition: {Superpartition: coeff}}``.

        Parameters
        ----------
        backend : 'flint' (default, zero SymPy), 'sympy', or 'raw' (exact strings).
        """
        payload = self.read_payload(table, n, m)
        dom = payload["domain"]
        out: dict[Superpartition, dict[Superpartition, Any]] = {}
        for src_key, row in payload["entries"].items():
            sp_src = decode_superpartition(src_key)
            out[sp_src] = {
                decode_superpartition(dst_key): decode_coeff(c_str, dom, backend=backend)
                for dst_key, c_str in row.items()
            }
        return out

    def get_or_compute(
        self,
        table: str,
        n: int,
        m: int,
        compute_fn: Callable[[int, int], Mapping[Superpartition, Mapping[Superpartition, Any]]] | None = None,
        *,
        domain: str | None = None,
        backend: str = "flint",
        save: bool = True,
        compress: bool | None = None,
    ) -> dict[Superpartition, dict[Superpartition, Any]]:
        """Load sector from cache if present; otherwise compute, optionally cache, and return."""
        if self.has_sector(table, n, m):
            return self.load_sector(table, n, m, backend=backend)

        dom = domain or TABLE_DOMAINS.get(table)
        if dom is None:
            raise ValueError(f"Specify domain for custom table {table!r}")
        raw_data = compute_fn(n, m) if compute_fn is not None else _default_compute_table(table, n, m)
        if save:
            self.save_sector(table, n, m, raw_data, domain=dom, compress=compress)

        # Convert raw_data to requested backend cleanly
        out: dict[Superpartition, dict[Superpartition, Any]] = {}
        for sp_src, row in raw_data.items():
            out[sp_src] = {
                sp_dst: decode_coeff(encode_coeff(c, dom), dom, backend=backend)
                if not _matches_backend(c, dom, backend)
                else c
                for sp_dst, c in row.items()
                if not _is_zero_any(c)
            }
        return out

    def delete_sector(self, table: str, n: int, m: int) -> bool:
        """Delete plain and/or gzipped cache files for ``(table, n, m)``."""
        removed = False
        for use_gz in (False, True):
            p = self.sector_path(table, n, m, compress=use_gz)
            if p.is_file():
                p.unlink()
                removed = True
        return removed

    def clear(self, table: str | None = None) -> int:
        """Remove cached sector files for one table or the entire cache directory."""
        count = 0
        if table is not None:
            tdir = self.root / self._validate_table_name(table)
            if tdir.is_dir():
                for entry in list(tdir.iterdir()):
                    if _SECTOR_FILE_RE.match(entry.name):
                        entry.unlink()
                        count += 1
            return count
        if not self.root.is_dir():
            return 0
        for sub in list(self.root.iterdir()):
            if sub.is_dir():
                count += self.clear(sub.name)
        return count


def _is_zero_any(c: Any) -> bool:
    if isinstance(c, (FlintRatAlpha, FlintRatQT)):
        return c.is_zero()
    if isinstance(c, str):
        return c.strip() == "0"
    return c == 0


def _matches_backend(c: Any, domain: str, backend: str) -> bool:
    if backend == "raw":
        return isinstance(c, str)
    if backend == "flint":
        if domain == "Q":
            return isinstance(c, flint.fmpq)
        if domain == "Q(alpha)":
            return isinstance(c, FlintRatAlpha)
        if domain == "Q(q,t)":
            return isinstance(c, FlintRatQT)
    if backend == "sympy":
        return isinstance(c, sp.Expr)
    return False


__all__ = [
    "CACHE_FORMAT",
    "DEFAULT_CACHE_DIR",
    "DOMAIN_VARIABLES",
    "SCHEMA_VERSION",
    "TABLE_DOMAINS",
    "SuperpolyCache",
    "decode_coeff",
    "decode_superpartition",
    "encode_coeff",
    "encode_superpartition",
]
