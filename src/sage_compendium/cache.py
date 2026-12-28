"""Portable JSON cache for precomputed superpolynomial expansions.

Replaces fragile SageMath 8.1 / Python 2 ``.sobj`` pickle files with a clean,
versioned, human-readable JSON (or gzipped JSON) format that works identically
across Python 3, SageMath 9-10+, and ``superpoly``. Legacy ``.sobj`` files are
still supported as a read-only fallback when running inside SageMath.
"""

from __future__ import annotations

import gzip
import json
import os
import tempfile
from pathlib import Path
from typing import Any, Callable, Mapping

CACHE_FORMAT_ID = "sage-compendium-cache"
CACHE_SCHEMA_VERSION = 1

DEFAULT_CACHE_DIR = Path(__file__).resolve().parents[2] / "super_cache"


def encode_sector_key(sector: tuple[int, int]) -> str:
    """Encode a sector ``(n, m)`` as a canonical JSON object key ``'n,m'``."""
    n, m = sector
    return f"{int(n)},{int(m)}"


def decode_sector_key(key: str) -> tuple[int, int]:
    """Decode a canonical sector key ``'n,m'`` back to ``(n, m)``."""
    parts = key.split(",")
    if len(parts) != 2:
        raise ValueError(f"Invalid sector key {key!r}; expected 'n,m'")
    return (int(parts[0]), int(parts[1]))


def _extract_ferm_bos(spart: Any) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Extract ``(fermionic, bosonic)`` integer tuples from any superpartition object."""
    if hasattr(spart, "fermionic") and hasattr(spart, "bosonic"):
        return (
            tuple(int(x) for x in spart.fermionic),
            tuple(int(x) for x in spart.bosonic if int(x) != 0),
        )
    if isinstance(spart, str):
        return decode_spart_key(spart)
    # SageCompendium Superpartition or 2-element list/tuple [ferm, bos]
    return (
        tuple(int(x) for x in spart[0]),
        tuple(int(x) for x in spart[1] if int(x) != 0),
    )


def encode_spart_key(spart: Any) -> str:
    """Encode a superpartition as a canonical string ``'a1,a2;b1,b2'``."""
    ferm, bos = _extract_ferm_bos(spart)
    f_str = ",".join(str(x) for x in ferm)
    b_str = ",".join(str(x) for x in bos)
    return f"{f_str};{b_str}"


def decode_spart_key(key: str) -> tuple[tuple[int, ...], tuple[int, ...]]:
    """Decode ``'a1,a2;b1,b2'`` or ``superpoly`` ``'[a1,a2];[b1,b2]'`` back to integer tuples."""
    if ";" not in key:
        raise ValueError(f"Invalid superpartition key {key!r}; expected 'ferm;bos'")
    f_str, b_str = key.split(";", 1)
    f_str = f_str.strip().strip("[]")
    b_str = b_str.strip().strip("[]")
    ferm = tuple(int(x) for x in f_str.split(",") if x.strip())
    bos = tuple(int(x) for x in b_str.split(",") if x.strip())
    return (ferm, bos)


def _default_spart_builder(ferm: tuple[int, ...], bos: tuple[int, ...]) -> tuple[tuple[int, ...], tuple[int, ...]]:
    return (ferm, bos)


def _default_coeff_parser(raw: str) -> str:
    return raw


class SuperCache:
    """Portable JSON cache manager with graceful legacy ``.sobj`` fallback.

    Parameters
    ----------
    cache_dir:
        Directory holding cache files. Defaults to ``<repo>/super_cache``.
    compress:
        When ``True``, writes gzip-compressed ``.json.gz`` files; otherwise
        writes plain UTF-8 ``.json`` files. Both extensions are always read.
    """

    def __init__(
        self,
        cache_dir: str | os.PathLike[str] | None = None,
        compress: bool = False,
    ) -> None:
        self.cache_dir = Path(cache_dir) if cache_dir is not None else DEFAULT_CACHE_DIR
        self.compress = compress

    def json_path(self, name: str, compressed: bool | None = None) -> Path:
        use_gz = self.compress if compressed is None else compressed
        suffix = ".json.gz" if use_gz else ".json"
        return self.cache_dir / f"{name}{suffix}"

    def legacy_sobj_path(self, name: str) -> Path:
        return self.cache_dir / f"{name}.sobj"

    def _read_json_payload(self, name: str) -> dict[str, Any] | None:
        plain = self.json_path(name, compressed=False)
        gz = self.json_path(name, compressed=True)
        if plain.is_file():
            with plain.open("r", encoding="utf-8") as fh:
                payload = json.load(fh)
        elif gz.is_file():
            with gzip.open(gz, "rt", encoding="utf-8") as fh:
                payload = json.load(fh)
        else:
            return None

        if not isinstance(payload, dict) or payload.get("format") != CACHE_FORMAT_ID:
            raise ValueError(f"Unrecognized cache file format for {name!r}")
        return payload

    def _write_json_payload(self, name: str, payload: dict[str, Any]) -> Path:
        self.cache_dir.mkdir(parents=True, exist_ok=True)
        target = self.json_path(name)
        fd, tmp_name = tempfile.mkstemp(
            dir=str(self.cache_dir),
            prefix=f".{name}.",
            suffix=".tmp",
        )
        os.close(fd)
        tmp_path = Path(tmp_name)
        try:
            if self.compress:
                with gzip.open(tmp_path, "wt", encoding="utf-8") as fh:
                    json.dump(payload, fh, sort_keys=True, separators=(",", ":"))
            else:
                with tmp_path.open("w", encoding="utf-8") as fh:
                    json.dump(payload, fh, sort_keys=True, indent=2)
            os.replace(tmp_path, target)
        except Exception:
            tmp_path.unlink(missing_ok=True)
            raise
        return target

    @staticmethod
    def _serialize_sector_dict(
        sector_dict: Mapping[Any, Mapping[Any, Any]],
    ) -> dict[str, dict[str, str]]:
        out: dict[str, dict[str, str]] = {}
        for outer_spart, inner_map in sector_dict.items():
            outer_key = encode_spart_key(outer_spart)
            out[outer_key] = {
                encode_spart_key(inner_spart): str(coeff)
                for inner_spart, coeff in inner_map.items()
            }
        return out

    @staticmethod
    def _deserialize_sector_dict(
        raw_sector: Mapping[str, Mapping[str, str]],
        spart_builder: Callable[[tuple[int, ...], tuple[int, ...]], Any],
        coeff_parser: Callable[[str], Any],
    ) -> dict[Any, dict[Any, Any]]:
        out: dict[Any, dict[Any, Any]] = {}
        for outer_key, inner_raw in raw_sector.items():
            outer_sp = spart_builder(*decode_spart_key(outer_key))
            out[outer_sp] = {
                spart_builder(*decode_spart_key(inner_key)): coeff_parser(coeff_str)
                for inner_key, coeff_str in inner_raw.items()
            }
        return out

    def load_basis_cache(
        self,
        name: str,
        spart_builder: Callable[[tuple[int, ...], tuple[int, ...]], Any] | None = None,
        coeff_parser: Callable[[str], Any] | None = None,
        allow_legacy_sobj: bool = True,
    ) -> dict[tuple[int, int], dict[Any, dict[Any, Any]]]:
        """Load cached sectors for ``name`` (e.g. ``'Jack_m'``, ``'Macdo_m'``).

        Prefers portable JSON caches (``.json`` / ``.json.gz``). If none exist
        and ``allow_legacy_sobj`` is ``True``, attempts to read legacy Sage
        ``.sobj`` files via ``sage.structure.sage_object.load``, returning an
        empty dict gracefully if unpickling fails (for instance on Sage 8.1
        Python 2 pickles).
        """
        sp_build = spart_builder or _default_spart_builder
        c_parse = coeff_parser or _default_coeff_parser

        try:
            payload = self._read_json_payload(name)
        except Exception:
            payload = None

        if payload is not None:
            raw_sectors = payload.get("sectors", {})
            result: dict[tuple[int, int], dict[Any, dict[Any, Any]]] = {}
            for sec_key, sec_data in raw_sectors.items():
                sector = decode_sector_key(sec_key)
                result[sector] = self._deserialize_sector_dict(sec_data, sp_build, c_parse)
            return result

        if allow_legacy_sobj:
            sobj = self.legacy_sobj_path(name)
            if sobj.is_file():
                try:
                    from sage.structure.sage_object import load as sage_load

                    loaded = sage_load(str(sobj))
                    if isinstance(loaded, dict):
                        return loaded
                except Exception:
                    return {}
        return {}

    def save_basis_cache(
        self,
        name: str,
        cache_dict: Mapping[tuple[int, int], Mapping[Any, Mapping[Any, Any]]],
    ) -> Path:
        """Persist an entire basis cache dictionary atomically as portable JSON."""
        sectors_json: dict[str, dict[str, dict[str, str]]] = {}
        for sector, sec_data in cache_dict.items():
            sectors_json[encode_sector_key(sector)] = self._serialize_sector_dict(sec_data)
        payload = {
            "format": CACHE_FORMAT_ID,
            "version": CACHE_SCHEMA_VERSION,
            "basis": name,
            "sectors": sectors_json,
        }
        return self._write_json_payload(name, payload)

    def update_sector(
        self,
        name: str,
        sector: tuple[int, int],
        sector_dict: Mapping[Any, Mapping[Any, Any]],
    ) -> Path:
        """Merge a single computed sector into the on-disk portable JSON cache."""
        try:
            payload = self._read_json_payload(name)
        except Exception:
            payload = None
        if payload is None:
            payload = {
                "format": CACHE_FORMAT_ID,
                "version": CACHE_SCHEMA_VERSION,
                "basis": name,
                "sectors": {},
            }
        payload.setdefault("sectors", {})[encode_sector_key(sector)] = (
            self._serialize_sector_dict(sector_dict)
        )
        return self._write_json_payload(name, payload)

    def available_sectors(self, name: str) -> list[tuple[int, int]]:
        """List sectors available in the portable JSON cache for ``name``."""
        try:
            payload = self._read_json_payload(name)
        except Exception:
            return []
        if payload is None:
            return []
        return sorted(decode_sector_key(k) for k in payload.get("sectors", {}).keys())
