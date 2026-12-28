"""Backwards-compatible root package shim re-exporting from ``sage_compendium``."""

from __future__ import annotations

import sys
from pathlib import Path

_SRC_DIR = str(Path(__file__).resolve().parent / "src")
if _SRC_DIR not in sys.path:
    sys.path.insert(0, _SRC_DIR)

from sage_compendium import (  # noqa: E402
    HAS_SAGE,
    HAS_SUPERPOLY,
    SuperCache,
    SuperpolyBackend,
    Superspace,
    __getattr__,
    __version__,
    backend,
    cache,
    get_backend,
    pieri,
    super_init,
    superpoly_available,
    superspace,
    use_superpoly_backend,
)

__all__ = [
    "__version__",
    "HAS_SAGE",
    "HAS_SUPERPOLY",
    "BosonicPartition",
    "BosonicPartitions",
    "FermionicPartition",
    "FermionicPartitions",
    "SuperCache",
    "Superpartition",
    "Superpartitions",
    "SuperpolyBackend",
    "Superspace",
    "SymSuperfunctionsAlgebra",
    "backend",
    "cache",
    "get_backend",
    "pieri",
    "super_init",
    "superpoly_available",
    "superspace",
    "use_superpoly_backend",
]
