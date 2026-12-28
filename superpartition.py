"""Backwards-compatible shim re-exporting :mod:`sage_compendium.superpartition`."""

from __future__ import annotations

import sys
from pathlib import Path

_SRC_DIR = str(Path(__file__).resolve().parent / "src")
if _SRC_DIR not in sys.path:
    sys.path.insert(0, _SRC_DIR)

from sage_compendium.superpartition import (  # noqa: E402, F401
    BosonicPartition,
    BosonicPartitions,
    FermionicPartition,
    FermionicPartitions,
    Superpartition,
    Superpartitions,
    _BosonicPartitions,
    _FermionicPartitions,
    _Superpartitions,
    _compare_tuples,
)

__all__ = [
    "BosonicPartition",
    "BosonicPartitions",
    "FermionicPartition",
    "FermionicPartitions",
    "Superpartition",
    "Superpartitions",
    "_BosonicPartitions",
    "_FermionicPartitions",
    "_Superpartitions",
    "_compare_tuples",
]
