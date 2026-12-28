"""Backwards-compatible re-export of :mod:`sage_compendium.sage.superpartition`."""

from __future__ import annotations

from .sage.superpartition import (
    BosonicPartition,
    BosonicPartitions,
    FermionicPartition,
    FermionicPartitions,
    Superpartition,
    Superpartitions,
    _BosonicPartitions,
    _compare_tuples,
    _FermionicPartitions,
    _Superpartitions,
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
