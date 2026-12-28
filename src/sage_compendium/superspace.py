"""Backwards-compatible re-export of :mod:`sage_compendium.sage.superspace`."""

from __future__ import annotations

from .sage.superspace import (
    HAS_SAGE_SINGULAR,
    Superspace,
    number_of_inversions,
    superspace,
)

__all__ = [
    "HAS_SAGE_SINGULAR",
    "Superspace",
    "superspace",
    "number_of_inversions",
]
