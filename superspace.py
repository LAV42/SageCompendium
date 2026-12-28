"""Backwards-compatible shim re-exporting :mod:`sage_compendium.superspace`."""

from __future__ import annotations

import sys
from pathlib import Path

_SRC_DIR = str(Path(__file__).resolve().parent / "src")
if _SRC_DIR not in sys.path:
    sys.path.insert(0, _SRC_DIR)

from sage_compendium.superspace import (  # noqa: E402, F401
    HAS_SAGE_SINGULAR,
    Superspace,
    number_of_inversions,
    superspace,
)

__all__ = [
    "HAS_SAGE_SINGULAR",
    "Superspace",
    "number_of_inversions",
    "superspace",
]
