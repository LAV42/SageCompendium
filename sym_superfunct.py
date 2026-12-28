"""Backwards-compatible shim re-exporting :mod:`sage_compendium.algebra`."""

from __future__ import annotations

import sys
from pathlib import Path

_SRC_DIR = str(Path(__file__).resolve().parent / "src")
if _SRC_DIR not in sys.path:
    sys.path.insert(0, _SRC_DIR)

from sage_compendium.algebra import (  # noqa: E402, F401
    _CACHE_DIR,
    SymSuperfunctionsAlgebra,
    normalize_coefficients,
    part_scalar_jack,
    unique_perm_list_elements,
    unique_permutations,
)

__all__ = [
    "_CACHE_DIR",
    "SymSuperfunctionsAlgebra",
    "normalize_coefficients",
    "part_scalar_jack",
    "unique_perm_list_elements",
    "unique_permutations",
]
