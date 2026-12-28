"""Modular SageMath 9-10+ ``CombinatorialFreeModule`` layer for ``sage_compendium``.

Importing ``sage_compendium.sage.superspace`` works in pure Python when
``backend="superpoly"`` is used. SageMath parent/algebra classes
(:class:`Superpartition`, :class:`Superpartitions`,
:class:`SymSuperfunctionsAlgebra`) are exposed lazily so importing this
subpackage in a pure-Python environment never fails with ``ImportError``.
"""

from __future__ import annotations

import importlib
from typing import Any

from .superspace import HAS_SAGE_SINGULAR, Superspace, number_of_inversions, superspace

_LAZY_EXPORTS = {
    "BosonicPartition": ".superpartition",
    "BosonicPartitions": ".superpartition",
    "FermionicPartition": ".superpartition",
    "FermionicPartitions": ".superpartition",
    "Superpartition": ".superpartition",
    "Superpartitions": ".superpartition",
    "_BosonicPartitions": ".superpartition",
    "_FermionicPartitions": ".superpartition",
    "_Superpartitions": ".superpartition",
    "_compare_tuples": ".superpartition",
    "SymSuperfunctionsAlgebra": ".algebra",
    "N2SymSuperfunctionsAlgebra": ".n2_algebra",
    "N2Superpartitions": ".n2_algebra",
    "N2Bases": ".n2_algebra",
    "N2Basis": ".n2_algebra",
    "N2Monomial": ".n2_algebra",
    "N2Powersum": ".n2_algebra",
    "N2Elementary": ".n2_algebra",
    "N2Homogeneous": ".n2_algebra",
    "N2Jack": ".n2_algebra",
    "Bases": ".bases_common",
    "Basis": ".bases_common",
    "MultiplicativeBasis": ".bases_common",
    "Monomial": ".bases_classical",
    "Powersum": ".bases_classical",
    "Elementary": ".bases_classical",
    "Homogeneous": ".bases_classical",
    "Galpha": ".bases_classical",
    "Gqt": ".bases_classical",
    "Schur": ".bases_schur",
    "SchurBar": ".bases_schur",
    "SchurStar": ".bases_schur",
    "SchurBarStar": ".bases_schur",
    "Jack": ".bases_orthogonal",
    "Macdonald": ".bases_orthogonal",
    "MorphismsMixin": ".morphisms",
    "normalize_coefficients": ".bases_common",
    "part_scalar_jack": ".bases_common",
    "unique_permutations": ".bases_common",
    "unique_perm_list_elements": ".bases_common",
}


def __getattr__(name: str) -> Any:
    if name in _LAZY_EXPORTS:
        mod = importlib.import_module(_LAZY_EXPORTS[name], __name__)
        return getattr(mod, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


__all__ = [
    "HAS_SAGE_SINGULAR",
    "Superspace",
    "superspace",
    "number_of_inversions",
    *_LAZY_EXPORTS.keys(),
]
