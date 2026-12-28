"""``sage_compendium``: Unified N=1 & N=2 Symmetric Superpolynomials Library (arXiv:1903.07777, 1511.05002, 1801.02421).

Works directly in standard Python 3 with zero SageMath dependency via the
bundled FLINT / optional C++20 computational core (:mod:`sage_compendium.n1`,
:mod:`sage_compendium.n2`, :mod:`sage_compendium.core`), while providing a full
modular SageMath 9-10+ ``CombinatorialFreeModule`` layer under
:mod:`sage_compendium.sage` (loaded lazily when SageMath is installed).
"""

from __future__ import annotations

import importlib.util
from typing import Any

from . import backend, cache, core, n1, n2, pieri, sage
from .backend import (
    HAS_CORE,
    HAS_SUPERPOLY,
    CoreBackend,
    SuperpolyBackend,
    core_available,
    get_backend,
    superpoly_available,
    use_core_backend,
    use_superpoly_backend,
)
from .cache import SuperCache
from .core import HAS_NATIVE
from .sage.superspace import Superspace, superspace

__version__ = "3.0.1"

HAS_SAGE: bool = importlib.util.find_spec("sage") is not None

_SAGE_EXPORTS = {
    "BosonicPartition": ".sage.superpartition",
    "BosonicPartitions": ".sage.superpartition",
    "FermionicPartition": ".sage.superpartition",
    "FermionicPartitions": ".sage.superpartition",
    "Superpartition": ".sage.superpartition",
    "Superpartitions": ".sage.superpartition",
    "_Superpartitions": ".sage.superpartition",
    "SymSuperfunctionsAlgebra": ".sage.algebra",
    "N2SymSuperfunctionsAlgebra": ".sage.n2_algebra",
    "unique_permutations": ".sage.bases_common",
    "unique_perm_list_elements": ".sage.bases_common",
    "part_scalar_jack": ".sage.bases_common",
    "normalize_coefficients": ".sage.bases_common",
}


def __getattr__(name: str) -> Any:
    if name in _SAGE_EXPORTS:
        import importlib

        mod = importlib.import_module(_SAGE_EXPORTS[name], __name__)
        return getattr(mod, name)
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def super_init(namespace: dict[str, Any] | None = None, verbose: bool = True) -> dict[str, Any]:
    """Initialize standard Compendium ring and classical bases inside SageMath.

    If ``namespace`` is provided, binds ``QQqta``, ``Sym``, ``Sparts``, ``p``,
    ``m``, ``e``, ``h`` into that mapping and returns the dict.
    """
    from sage.rings.rational_field import QQ

    from .algebra import SymSuperfunctionsAlgebra
    from .superpartition import Superpartitions

    QQqta = QQ["q", "t", "alpha"].fraction_field()
    Sym = SymSuperfunctionsAlgebra(QQqta)
    Sparts = Superpartitions()
    env = {
        "QQqta": QQqta,
        "Sym": Sym,
        "Sparts": Sparts,
        "p": Sym.Powersum(),
        "m": Sym.Monomial(),
        "e": Sym.Elementary(),
        "h": Sym.Homogeneous(),
    }
    if verbose:
        print(f"Defining QQqta as {QQqta}")
        print(f"Defining Sym as {Sym}")
        print("Defining m, p, e, h as monomial, powersum, elementary, and homogeneous bases")
        print(f"Defining Sparts as {Sparts}")
    if namespace is not None:
        namespace.update(env)
    return env


__all__ = [
    "__version__",
    "HAS_CORE",
    "HAS_NATIVE",
    "HAS_SAGE",
    "HAS_SUPERPOLY",
    "BosonicPartition",
    "BosonicPartitions",
    "CoreBackend",
    "FermionicPartition",
    "FermionicPartitions",
    "N2SymSuperfunctionsAlgebra",
    "SuperCache",
    "Superpartition",
    "Superpartitions",
    "SuperpolyBackend",
    "Superspace",
    "SymSuperfunctionsAlgebra",
    "backend",
    "cache",
    "core",
    "core_available",
    "get_backend",
    "n1",
    "n2",
    "pieri",
    "sage",
    "super_init",
    "superpoly_available",
    "superspace",
    "use_core_backend",
    "use_superpoly_backend",
]
