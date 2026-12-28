"""``sage_compendium``: Symmetric Superpolynomials for SageMath 9-10+ (arXiv:1903.07777).

Pure-Python submodules (:mod:`sage_compendium.pieri`, :mod:`sage_compendium.cache`,
:mod:`sage_compendium.backend`, and ``superpoly``-backed :class:`Superspace`)
work directly in standard Python 3 without SageMath. SageMath parent/algebra
classes (:class:`Superpartition`, :class:`Superpartitions`,
:class:`SymSuperfunctionsAlgebra`) are exposed lazily when SageMath is installed.
"""

from __future__ import annotations

import importlib.util
from typing import Any

from . import backend, cache, pieri, sage
from .backend import HAS_SUPERPOLY, SuperpolyBackend, get_backend, superpoly_available, use_superpoly_backend
from .cache import SuperCache
from .sage.superspace import Superspace, superspace

__version__ = "2.1.0"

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
    "sage",
    "super_init",
    "superpoly_available",
    "superspace",
    "use_superpoly_backend",
]
