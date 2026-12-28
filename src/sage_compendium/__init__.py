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

from . import backend, cache, pieri
from .backend import HAS_SUPERPOLY, SuperpolyBackend, get_backend, superpoly_available, use_superpoly_backend
from .cache import SuperCache
from .superspace import Superspace, superspace

__version__ = "2.0.0"

HAS_SAGE: bool = importlib.util.find_spec("sage") is not None

_SAGE_EXPORTS = {
    "BosonicPartition": ".superpartition",
    "BosonicPartitions": ".superpartition",
    "FermionicPartition": ".superpartition",
    "FermionicPartitions": ".superpartition",
    "Superpartition": ".superpartition",
    "Superpartitions": ".superpartition",
    "_Superpartitions": ".superpartition",
    "SymSuperfunctionsAlgebra": ".algebra",
    "unique_permutations": ".algebra",
    "unique_perm_list_elements": ".algebra",
    "part_scalar_jack": ".algebra",
    "normalize_coefficients": ".algebra",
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
    "super_init",
    "superpoly_available",
    "superspace",
    "use_superpoly_backend",
]
