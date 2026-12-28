"""Convenience loader for interactive SageMath sessions (``load('all.py')``).

Adds ``src/`` to ``sys.path`` when running from a source checkout so legacy
``load('all.py')`` and ``super_init()`` workflows work seamlessly alongside
standard ``pip install -e .`` installations.
"""

from __future__ import annotations

import sys
from pathlib import Path

try:
    _ROOT = Path(__file__).resolve().parent
except NameError:  # pragma: no cover - Sage interactive load() fallback
    _ROOT = Path.cwd()

_SRC_DIR = str(_ROOT / "src")
if _SRC_DIR not in sys.path:
    sys.path.insert(0, _SRC_DIR)

from sage_compendium import (  # noqa: E402
    HAS_SAGE,
    HAS_SUPERPOLY,
    SuperCache,
    Superspace,
    backend,
    cache,
    get_backend,
    pieri,
    superpoly_available,
    superspace,
    use_superpoly_backend,
)

if HAS_SAGE:  # pragma: no cover - executed inside SageMath
    from sage.rings.rational_field import QQ

    from sage_compendium.algebra import SymSuperfunctionsAlgebra
    from sage_compendium.superpartition import (
        BosonicPartition,
        BosonicPartitions,
        FermionicPartition,
        FermionicPartitions,
        Superpartition,
        Superpartitions,
        _Superpartitions,
    )


def super_init():
    """Define ``QQqta``, ``Sym``, ``Sparts``, ``p``, ``m``, ``e``, ``h`` for Sage sessions."""
    global QQqta, Sym, Sparts, p, m, e, h
    from sage.rings.rational_field import QQ

    from sage_compendium.algebra import SymSuperfunctionsAlgebra
    from sage_compendium.superpartition import Superpartitions

    QQqta = QQ["q", "t", "alpha"].fraction_field()
    print(f"Defining QQqta as {QQqta}")
    Sym = SymSuperfunctionsAlgebra(QQqta)
    print(f"Defining Sym as {Sym}")
    p = Sym.Powersum()
    m = Sym.Monomial()
    e = Sym.Elementary()
    h = Sym.Homogeneous()
    print("Defining m, p, e, h as monomial, powersum, elementary, and homogeneous bases")
    Sparts = Superpartitions()
    print(f"Defining Sparts as {Sparts}")
    return Sym
