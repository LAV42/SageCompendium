"""Classical & deformed multiplicative bases for SageMath ``SymSuperfunctionsAlgebra``.

Implements ``Monomial`` (``m``), ``Powersum`` (``p``), ``Elementary`` (``e``),
``Homogeneous`` (``h``), ``Galpha`` (``galpha``), and ``Gqt`` (``gqt``).
"""

from __future__ import annotations

import operator
from functools import reduce
from typing import Any

from sage.combinat.free_module import CombinatorialFreeModule
from sage.misc.cachefunc import cached_method
from sage.misc.misc_c import prod

from ..backend import get_backend
from .bases_common import Basis, MultiplicativeBasis, _multinomial_count, unique_perm_list_elements
from .superpartition import FermionicPartition, Superpartitions, _Superpartitions


class Monomial(Basis):
    """Monomial symmetric superfunction basis ``m_Lambda``."""

    def __init__(self, A) -> None:
        Basis.__init__(self, A, prefix="m")

    def one_basis(self):
        return _Superpartitions([[], []])

    def _pol_to_mono(self, expr, superspace):
        spart_coef = superspace.var_to_monomials(expr)
        BR = self.base_ring()
        return self.linear_combination(
            (self(spart), BR(coeff)) for spart, coeff in spart_coef.items()
        )

    @cached_method
    def product_on_basis(self, left, right):
        """Compute ``m_left * m_right`` in the monomial basis.

        Delegates to the shared core backend when active; otherwise uses the
        fixed Appendix B monomial product algorithm (with exact summand-pair
        multiplicity tracking).
        """
        A = self.realization_of()
        if A._should_use_superpoly():
            prod_dict = get_backend().monomial_product(
                left, right, spart_factory=lambda f, b: _Superpartitions([f, b])
            )
            if not prod_dict:
                return self.zero()
            return self.linear_from_dict(prod_dict)

        if len(left) == 0:
            return self(right)
        if len(right) == 0:
            return self(left)

        alt_a = left.switch_notation("a", len(right))
        alt_b = right.switch_notation("b", len(left))
        permutation_b = unique_perm_list_elements(alt_b)

        sums_a_b = {
            added
            for x in permutation_b
            if x and (added := self.add_altnota_sparts(alt_a, x)) != ()
        }
        if not sums_a_b:
            return self.zero()
        return self.linear_combination(
            (self(Superpartitions.switch_back(x)), self.give_prod_coeff(x))
            for x in sums_a_b
        )

    @staticmethod
    def add_altnota_sparts(alt_sparta, alt_spartb):
        """Element-wise addition of two tagged superpartitions.

        Preserves the exact summand signature ``(val_a, kind_a, val_b, kind_b)``
        so distinct bosonic decompositions summing to the same part (such as
        ``3+1`` and ``2+2`` in ``m[[],[3,2]] * m[[],[2,1]]`` at ``m[[],[4,4]]``)
        are never falsely collapsed when computing multiplicities.
        """
        out = []
        for parta, partb in zip(alt_sparta, alt_spartb):
            value = parta[0] + partb[0]
            if parta[1] == "box" and partb[1] == "box":
                the_type = "box"
            elif parta[1] == "circle" and partb[1] == "circle":
                return ()
            else:
                the_type = "circle"
            summand_sig = (parta[0], parta[1], partb[0], partb[1])
            ordering = (parta[2], partb[2])
            out.append((value, the_type, summand_sig, ordering))
        out.sort(reverse=True)
        fermions = [x[0] for x in out if x[1] == "circle"]
        if len(fermions) != len(set(fermions)):
            return ()
        return tuple(x for x in out if x[0:2] != (0, "box"))

    @staticmethod
    def give_prod_coeff(alt_spart) -> int:
        """Return the signed multiplicity for a merged tagged superpartition."""
        circ_indices = [
            tag
            for row in alt_spart
            for tag in row[-1]
            if len(tag) == 2
        ]
        nb_a = sum(1 for tag in circ_indices if tag[0] == "a")
        new_indices = [
            tag[1] if tag[0] == "a" else tag[1] + nb_a
            for tag in circ_indices
        ]
        the_sign = -1 if (FermionicPartition.inversion(new_indices) & 1) else 1

        grouped: dict[tuple[int, str], list[Any]] = {}
        for row in alt_spart:
            key = (row[0], row[1])
            sig = row[2] if len(row) == 4 else row
            grouped.setdefault(key, []).append(sig)

        mult = 1
        for sigs in grouped.values():
            mult *= _multinomial_count(sigs)
        return the_sign * mult

    class Element(CombinatorialFreeModule.Element):
        """Element methods for the monomial basis."""

        def _mono_expand(self, superspace):
            spart_coef = self.monomial_coefficients()
            if not spart_coef:
                return 0
            max_len = max(len(spart) for spart in spart_coef)
            if max_len > superspace._N:
                print(
                    "Warning: the number of variables of this superspace is less "
                    "than the length of the longest superpartition; monomials with "
                    "len(lambda) > N will be set to 0."
                )
            if getattr(superspace, "backend", "singular") in ("core", "superpoly"):
                from ..backend import sage_expr_to_sympy
                from ..core.n1.superspace import SuperspacePoly

                acc = SuperspacePoly.zero(superspace._N)
                for spart, coeff in spart_coef.items():
                    acc = acc + superspace.monomial(spart).scale(sage_expr_to_sympy(coeff))
                return acc

            from sage.interfaces.singular import singular

            return sum(
                singular(coeff) * superspace.monomial(spart)
                for spart, coeff in spart_coef.items()
            )


class Powersum(MultiplicativeBasis):
    """Power-sum basis ``p_Lambda = p~_{Lambda^a} p_{Lambda^s}``."""

    def __init__(self, A) -> None:
        MultiplicativeBasis.__init__(self, A, prefix="p")

    def _rho_qt_spart(self, spart):
        BR = self.base_ring()
        P = self
        gens = BR.gens_dict()
        q = gens["q"]
        bosonic = P(_Superpartitions([[], list(spart[1])])).omega_qt()

        def rho_ptilde(k: int):
            sparts = Superpartitions(k, 1)
            return sum(
                (
                    ((-1) ** (sp_i.bosonic_degree() - len(sp_i[1])))
                    * (1 / BR(P.z_lambda(sp_i)))
                    * prod(1 - q**part_i for part_i in sp_i[1])
                    * P(sp_i)
                    for sp_i in sparts
                ),
                P.zero(),
            )

        fermionic = reduce(operator.mul, [rho_ptilde(k) for k in spart[0]], P.one())
        return fermionic * bosonic

    class Element(CombinatorialFreeModule.Element):
        """Element methods on power-sum superfunctions."""

        def omega(self):
            def _map_term(spart, coeff):
                return (
                    spart,
                    ((-1) ** (spart.bosonic_degree() + len(spart[1]))) * coeff,
                )

            return self.map_item(_map_term)

        def scalar_product(self, other):
            P = self.parent()
            return P._apply_multi_module_morphism(
                self, P(other), P.z_lambda, orthogonal=True
            )

        def phi_t(self):
            t = self.base_ring().gens_dict()["t"]
            P = self.parent()
            return P.linear_combination(
                (
                    P(spart),
                    coeff * reduce(operator.mul, [(1 - t**r) ** (-1) for r in spart[1]], 1),
                )
                for spart, coeff in self.monomial_coefficients().items()
            )

        def rho_qt(self):
            P = self.parent()
            return sum(
                (
                    coeff * P._rho_qt_spart(spart)
                    for spart, coeff in self.monomial_coefficients().items()
                ),
                P.zero(),
            )


class Elementary(MultiplicativeBasis):
    """Elementary basis ``e_Lambda``."""

    def __init__(self, A) -> None:
        MultiplicativeBasis.__init__(self, A, prefix="e")


class Homogeneous(MultiplicativeBasis):
    """Homogeneous basis ``h_Lambda``."""

    def __init__(self, A) -> None:
        MultiplicativeBasis.__init__(self, A, prefix="h")


class Galpha(MultiplicativeBasis):
    """``alpha``-deformed homogeneous basis ``g^{(alpha)}_Lambda``."""

    def __init__(self, A) -> None:
        MultiplicativeBasis.__init__(self, A, prefix="galpha")


class Gqt(MultiplicativeBasis):
    """``(q, t)``-deformed homogeneous basis ``g^{(q,t)}_Lambda``."""

    def __init__(self, A) -> None:
        MultiplicativeBasis.__init__(self, A, prefix="gqt")
