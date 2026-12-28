"""Shared category, base realization classes, and combinatorial helpers for SageMath."""

from __future__ import annotations

from collections import Counter
from math import factorial as py_factorial
from typing import Any, Sequence

from sage.arith.misc import gcd

try:
    from sage.arith.functions import lcm
except ImportError:  # pragma: no cover - SageMath 8/9 fallback
    from sage.arith.misc import lcm
from sage.categories.algebras import Algebras
from sage.categories.realizations import Category_realization_of_parent
from sage.combinat.free_module import CombinatorialFreeModule
from sage.functions.other import factorial
from sage.misc.bindable_class import BindableClass
from sage.misc.cachefunc import cached_method
from sage.misc.misc_c import prod
from sage.rings.integer import Integer

from .superpartition import Superpartitions, _Superpartitions


def unique_permutations(seq: Sequence[Any]):
    """Yield all distinct permutations of ``seq`` (Knuth's Algorithm L)."""
    items = sorted(seq)
    n = len(items)
    if n == 0:
        yield []
        return
    i_indices = range(n - 1, -1, -1)
    k_indices = range(n - 2, -1, -1)

    while True:
        yield list(items)
        for k in k_indices:
            if items[k] < items[k + 1]:
                break
        else:
            return
        k_val = items[k]
        for i in i_indices:
            if k_val < items[i]:
                break
        items[k], items[i] = items[i], items[k]
        items[k + 1 :] = items[-1:k:-1]


def unique_perm_list_elements(lst: Sequence[Any]) -> list[list[Any]]:
    """Return all distinct permutations of ``lst`` (supports unorderable items)."""
    unique_lst: list[Any] = []
    for item in lst:
        if item not in unique_lst:
            unique_lst.append(item)
    my_map = {item: idx for idx, item in enumerate(unique_lst)}
    int_lst = [my_map[item] for item in lst]
    return [[unique_lst[idx] for idx in perm] for perm in unique_permutations(int_lst)]


def _multinomial_count(items: Sequence[Any]) -> int:
    """Return the exact number of distinct permutations of ``items``."""
    counts = Counter(items)
    val = py_factorial(len(items))
    for mult in counts.values():
        val //= py_factorial(mult)
    return val


def normalize_coefficients(self, c):
    """Clear rational denominators and divide numerator/denominator by their integer gcd."""
    denom = c.denominator()
    numer = c.numerator()
    a = lcm([i.denominator() for i in denom.coefficients()])
    b = lcm([i.denominator() for i in numer.coefficients()])
    mult = Integer(a).lcm(Integer(b))
    denom *= mult
    numer *= mult

    g_d = gcd([i.numerator() for i in denom.coefficients()])
    g_n = gcd([i.numerator() for i in numer.coefficients()])
    div = Integer(g_d).gcd(Integer(g_n))
    return c.parent()(numer // div, denom // div)


def part_scalar_jack(spart1, spart2, alpha):
    """Exact ``alpha``-deformed power-sum scalar product ``<p_{spart1}, p_{spart2}>_alpha``."""
    if spart1 != spart2:
        return 0
    return (alpha ** len(spart1)) * spart1.z_lambda_signed()


class Bases(Category_realization_of_parent):
    """Category of bases of :class:`SymSuperfunctionsAlgebra`."""

    def super_categories(self):
        A = self.base()
        category = Algebras(A.base_ring())
        return [A.Realizations(), category.Realizations().WithBasis()]

    class ParentMethods:
        """Common methods on every basis parent."""

        def __getitem__(self, args):
            return self.monomial(_Superpartitions(list(args)))

        def one(self):
            return self(_Superpartitions([[], []]))

        def is_multiplicative(self) -> bool:
            return isinstance(self, MultiplicativeBasis)

        def _repr_(self) -> str:
            return f"{self.realization_of()} in the {self._realization_name()} basis"

        def linear_from_dict(self, dic: dict):
            """Construct a basis element from a ``{spart: coeff}`` dictionary."""
            return self.linear_combination((self(sp_k), coeff) for sp_k, coeff in dic.items())

        def _apply_multi_module_morphism(
            self, x, y, f, orthogonal: bool = False, parameters=None
        ):
            if orthogonal:
                coeffx = x.monomial_coefficients()
                coeffy = y.monomial_coefficients()
                shared = set(coeffx.keys()).intersection(coeffy.keys())
                return sum(
                    coeffx[sp_k] * coeffy[sp_k] * f(sp_k, parameters)
                    for sp_k in shared
                )
            res = 0
            for mono_x, coeff_x in x.monomial_coefficients().items():
                for mono_y, coeff_y in y.monomial_coefficients().items():
                    res += coeff_x * coeff_y * f(mono_x, mono_y, parameters)
            return res

        @staticmethod
        def z_lambda(spart, parameters=None):
            """Signed power-sum norm ``z_Lambda = (-1)^{m(m-1)/2} z_{Lambda^s}``."""
            part_dict = Counter(list(spart[1]))
            ferm_degree = spart.fermionic_degree()
            sign = (-1) ** ((ferm_degree * (ferm_degree - 1)) // 2)
            return sign * prod(
                k**mult * factorial(mult) for k, mult in part_dict.items()
            )

        @classmethod
        def z_lambda_alpha(cls, spart, alpha):
            """Alpha-deformed scalar product norm ``alpha^{ell(Lambda)} z_Lambda``."""
            return alpha ** len(spart) * cls.z_lambda(spart)

        @classmethod
        def z_lambda_qt(cls, spart, parameters=None):
            """``(q, t)``-deformed scalar product norm ``<p_Lambda, p_Lambda>_{q,t}``."""
            q, t = parameters
            term1 = q ** (spart[0].degree())
            term2 = prod((1 - q**a_part) / (1 - t**a_part) for a_part in spart[1])
            return term1 * term2 * cls.z_lambda(spart)

        def from_polynomial(self, expr, superspace):
            """Convert an explicit superspace polynomial into this basis."""
            mono = self.realization_of().Monomial()
            return self(mono._pol_to_mono(expr, superspace))

    class ElementMethods:
        """Common methods on elements of every basis."""

        def collect(self):
            """Normalize rational coefficients cleanly within ``self.base_ring()``."""
            parent = self.parent()
            BR = self.base_ring()
            return parent.linear_combination(
                (parent(sp_k), BR(coeff))
                for sp_k, coeff in self.monomial_coefficients().items()
            )

        def subs_coeff(self, sub_dict):
            """Substitute parameter values into coefficients."""
            return self.map_coefficients(lambda x: x.subs(sub_dict))

        def omega(self):
            """Apply the standard involution ``hat{omega}``."""
            P = self.parent().realization_of().Powersum()
            return self.parent(P(self).omega())

        def phi_t(self):
            """Apply the ``phi_t`` automorphism."""
            P = self.parent().realization_of().Powersum()
            return self.parent(P(self).phi_t())

        def expand(self, superspace):
            """Expand this superfunction in explicit superspace variables."""
            mono = self.parent().realization_of().Monomial()
            return mono(self)._mono_expand(superspace)

        def omega_alpha(self, in_alpha=None):
            """Apply the ``alpha``-deformed automorphism ``hat{omega}_alpha`` (zero ``SR``!)."""
            parent = self.parent()
            BR = parent.base_ring()
            P = parent.realization_of().Powersum()
            self_p = P(self)
            alpha = BR.gens_dict()["alpha"] if in_alpha is None else BR(in_alpha)
            one = BR.one()
            out = P._from_dict(
                {
                    spart: BR(
                        coeff
                        * (alpha ** len(spart))
                        * ((-one) ** (spart.bosonic_degree() - len(spart[1])))
                    )
                    for spart, coeff in self_p
                }
            )
            return parent(out)

        def omega_qt(self, in_alpha=None):
            """Apply the ``(q, t)``-deformed automorphism ``hat{omega}_{q,t}`` (zero ``SR``!)."""
            parent = self.parent()
            BR = parent.base_ring()
            P = parent.realization_of().Powersum()
            self_p = P(self)
            params = BR.gens_dict()
            q = params["q"]
            t = params["t"]
            one = BR.one()
            out = P._from_dict(
                {
                    spart: BR(
                        coeff
                        * (q ** spart[0].degree())
                        * ((-one) ** (spart.bosonic_degree() - len(spart[1])))
                        * prod((1 - q**a_part) / (1 - t**a_part) for a_part in spart[1])
                    )
                    for spart, coeff in self_p
                }
            )
            return parent(out)

        def rho_qt(self):
            """Apply the second ``(q, t)``-automorphism ``hat{rho}_{q,t}``."""
            P = self.parent().realization_of().Powersum()
            return self.parent(P(self).rho_qt())

        @cached_method
        def scalar_product(self, other):
            """Compute standard scalar product ``<self, other>``."""
            P = self.parent().realization_of().Powersum()
            return P(self).scalar_product(other)

        def scalar_alpha(self, other, in_alpha=None):
            """Compute ``alpha``-deformed scalar product ``<self, other>_alpha``."""
            parent = self.parent()
            BR = parent.base_ring()
            P = parent.realization_of().Powersum()
            alpha = BR.gens_dict()["alpha"] if in_alpha is None else in_alpha
            return P._apply_multi_module_morphism(
                P(self), P(other), P.z_lambda_alpha, orthogonal=True, parameters=alpha
            )

        def scalar_qt(self, other):
            """Compute ``(q, t)``-deformed scalar product ``<self, other>_{q,t}``."""
            parent = self.parent()
            BR = parent.base_ring()
            P = parent.realization_of().Powersum()
            if hasattr(parent, "q") and hasattr(parent, "t"):
                q, t = parent.q, parent.t
            else:
                params = BR.gens_dict()
                q, t = params["q"], params["t"]
            return P._apply_multi_module_morphism(
                P(self), P(other), P.z_lambda_qt, orthogonal=True, parameters=(q, t)
            )

        def zero(self):
            return 0

        def one(self):
            return self.parent(_Superpartitions([[], []]))


class Basis(CombinatorialFreeModule, BindableClass):
    """Base class for all realizations of :class:`SymSuperfunctionsAlgebra`."""

    def __init__(self, A, **kwargs) -> None:
        CombinatorialFreeModule.__init__(
            self, A.base_ring(), Superpartitions(), category=A.Bases(), bracket="", **kwargs
        )
        self._is_multiplicative = False

    def one(self):
        return self(_Superpartitions([[], []]))

    def one_basis(self):
        return _Superpartitions([[], []])


class MultiplicativeBasis(Basis):
    """Generic multiplicative basis with graded-commutative concatenation."""

    def __init__(self, A, **kwargs) -> None:
        Basis.__init__(self, A, **kwargs)

    def product_on_basis(self, left, right):
        the_sign, the_spart = left + right
        return the_sign * self(the_spart)
