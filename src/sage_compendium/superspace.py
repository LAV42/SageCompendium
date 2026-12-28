"""Explicit superspace polynomial ring and Calogero-Sutherland / Hecke operators.

Provides the modernized :class:`Superspace` class (with backwards-compatible
alias ``superspace``) over ``Q(q, t, alpha)[x_0..x_{N-1}; theta_0..theta_{N-1}]``.

Key improvements over SageMath 8.1 ``superspace.py``:
- **Zero ``globals()`` pollution**: all variable handles (``x_0..x_{N-1}``,
  ``theta_0..theta_{N-1}``, and Singular's internal ``dtheta``) are stored on
  ``self`` and accessible via ``ss.x(i)``, ``ss.theta(i)``, ``ss.x_vars()``,
  ``ss.theta_vars()``, or attribute lookup ``ss.x_0``, ``ss.theta_0``.
  Interactive sessions that explicitly want top-level bindings can opt in via
  ``ss.inject_variables(namespace)``.
- **Dual backend**: uses Singular's ``superCommutative`` inside SageMath when
  available, and transparently delegates to ``superpoly.n1.superspace`` when
  Singular is unavailable or when ``backend="superpoly"`` is requested.
- **Spelling & Python 3 fixes**: canonical :meth:`Superspace.apply_permutation`
  (retaining ``apply_permuation`` as a backwards-compatible alias), integer
  division ``// 2``, and Python 3 list handling in ``_mac_from_ns``.
"""

from __future__ import annotations

import importlib.util
import operator
from functools import reduce
from typing import Any, Iterable, MutableMapping, Sequence

from .backend import HAS_SUPERPOLY, sage_expr_to_sympy, to_superpoly_spart

def _has_module(name: str) -> bool:
    try:
        return importlib.util.find_spec(name) is not None
    except (ModuleNotFoundError, ValueError):
        return False


HAS_SAGE_SINGULAR: bool = _has_module("sage") and _has_module("sage.interfaces.singular")


def number_of_inversions(aList: Sequence[int]) -> int:
    """Return the number of inversions ``(k < j with aList[k] > aList[j])``."""
    return sum(
        1
        for k in range(len(aList) - 1)
        for j in range(k + 1, len(aList))
        if aList[k] > aList[j]
    )


def _unique_permutations_list(seq: list[Any]) -> list[list[Any]]:
    """Return all distinct permutations of a sequence containing heterogeneous tags."""
    # Stable deduplication without requiring total ordering between str and int
    unique_items: list[Any] = []
    for item in seq:
        if item not in unique_items:
            unique_items.append(item)
    index_map = {item: idx for idx, item in enumerate(unique_items)}
    int_seq = sorted(index_map[item] for item in seq)

    # Knuth's Algorithm L
    n = len(int_seq)
    perms: list[list[Any]] = []
    while True:
        perms.append([unique_items[idx] for idx in int_seq])
        k = n - 2
        while k >= 0 and int_seq[k] >= int_seq[k + 1]:
            k -= 1
        if k < 0:
            break
        j = n - 1
        while int_seq[j] <= int_seq[k]:
            j -= 1
        int_seq[k], int_seq[j] = int_seq[j], int_seq[k]
        int_seq[k + 1 :] = reversed(int_seq[k + 1 :])
    return perms


class Superspace:
    """Supercommutative polynomial algebra in ``2*N`` variables ``(x_i, theta_i)``.

    Parameters
    ----------
    N:
        Number of bosonic/fermionic variable pairs (indices ``0 .. N-1``).
    parameters:
        Base field rational parameters (default ``['q', 't', 'alpha']``).
    backend:
        ``'auto'`` (default: Singular inside SageMath, else ``superpoly``),
        ``'singular'``, or ``'superpoly'``.
    """

    def __init__(
        self,
        N: int,
        parameters: Sequence[str] = ("q", "t", "alpha"),
        backend: str = "auto",
    ) -> None:
        self._N = int(N)
        self._param_names = list(parameters)
        self._x_var = [f"x_{k}" for k in range(self._N)]
        self._theta_var = [f"theta_{k}" for k in range(self._N)]
        self._vars: dict[str, Any] = {}
        self._dummy_odd: Any = None
        self._base_ring: Any = None
        self._SN: Any = None

        chosen = self._resolve_backend(backend)
        self._backend = chosen

        if chosen == "singular":
            self._init_singular()
        else:
            self._init_superpoly()

    @staticmethod
    def _resolve_backend(backend: str) -> str:
        if backend == "auto":
            if HAS_SAGE_SINGULAR:
                return "singular"
            if HAS_SUPERPOLY:
                return "superpoly"
            raise RuntimeError(
                "Neither SageMath/Singular nor superpoly is available for Superspace."
            )
        if backend == "singular":
            if not HAS_SAGE_SINGULAR:
                raise ImportError("SageMath Singular interface is not available.")
            return "singular"
        if backend == "superpoly":
            if not HAS_SUPERPOLY:
                raise ImportError("superpoly is not installed.")
            return "superpoly"
        raise ValueError(f"Unknown Superspace backend {backend!r}; expected 'auto', 'singular', or 'superpoly'.")

    def _init_singular(self) -> None:
        from sage.groups.perm_gps.permgroup_named import SymmetricGroup
        from sage.interfaces.singular import singular

        singular.lib("nctools.lib")
        names = ["dtheta"] + self._theta_var + self._x_var
        name_str = "(" + ",".join(names) + ")"
        coeff_ring_str = "(0," + ",".join(self._param_names) + ")"
        R = singular.ring(coeff_ring_str, name_str, "lp")
        singular.setring(R)
        ER = singular.superCommutative(1, self._N + 1)
        singular.setring(ER)

        self._base_ring = ER
        self._SN = SymmetricGroup(range(self._N))
        self._dummy_odd = singular("dtheta")
        for name in names:
            self._vars[name] = singular(name)

    def _init_superpoly(self) -> None:
        from itertools import permutations as iter_perms
        from superpoly.n1.superspace import SuperspacePoly

        self._base_ring = "superpoly.n1.SuperspacePoly"
        self._SN = [tuple(p) for p in iter_perms(range(self._N))]
        for k, name in enumerate(self._x_var):
            self._vars[name] = SuperspacePoly.x(self._N, k)
        for k, name in enumerate(self._theta_var):
            self._vars[name] = SuperspacePoly.theta(self._N, k)

    @property
    def backend(self) -> str:
        """Active backend name: ``'singular'`` or ``'superpoly'``."""
        return self._backend

    def __repr__(self) -> str:
        return (
            f"Superspace in 2*{self._N} variables "
            f"(theta_0..theta_{self._N - 1}, x_0..x_{self._N - 1}) "
            f"[backend={self._backend}]."
        )

    def __getattr__(self, name: str) -> Any:
        vars_dict = self.__dict__.get("_vars")
        if vars_dict is not None and name in vars_dict:
            return vars_dict[name]
        raise AttributeError(f"{type(self).__name__!r} object has no attribute {name!r}")

    def inject_variables(
        self,
        namespace: MutableMapping[str, Any],
        verbose: bool = False,
    ) -> dict[str, Any]:
        """Explicitly bind ``x_0..x_{N-1}`` and ``theta_0..theta_{N-1}`` into ``namespace``.

        Unlike the legacy Sage 8.1 constructor, ``Superspace.__init__`` never
        mutates module globals implicitly; call this method explicitly in an
        interactive notebook if convenient shorthand variables are desired.
        """
        bound: dict[str, Any] = {}
        for name in self._x_var + self._theta_var:
            val = self._vars[name]
            namespace[name] = val
            bound[name] = val
        if verbose:
            print("Defining " + ", ".join(bound.keys()))
        return bound

    def SN(self) -> Any:
        """Return the symmetric group ``S_N`` (Sage group or tuple list under superpoly)."""
        return self._SN

    def x(self, i: int) -> Any:
        """Return bosonic variable ``x_i``."""
        return self._vars[self._x_var[i]]

    def theta(self, i: int) -> Any:
        """Return fermionic variable ``theta_i``."""
        return self._vars[self._theta_var[i]]

    def x_vars(self) -> list[Any]:
        """Return ``[x_0, ..., x_{N-1}]``."""
        if self._backend == "singular":
            from sage.interfaces.singular import singular

            return [singular(name) for name in self._x_var]
        return [self._vars[name] for name in self._x_var]

    def theta_vars(self) -> list[Any]:
        """Return ``[theta_0, ..., theta_{N-1}]``."""
        if self._backend == "singular":
            from sage.interfaces.singular import singular

            return [singular(name) for name in self._theta_var]
        return [self._vars[name] for name in self._theta_var]

    def diff(self, expr: Any, var: Any, dtheta: Any = None) -> Any:
        """Differentiate ``expr`` with respect to even ``x_i`` or odd ``theta_i``."""
        if self._backend == "superpoly":
            for idx, name in enumerate(self._x_var):
                if var == self._vars[name] or var == name:
                    return expr.diff_x(idx)
            for idx, name in enumerate(self._theta_var):
                if var == self._vars[name] or var == name:
                    return expr.diff_theta(idx)
            raise ValueError(f"Unknown superspace variable {var!r}")

        from sage.interfaces.singular import singular

        if var * var == 0:
            dummy = self._dummy_odd if dtheta is None else dtheta
            new_expr = singular.substitute(expr, var, dummy)
            return singular.diff(new_expr, dummy)
        return singular.diff(expr, var)

    def theta_project(self, expr: Any) -> Any:
        """Return the coefficient of ``theta_0 * ... * theta_{m-1}``."""
        _, ferm_deg = self.get_sector(expr)
        if self._backend == "superpoly":
            from superpoly.n1.superspace import SuperspacePoly

            target_mask = (1 << ferm_deg) - 1
            projected = {
                (0, exps): coeff
                for (mask, exps), coeff in expr.terms.items()
                if mask == target_mask
            }
            return SuperspacePoly(self._N, projected)

        from sage.misc.misc_c import prod

        if ferm_deg == 0:
            return expr
        theta_monomial = prod(self.theta_vars()[:ferm_deg])
        return expr.coef(theta_monomial)[1][2]

    def vandermonde(self, fermionic_sector: int) -> Any:
        """Return the Vandermonde determinant ``prod_{0 <= i < j < m} (x_i - x_j)``."""
        X = self.x_vars()
        factors = [
            X[i] - X[j]
            for j in range(fermionic_sector)
            for i in range(j)
        ]
        if self._backend == "superpoly":
            from superpoly.n1.superspace import SuperspacePoly

            return reduce(operator.mul, factors, SuperspacePoly.one(self._N))
        from sage.misc.misc_c import prod

        return prod(factors)

    def get_sector(self, expr: Any) -> tuple[int, int]:
        """Return the ``(bosonic_degree, fermionic_degree)`` sector of a homogeneous expression."""
        if self._backend == "superpoly":
            if expr.is_zero():
                return (0, 0)
            mask, exps = next(iter(expr.terms.keys()))
            return (sum(exps), mask.bit_count())

        vec = expr.leadexp().sage()
        N = self._N
        fermionic_degree = int(sum(vec[: N + 1]))
        bosonic_degree = int(sum(vec[N + 1 :]))
        return (bosonic_degree, fermionic_degree)

    def _int_vec_is_ordered(self, intvec: Sequence[int]) -> bool:
        N = self._N
        thetas = intvec[1 : N + 1]
        x_var = intvec[N + 1 :]
        fermionic_part = [part for part, ferm in zip(x_var, thetas) if ferm]
        if sorted(fermionic_part, reverse=True) != fermionic_part:
            return False
        bosonic_part = [part for part, ferm in zip(x_var, thetas) if not ferm]
        return sorted(bosonic_part, reverse=True) == bosonic_part

    def _int_vec_to_spart(self, intvec: Sequence[int]) -> Any:
        from .superpartition import _Superpartitions

        N = self._N
        thetas = intvec[1 : N + 1]
        x_var = intvec[N + 1 :]
        fermionic_part = sorted([part for part, ferm in zip(x_var, thetas) if ferm], reverse=True)
        bosonic_part = sorted(
            [part for part, ferm in zip(x_var, thetas) if not ferm and part != 0],
            reverse=True,
        )
        return _Superpartitions([fermionic_part, bosonic_part])

    def ns_monomial(self, composition: Sequence[int]) -> Any:
        """Return the commuting monomial ``x_0^{c_0} ... x_{N-1}^{c_{N-1}}``."""
        N = self._N
        comp = list(composition)
        if len(comp) < N:
            comp = comp + [0] * (N - len(comp))
        elif len(comp) > N:
            raise ValueError(f"Composition length {len(comp)} exceeds N={N}.")
        if self._backend == "superpoly":
            import sympy as sp
            from superpoly.n1.superspace import SuperspacePoly

            return SuperspacePoly(N, {(0, tuple(int(c) for c in comp)): sp.Integer(1)})

        from sage.interfaces.singular import singular

        mono_str = "^%d*".join(self._x_var) + "^%d"
        return singular(mono_str % tuple(comp))

    def is_symmetric(self, expr: Any) -> bool:
        """Return ``True`` iff ``expr`` is invariant under diagonal permutations ``S_N``."""
        if self._backend == "superpoly":
            return expr.is_symmetric()

        from sage.interfaces.singular import singular

        N = self._N
        Theta = self._theta_var
        X = self._x_var
        perm_vars = [
            ["dtheta"] + permutation(Theta) + permutation(X)
            for permutation in self._SN
            if permutation.length() == 1
        ]
        if not perm_vars:
            return True
        maps_arg = [",".join(new_vars) for new_vars in perm_vars]
        matrix_dim = (len(perm_vars), 2 * N + 1)
        matrix_declaration = (
            "matrix MM[%d][%d]=" % matrix_dim + ",".join(maps_arg) + ";"
        )
        singular.eval(matrix_declaration)
        out = singular.int(1)
        singular_out = out.name()
        singular_expr = singular(expr).name()
        computemap = (
            "int out = 1;"
            f"for(int i=1; i<={matrix_dim[0]}; i++){{"
            f"map f = basering, MM[i,1..{matrix_dim[1]}];"
            f"if({singular_expr}!= f({singular_expr})){{out = 0; break;}};"
            "};"
            f"{singular_out}= out;"
            "kill out;"
            "kill MM;"
        )
        singular.eval(computemap)
        return bool(out)

    def apply_permutation(self, expr: Any, permutation: Any) -> Any:
        """Apply a diagonal permutation of ``(x_i, theta_i)`` to ``expr``."""
        if self._backend == "superpoly":
            if callable(permutation):
                perm_tuple = tuple(int(k) for k in permutation(list(range(self._N))))
            else:
                perm_tuple = tuple(int(k) for k in permutation)
            return expr.permute(perm_tuple)

        from sage.interfaces.singular import singular

        new_vars = ["dtheta"] + permutation(self._theta_var) + permutation(self._x_var)
        sing_map = singular("basering," + ",".join(new_vars), type="map")
        return sing_map(expr)

    # Backwards-compatible alias for the original misspelled method name.
    apply_permuation = apply_permutation

    def symmetrize(self, expr: Any, condition=None, normalize=None) -> Any:
        """Symmetrize ``expr`` over the diagonal action of ``S_N``."""
        if self._backend == "superpoly":
            from superpoly.n1.superspace import SuperspacePoly

            acc = SuperspacePoly.zero(self._N)
            for perm in self._SN:
                acc = acc + expr.permute(perm)
            return acc

        from sage.interfaces.singular import singular

        N = self._N
        Theta = self._theta_var
        X = self._x_var
        perm_vars = [
            ["dtheta"] + permutation(Theta) + permutation(X)
            for permutation in self._SN
        ]
        maps_arg = [",".join(new_vars) for new_vars in perm_vars]
        matrix_dim = (len(perm_vars), 2 * N + 1)
        matrix_declaration = (
            "matrix MM[%d][%d]=" % matrix_dim + ",".join(maps_arg) + ";"
        )
        singular.eval(matrix_declaration)
        out = singular.poly(0)
        singular_out = out.name()
        singular_expr = singular(expr).name()
        computemap = (
            "poly out = 0;"
            f"for(int i=1; i<={matrix_dim[0]}; i++){{"
            f"map f = basering, MM[i,1..{matrix_dim[1]}];"
            f"out = out + f({singular_expr});"
            "};"
            f"{singular_out}= out;"
            "kill out;"
            "kill MM;"
        )
        singular.eval(computemap)
        return out

    def var_to_monomials(self, expr: Any, check_sym: bool = True) -> dict[Any, Any]:
        """Extract ``{spart: coeff}`` from a diagonally symmetric superpolynomial."""
        if self._backend == "superpoly":
            return expr.to_monomial_dict(check_sym=check_sym)

        from sage.interfaces.singular import singular

        if check_sym and not self.is_symmetric(expr):
            raise ValueError("This superpolynomial is not symmetric.")
        _, ferm_degree = self.get_sector(expr)
        if ferm_degree == 0:
            theta_1_m = 1
        else:
            theta_1_m = singular("*".join(self._theta_var[:ferm_degree]))
        projected_expr = expr.coef(theta_1_m)[1][2]
        theta_projected = theta_1_m * projected_expr
        int_vecs = [None] + [mono.leadexp().sage() for mono in theta_projected]
        valid_vec = [
            k
            for k in range(1, theta_projected.size() + 1)
            if self._int_vec_is_ordered(int_vecs[k])
        ]
        return {
            self._int_vec_to_spart(int_vecs[k]): theta_projected[k].leadcoef()
            for k in valid_vec
        }

    def monomial(self, spart: Any) -> Any:
        """Expand the monomial symmetric superpolynomial ``m_spart`` in explicit variables."""
        if self._backend == "superpoly":
            from superpoly.n1.superspace import monomial_poly

            return monomial_poly(to_superpoly_spart(spart), self._N)

        from sage.interfaces.singular import singular

        N = self._N
        if len(spart) > N:
            return 0
        super_composition: list[Any] = (
            [str(part) for part in spart[0]]
            + [int(part) for part in spart[1]]
            + [0] * (N - len(spart))
        )
        permutations = _unique_permutations_list(super_composition)
        ferm_perms = [
            [int(k) for k in a_perm if isinstance(k, str)]
            for a_perm in permutations
        ]
        inversions = [number_of_inversions(fp) for fp in ferm_perms]

        def id_val_to_term(index: int, val: Any) -> str:
            if isinstance(val, str):
                return f"theta_{index}*x_{index}^{val}"
            return f"x_{index}^{val}"

        monos_as_lists = [
            [
                id_val_to_term(k, a_comp[k])
                for k in range(len(a_comp))
                if a_comp[k] != 0
            ]
            for a_comp in permutations
        ]
        ferm_degree = spart.fermionic_degree()
        over_all_sign = ((ferm_degree - 1) * ferm_degree) // 2
        monos = [
            f"(-1)^{over_all_sign + inv}*" + ("*".join(terms) if terms else "1")
            for inv, terms in zip(inversions, monos_as_lists)
        ]
        return singular("+".join(monos))

    def _slow_monomial(self, spart: Any) -> Any:
        """Legacy reference monomial generator via full ``S_N`` symmetrization."""
        from sage.functions.other import factorial
        from sage.interfaces.singular import singular
        from sage.rings.rational_field import QQ

        composition = list(spart[0]) + list(spart[1])
        super_ns_mono = self.ns_monomial(composition)
        if len(spart[0]) > 0:
            thetas = singular("*".join(f"theta_{k}" for k in range(spart.fermionic_degree())))
            super_ns_mono = thetas * super_ns_mono
        symmed = self.symmetrize(super_ns_mono, len(composition))
        normal = QQ(spart.n_lambda() * factorial(self._N - len(spart)))
        return singular(1 / normal) * symmed

    def Djack(self, expr: Any, alpha: Any = None) -> Any:
        """Apply the bosonic Calogero-Sutherland eigenoperator ``D_Jack``."""
        if self._backend == "superpoly":
            from superpoly.n1 import ALPHA, d_jack_operator

            a = ALPHA if alpha is None else sage_expr_to_sympy(alpha)
            return d_jack_operator(expr, a)

        from sage.interfaces.singular import singular

        N = self._N
        X = self.x_vars()
        Theta = self.theta_vars()
        a_param = singular("alpha") if alpha is None else singular(alpha)
        list1 = [X[k] ** 2 * self.diff(self.diff(expr, X[k]), X[k]) for k in range(N)]
        list2 = [
            (X[i] * X[j] * self.diff(expr, X[i])).division(X[i] - X[j])[1][1, 1]
            for i in range(N)
            for j in range(N)
            if i != j
        ]
        list3 = [
            (X[i] * X[j] * (Theta[i] - Theta[j]) * self.diff(expr, Theta[i])).division(
                (X[i] - X[j]) ** 2
            )[1][1, 1]
            for i in range(N)
            for j in range(N)
            if i != j
        ]
        return (a_param / 2) * sum(list1) + sum(list2) - sum(list3)

    def DeltaJack(self, expr: Any, alpha: Any = None) -> Any:
        """Apply the fermionic Calogero-Sutherland eigenoperator ``Delta_Jack``."""
        if self._backend == "superpoly":
            from superpoly.n1 import ALPHA, delta_jack_operator

            a = ALPHA if alpha is None else sage_expr_to_sympy(alpha)
            return delta_jack_operator(expr, a)

        from sage.interfaces.singular import singular

        N = self._N
        X = self.x_vars()
        Theta = self.theta_vars()
        a_param = singular("alpha") if alpha is None else singular(alpha)
        list1 = [
            X[k] * Theta[k] * self.diff(self.diff(expr, Theta[k]), X[k])
            for k in range(N)
        ]
        list2 = [
            ((X[i] * Theta[j] + X[j] * Theta[i]) * self.diff(expr, Theta[i])).division(
                X[i] - X[j]
            )[1][1, 1]
            for i in range(N)
            for j in range(N)
            if i != j
        ]
        return a_param * sum(list1) + sum(list2)

    def T_i(self, expr: Any, i: int, t: Any = None) -> Any:
        """Apply the Hecke / Demazure-Lusztig generator ``T_i`` (0-indexed ``0 <= i < N-1``)."""
        if self._backend == "superpoly":
            from superpoly.n1 import T as T_SYM

            t_val = T_SYM if t is None else sage_expr_to_sympy(t)
            X = self.x_vars()
            swapped = expr.swap_vars(i, i + 1)
            term1 = expr.scale(t_val)
            term2_num = (X[i].scale(t_val) - X[i + 1]) * (swapped - expr)
            return term1 + term2_num.div_by_xi_minus_xj(i, i + 1)

        from sage.interfaces.singular import singular

        t_val = singular("t") if t is None else singular(t)
        X = self.x_vars()
        perm_expr = self.apply_permutation(expr, self._SN((i, i + 1)))
        term2 = ((t_val * X[i] - X[i + 1]) * (perm_expr - expr)).division(
            X[i] - X[i + 1]
        )[1][1, 1]
        return t_val * expr + term2

    def Tw(self, expr: Any, w: Sequence[int], t: Any = None) -> Any:
        """Apply ``T_{w_1} ... T_{w_k}`` for a reduced word ``w``."""
        acc = expr
        for i in w:
            acc = self.T_i(acc, i, t=t)
        return acc

    def _mac_from_ns(self, composition: Sequence[int], mm: int) -> Any:
        """Construct a Macdonald superpolynomial from Sage's non-symmetric Macdonald ``E``."""
        from sage.combinat.permutation import Permutation
        from sage.combinat.sf.ns_macdonald import E
        from sage.groups.perm_gps.permgroup_named import SymmetricGroup
        from sage.interfaces.singular import singular
        from sage.rings.rational_field import QQ

        N = self._N
        q, t = QQ["q", "t"].fraction_field().gens()
        theta = self.theta_vars()
        in_comp = list(reversed(composition))
        perm = Permutation(list(range(N, 0, -1)))
        ns_mac = E(in_comp, q, t, pi=perm)
        singular_str = "x_".join(str(ns_mac).split("x"))
        ns_mac_sing = singular(singular_str)
        Sslash = SymmetricGroup(range(mm, N))
        elem = [x.reduced_word() for x in Sslash]
        terms = [self.Tw(ns_mac_sing, w) for w in elem]
        presc_mac = sum(terms).normalize()
        super_presc = reduce(operator.mul, theta[:mm], 1) * presc_mac
        return self.symmetrize(super_presc).normalize()


# Backwards-compatible lowercase alias matching legacy SageCompendium notebooks.
superspace = Superspace
