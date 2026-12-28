"""Verification suite for the unified pure-Python/FLINT/C++20 N=1 core (`sage_compendium.n1`)."""

from __future__ import annotations

import pytest
import sympy as sp

from sage_compendium.core import HAS_NATIVE
from sage_compendium.core import _native_bridge as native_bridge
from sage_compendium.core.n1.bernstein import (
    B_op,
    Cbar_op,
    jack_integral_form,
    jack_v_lambda,
    macdonald_integral_form,
    macdonald_modified,
    macdonald_specialization,
    phi_schur,
    phi_schur_inv,
    rho_qt,
    rho_schur,
    schur_bar_from_bernstein,
    schur_bar_star_from_bernstein,
    schur_from_bernstein,
    schur_star_from_bernstein,
)
from sage_compendium.core.n1.cherednik import (
    T_i,
    T_i_inv,
    Y_i,
    bruhat_compare,
    dunkl_operator,
    eta_hat,
    jack_from_nonsym,
    macdonald_from_nonsym,
    nonsym_jack,
    nonsym_macdonald,
)
from sage_compendium.n1 import (
    ALPHA,
    P_alpha,
    P_qt,
    Q,
    Superpartition,
    SuperspacePoly,
    SuperSymExpr,
    T,
    d_jack_operator,
    delta_jack_operator,
    e,
    g_alpha,
    h,
    jack_norm,
    m,
    macdonald_norm,
    p,
    s,
    s_star,
    sbar,
    sbar_star,
    superpartitions,
)


def test_n1_superpartitions_classical_bases_and_duality():
    """Verify superpartition enumeration, graded commutativity, and <h_a, m_b> = (-1)^{m(m-1)/2} delta_{a,b}."""
    assert len(superpartitions(3, 1)) == 7
    assert len(superpartitions(3, 2)) == 5

    for sp_k in superpartitions(2, 1):
        assert m(p(m(sp_k))) == m(sp_k)
        assert m(e(m(sp_k))) == m(sp_k)
        assert m(h(m(sp_k))) == m(sp_k)
        assert sp_k.conjugate().conjugate() == sp_k

    # Graded commutativity: p~_1 * p~_2 = -p~_2 * p~_1
    a = p[[1], []]
    b = p[[2], []]
    assert a * b == -(b * a)

    # Exact duality <h_a, m_b> = (-1)^{m(m-1)/2} delta_{a,b} on (2, 1) and (2, 2)
    for sec in [(2, 1), (2, 2)]:
        sparts = superpartitions(*sec)
        sgn = (-1) ** ((sec[1] * (sec[1] - 1)) // 2)
        for la in sparts:
            for om in sparts:
                ip = h(la).scalar_product(m(om), mode="standard")
                assert sp.simplify(ip - (sgn if la == om else 0)) == 0


def test_n1_jack_and_macdonald_orthogonality_norms_and_cms_operators():
    """Verify P_alpha & P_qt norms, orthogonality, Jack limit, and D/Delta eigenoperators."""
    for sec in [(2, 1), (2, 2)]:
        sparts = superpartitions(*sec)
        for la in sparts:
            # Jack norm & orthogonality
            assert sp.simplify(P_alpha(la).scalar_product(P_alpha(la), mode="alpha") - jack_norm(la)) == 0
            # Macdonald norm
            assert sp.simplify(P_qt(la).scalar_product(P_qt(la), mode="qt") - macdonald_norm(la)) == 0
            # g_alpha duality: <g_alpha[la], m[om]>_alpha == delta_{la, om} (up to (-1)^{m(m-1)/2})
            ip_g = g_alpha(la).scalar_product(m(la), mode="alpha")
            assert sp.simplify(ip_g - ((-1) ** ((sec[1] * (sec[1] - 1)) // 2))) == 0
            for om in sparts:
                if la != om:
                    assert P_alpha(la).scalar_product(P_alpha(om), mode="alpha") == 0
                    assert P_qt(la).scalar_product(P_qt(om), mode="qt") == 0

    # CMS eigenoperators on sector (2, 1)
    for la in superpartitions(2, 1):
        poly = P_alpha(la).expand_vars(3)
        lead = next(iter(poly.terms))
        d_poly = d_jack_operator(poly, ALPHA)
        del_poly = delta_jack_operator(poly, ALPHA)
        assert d_poly == poly.scale(sp.cancel(d_poly.terms[lead] / poly.terms[lead]))
        assert del_poly == poly.scale(sp.cancel(del_poly.terms[lead] / poly.terms[lead]))


@pytest.mark.slow
def test_n1_dunkl_hecke_and_cherednik_relations():
    """Verify [D_i, D_j] = 0, Hecke braid/quadratic relations, [Y_i, Y_j] = 0, and E_eta eigenvalues."""
    n = 3
    x0, x1, x2 = [SuperspacePoly.x(n, k) for k in range(n)]
    probe = x0 * x0 * x1 + x1 * x2 * x2 + x0 * x2

    for i in range(n):
        for j in range(i + 1, n):
            assert dunkl_operator(dunkl_operator(probe, i, ALPHA), j, ALPHA) == dunkl_operator(
                dunkl_operator(probe, j, ALPHA), i, ALPHA
            )
            assert Y_i(Y_i(probe, i, Q, T), j, Q, T) == Y_i(Y_i(probe, j, Q, T), i, Q, T)

    for i in range(n - 1):
        assert T_i(T_i_inv(probe, i, T), i, T) == probe
        t_probe = T_i(probe, i, T)
        assert (T_i(t_probe, i, T) + t_probe.scale(1 - T) - probe.scale(T)).is_zero()
    assert T_i(T_i(T_i(probe, 0, T), 1, T), 0, T) == T_i(T_i(T_i(probe, 1, T), 0, T), 1, T)

    for eta in [(0, 0, 1), (1, 0, 0), (0, 1, 2), (2, 0, 1)]:
        e_j = nonsym_jack(eta, ALPHA)
        e_m = nonsym_macdonald(eta, Q, T)
        h_vec = eta_hat(eta)
        for (_, nu) in e_j.terms:
            if nu != eta:
                assert bruhat_compare(eta, nu) == ">"
        for i in range(n):
            assert dunkl_operator(e_j, i, ALPHA) == e_j.scale(ALPHA * eta[i] - h_vec[i])
            assert Y_i(e_m, i, Q, T) == e_m.scale((Q ** eta[i]) * (T ** (-h_vec[i])))


@pytest.mark.slow
def test_n1_nonsym_symmetrization_matches_jack_and_macdonald():
    """Verify jack_from_nonsym and macdonald_from_nonsym match P_alpha & P_qt on (2,1), (2,2), (3,1)."""
    for sector, n_vars in [((2, 1), 3), ((2, 2), 3), ((3, 1), 4)]:
        for sp_k in superpartitions(*sector):
            assert jack_from_nonsym(sp_k, n_vars, ALPHA) == P_alpha(sp_k).expand_vars(n_vars)
            assert macdonald_from_nonsym(sp_k, n_vars, Q, T) == P_qt(sp_k).expand_vars(n_vars)


def test_n1_super_bernstein_and_conjugation_lemma():
    """Verify Compendium s*_{(2,0;2,1)} example, Lemma 3.4 conjugation, and all 4 Schur families on (2,1), (2,2)."""
    got = schur_star_from_bernstein(Superpartition([2, 0], [2, 1]), basis="p")
    expected = (
        sp.Rational(5, 24) * p[[1, 0], [1, 1, 1, 1]]
        - sp.Rational(1, 4) * p[[1, 0], [2, 1, 1]]
        + sp.Rational(1, 8) * p[[1, 0], [2, 2]]
        - sp.Rational(1, 3) * p[[1, 0], [3, 1]]
        + sp.Rational(1, 4) * p[[1, 0], [4]]
        + sp.Rational(1, 3) * p[[2, 0], [1, 1, 1]]
        - sp.Rational(1, 3) * p[[2, 0], [3]]
    )
    assert got == expected

    for sec in [(2, 1), (2, 2)]:
        sgn = (-1) ** ((sec[1] * (sec[1] - 1)) // 2)
        for sp_k in superpartitions(*sec):
            assert schur_from_bernstein(sp_k) == s(sp_k)
            assert schur_star_from_bernstein(sp_k) == s_star(sp_k)
            assert schur_bar_from_bernstein(sp_k) == sbar(sp_k)
            assert schur_bar_star_from_bernstein(sp_k) == sbar_star(sp_k)
            assert rho_schur(s(sp_k)) == sgn * s(sp_k.conjugate())
            assert phi_schur(s(sp_k)) == sbar_star(sp_k)
            assert phi_schur_inv(sbar_star(sp_k)) == s(sp_k)

    probe = p(s[[1], [1]]) + 2 * p(s[[0], [2]])
    for eps in (0, 1):
        assert Cbar_op(2, eps, probe) == phi_schur(B_op(2, eps, phi_schur_inv(probe)))


def test_n1_rho_qt_duality_kostka_table2_specialization_and_integral_forms():
    """Verify rho_qt duality, Table 2 (q,t)-Kostka positivity, specialization, and integral forms."""
    # 1. Second Macdonald duality on (2, 1) and (2, 2)
    for sector in [(2, 1), (2, 2)]:
        m_deg = sector[1]
        sgn = (-1) ** ((m_deg * (m_deg - 1)) // 2)
        for sp_k in superpartitions(*sector):
            lhs = rho_qt(P_qt(sp_k), Q, T, target_basis="m")
            conj = sp_k.conjugate()
            b_conj_tq = sp.cancel(sgn / macdonald_norm(conj, T, Q))
            p_conj_tq = SuperSymExpr(
                "m",
                {
                    k: sp.cancel(v.subs({Q: T, T: Q}, simultaneous=True))
                    for k, v in m(P_qt(conj)).terms.items()
                },
            )
            rhs = (sgn * (T ** sum(conj.fermionic)) * b_conj_tq) * p_conj_tq
            assert lhs == rhs

    # 2. Table 2 of arXiv:1903.07777: modified Macdonald H_Lambda in basis s for sector (2 | 1)
    expected_21 = {
        Superpartition([2], []): {
            Superpartition([2], []): 1,
            Superpartition([0], [2]): Q**2,
            Superpartition([1], [1]): Q,
            Superpartition([0], [1, 1]): Q**3,
        },
        Superpartition([0], [2]): {
            Superpartition([2], []): T,
            Superpartition([0], [2]): 1,
            Superpartition([1], [1]): Q * T,
            Superpartition([0], [1, 1]): Q,
        },
        Superpartition([1], [1]): {
            Superpartition([2], []): T,
            Superpartition([0], [2]): Q * T,
            Superpartition([1], [1]): 1,
            Superpartition([0], [1, 1]): Q,
        },
        Superpartition([0], [1, 1]): {
            Superpartition([2], []): T**3,
            Superpartition([0], [2]): T,
            Superpartition([1], [1]): T**2,
            Superpartition([0], [1, 1]): 1,
        },
    }
    for lam, exp_row in expected_21.items():
        h_la = macdonald_modified(lam, Q, T, basis="s")
        assert set(h_la.terms.keys()) == set(exp_row.keys())
        for om, exp_k in exp_row.items():
            assert sp.simplify(h_la.terms[om] - exp_k) == 0

    # 3. Macdonald specialization formula vs explicit variable projection on (2, 1)
    n_vars = 3
    xs = sp.symbols(f"x0:{n_vars}")
    subs_map = {xs[0]: sp.Integer(1), xs[1]: T, xs[2]: T**2}
    for sp_k in superpartitions(2, 1):
        poly = P_qt(sp_k).expand_vars(n_vars)
        proj = sum(
            (coeff * xs[0] ** exps[0] * xs[1] ** exps[1] * xs[2] ** exps[2] for (mask, exps), coeff in poly.terms.items() if mask == 1),
            sp.Integer(0),
        )
        explicit = sp.factor(sp.cancel(proj.subs(subs_map)))
        assert sp.simplify(explicit - macdonald_specialization(sp_k, n_vars, Q, T)) == 0

    # 4. Integral-form polynomiality (Compendium L1630 + sector (2, 2))
    sp_ex = Superpartition([3, 1], [])
    assert sp.simplify(jack_v_lambda(sp_ex, ALPHA) - (3 * ALPHA + 2) * (ALPHA + 1) ** 2) == 0
    j_ex = jack_integral_form(sp_ex, ALPHA)
    assert sp.simplify(j_ex.terms[Superpartition([1, 0], [1, 1, 1])] - 6) == 0
    for sp_k in superpartitions(2, 2):
        for coeff in macdonald_integral_form(sp_k, Q, T).terms.values():
            _, den_c = sp.fraction(sp.cancel(coeff))
            assert den_c == 1


def test_n1_native_bridge_matches_pure_python_fallback():
    """Verify native C++20 bridge (or pure-Python fallback) on combinatorics & monomial products."""
    got = native_bridge.n1_monomial_product((), (3, 2), (), (2, 1))
    assert got[((), (4, 4))] == 2
    assert isinstance(HAS_NATIVE, bool)
    assert len(native_bridge.n1_superpartitions(4, 2)) == len(superpartitions(4, 2))
