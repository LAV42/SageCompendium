"""Mathematical verification suite for published N=2 superpolynomials (arXiv:1511.05002 & 1801.02421)."""

from __future__ import annotations

from pathlib import Path

import pytest
import sympy as sp

from sage_compendium.core.n2.algebra import _sympy_n2_jack_sector
from sage_compendium.n2 import (
    ALPHA,
    N2Superpartition,
    N2SuperspacePoly,
    flint_n2_jack_sector,
    load_maple_jacks,
    load_maple_jacks_flint,
    n2_down_hook,
    n2_e_to_m,
    n2_h_to_m,
    n2_Ibar_n,
    n2_Ibarbar_n,
    n2_Iubar_n,
    n2_jack_evaluation,
    n2_jack_sector,
    n2_monomial_poly,
    n2_omega_alpha,
    n2_scalar_product_m,
    n2_scms_hamiltonian,
    n2_superpartitions,
)

MAPLE_JACKS_DIR = Path(__file__).resolve().parents[1] / "fixtures" / "n2_jacks"


def test_n2_jacks_norms_and_maple_parity_fast():
    """Verify FLINT N=2 Jacks match Maple reference tables and closed norms on core sectors."""
    for sec in [(3, 0, 0, 0), (3, 1, 0, 0), (2, 1, 0, 1), (2, 0, 1, 2)]:
        maple_file = MAPLE_JACKS_DIR / f"Jacks_{sec[0]}_{sec[1]}_{sec[2]}_{sec[3]}.txt"
        expected = load_maple_jacks_flint(maple_file)
        computed = flint_n2_jack_sector(*sec, as_sympy=False)
        assert computed == expected

        jacks = n2_jack_sector(*sec)
        for lam, expansion in jacks.items():
            ip = n2_scalar_product_m(expansion, expansion, ALPHA)
            assert sp.simplify(ip - lam.jack_norm(ALPHA)) == 0


@pytest.mark.slow
def test_n2_flint_jacks_match_all_16_published_maple_tables_bit_for_bit():
    """Verify flint_n2_jack_sector matches ALL 16 published Maple Jacks/*.txt tables bit-for-bit."""
    files = sorted(MAPLE_JACKS_DIR.glob("Jacks_*.txt"))
    assert len(files) == 16

    for f in files:
        sec = tuple(int(x) for x in f.stem.split("_")[1:])
        computed_raw = flint_n2_jack_sector(*sec, as_sympy=False)
        expected_raw = load_maple_jacks_flint(f)
        assert set(computed_raw.keys()) == set(expected_raw.keys()), f"Key mismatch in {f.name}"
        for lam in expected_raw:
            assert computed_raw[lam] == expected_raw[lam], f"Mismatch in {f.name} for {lam}"

    # Verify alternate S_3 dominance modes against SymPy reference
    for alt_mode in [(1, 3, 2), (2, 1, 3), (3, 2, 1)]:
        fl_jacks = flint_n2_jack_sector(2, 1, 1, 1, mode=alt_mode, as_sympy=True)
        sp_jacks = _sympy_n2_jack_sector(2, 1, 1, 1, mode=alt_mode)
        assert set(fl_jacks.keys()) == set(sp_jacks.keys())
        for lam in sp_jacks:
            for mu in sp_jacks[lam]:
                assert sp.simplify(fl_jacks[lam][mu] - sp_jacks[lam][mu]) == 0


def test_n2_elementary_homogeneous_and_omega_alpha():
    """Verify N=2 h_Lambda duality with m_Omega, e_Lambda = omega_1(h_Lambda), and omega_alpha involution."""
    for sec in [(2, 1, 0, 1), (2, 0, 1, 2)]:
        sparts = n2_superpartitions(*sec)
        for sp_a in sparts:
            h_a = n2_h_to_m(sp_a)
            e_a = n2_e_to_m(sp_a)
            assert n2_omega_alpha(h_a, sp.Integer(1)) == e_a
            assert n2_omega_alpha(n2_omega_alpha(sp_a, ALPHA), 1 / ALPHA) == {sp_a: sp.Integer(1)}
            for sp_b in sparts:
                ip = n2_scalar_product_m(h_a, {sp_b: sp.Integer(1)}, sp.Integer(1))
                assert sp.simplify(ip - (1 if sp_a == sp_b else 0)) == 0


def test_n2_down_hook_and_jack_evaluation():
    """Verify n2_down_hook & n2_jack_evaluation against arXiv:1801.02421 Sec. 6.2 and explicit projection."""
    ex_sp = N2Superpartition([2], [2, 0], [1, 0], [3])
    exp_down = sp.factor(2 * (1 + ALPHA) * (2 + ALPHA) ** 2 * (3 + ALPHA) * (3 + 2 * ALPHA))
    assert sp.simplify(n2_down_hook(ex_sp, ALPHA) - exp_down) == 0
    exp_eval = sp.factor(
        2 * (3 + ALPHA) * (4 + ALPHA) * (5 + 2 * ALPHA) / ((1 + ALPHA) * (2 + ALPHA) * (3 + 2 * ALPHA))
    )
    assert sp.simplify(n2_jack_evaluation(ex_sp, 6, ALPHA) - exp_eval) == 0

    # Cross-check explicit polynomial projection E_{N, M}[P_Lambda] on (2, 1, 0, 1)
    sec = (2, 1, 0, 1)
    _, mbar, mubar, mbarbar = sec
    n_vars = 4
    jacks = flint_n2_jack_sector(*sec, as_sympy=True)
    target_mask = (1 << 0) | (1 << 1) | (1 << 2)
    zs = sp.symbols(f"z0:{n_vars}")

    for lam, exp_m in jacks.items():
        if len(lam) > n_vars:
            continue
        poly = N2SuperspacePoly.zero(n_vars)
        for mu, coeff in exp_m.items():
            poly = poly + n2_monomial_poly(mu, n_vars).scale(coeff)
        proj = sp.Integer(0)
        for (mask, exps), coeff in poly.terms.items():
            if mask == target_mask:
                mon = coeff
                for idx, e_val in enumerate(exps):
                    mon *= zs[idx] ** e_val
                proj += mon
        ev_explicit = sp.factor(sp.cancel(proj.subs({z: 1 for z in zs})))
        assert sp.simplify(ev_explicit - n2_jack_evaluation(lam, n_vars, ALPHA)) == 0


@pytest.mark.slow
def test_n2_scms_hamiltonian_and_conserved_charges_lift_degeneracies():
    """Verify H_sCMS and conserved charges Ibarbar_n, Ibar_n, Iubar_n lift all degeneracies on (2, 1, 0, 1)."""
    sec = (2, 1, 0, 1)
    n_vars = 4
    jacks = flint_n2_jack_sector(*sec, as_sympy=True)
    seen_eigs: set[tuple[sp.Expr, ...]] = set()
    h_eigs_list: list[sp.Expr] = []

    for lam, exp_m in jacks.items():
        poly = N2SuperspacePoly.zero(n_vars)
        for mu, coeff in exp_m.items():
            poly = poly + n2_monomial_poly(mu, n_vars).scale(coeff)
        lead_key = next(iter(poly.terms.keys()))
        lead_val = poly.terms[lead_key]

        h_poly = n2_scms_hamiltonian(poly, ALPHA)
        eig_h = sp.cancel(h_poly.terms[lead_key] / lead_val)
        assert h_poly == poly.scale(eig_h)
        h_eigs_list.append(eig_h)

        q0, q1, q2, q3 = lam.star_quatuor()
        p0 = list(q0) + [0] * (n_vars - len(q0))
        p1 = list(q1) + [0] * (n_vars - len(q1))
        p2 = list(q2) + [0] * (n_vars - len(q2))
        p3 = list(q3) + [0] * (n_vars - len(q3))
        expected_charges = [
            sum(ALPHA * p0[j] - j for j in range(n_vars) if p1[j] != p0[j]),
            sum(ALPHA * p0[j] - j for j in range(n_vars) if p2[j] != p1[j]),
            sum(ALPHA * p0[j] - j for j in range(n_vars) if p3[j] != p2[j]),
        ]
        charge_eigs = []
        for op_fn, exp_ev in zip((n2_Ibarbar_n, n2_Ibar_n, n2_Iubar_n), expected_charges):
            assert op_fn(poly, 1, ALPHA) == poly.scale(exp_ev)
            charge_eigs.append(sp.cancel(exp_ev))

        exp_n2 = sum((ALPHA * p0[j] - j) ** 2 for j in range(n_vars) if p1[j] != p0[j])
        assert n2_Ibarbar_n(poly, 2, ALPHA) == poly.scale(exp_n2)

        eig_tuple = (eig_h, *charge_eigs)
        assert eig_tuple not in seen_eigs
        seen_eigs.add(eig_tuple)

    assert len(set(h_eigs_list)) < len(seen_eigs)


def test_n2_maple_sympy_loader_sanity():
    """Verify load_maple_jacks returns clean monic SymPy expansions."""
    table = load_maple_jacks(MAPLE_JACKS_DIR / "Jacks_2_1_0_1.txt")
    assert len(table) == 7
    for lam, exp_m in table.items():
        assert exp_m[lam] == 1
