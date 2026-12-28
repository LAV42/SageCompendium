"""Comprehensive test suite for the modernized SageCompendium package.

Runs cleanly under standard Python 3 (via ``uv run pytest``) without requiring
a SageMath installation, while exercising:
1. Python 3 compilation & AST hygiene across every ``.py`` file.
2. Bug-fixed Pieri rules (RMI, CMI, RMII, CMII) and all 4 super-Schur transitions.
3. Monomial product bosonic summand-pair multiplicity regression tests.
4. Shared-machinery ``superpoly`` backend adapter & rational-ring coercion.
5. Portable JSON cache (``.json`` / ``.json.gz``) and graceful ``.sobj`` fallback.
6. ``Superspace`` (``superpoly`` backend, zero ``globals()`` pollution, Hecke/CMS ops).
7. Mock-Sage verification of ``superpartition.py``, ``algebra.py``, and legacy root shims.
8. Schema validation of ``SageCompendium.ipynb`` (338 cells) and end-to-end
   execution of ``SuperpolyCompendium.ipynb``.
"""

from __future__ import annotations

import ast
import importlib
import importlib.util
import inspect
import py_compile
import sys
import types
import warnings
from fractions import Fraction
from pathlib import Path

import nbformat
import pytest
import sympy as sp

PKG_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = PKG_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from sage_compendium import (  # noqa: E402
    HAS_CORE,
    HAS_SUPERPOLY,
    SuperCache,
    Superspace,
    backend,
    cache,
    pieri,
    superspace,
)
from sage_compendium.core import _native_bridge as native_bridge  # noqa: E402
from sage_compendium.n1 import (  # noqa: E402
    ALPHA,
    P_alpha,
    Q,
    T,
    e,
    h,
    m,
    p,
    s,
    s_star,
    sbar,
    sbar_star,
    superpartitions,
)
from sage_compendium.n1 import Superpartition as SpSpart  # noqa: E402

# ---------------------------------------------------------------------------
# 1. Compilation & AST Hygiene Tests
# ---------------------------------------------------------------------------


def _all_package_py_files() -> list[Path]:
    return sorted(
        path
        for path in PKG_ROOT.rglob("*.py")
        if ".git" not in path.parts and "tests" not in path.parts
    )


def test_all_python_files_compile_cleanly_without_warnings():
    py_files = _all_package_py_files()
    assert len(py_files) >= 10
    for py_path in py_files:
        py_compile.compile(str(py_path), doraise=True)
        src = py_path.read_text(encoding="utf-8")
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            ast.parse(src, filename=str(py_path))
        syntax_warns = [w for w in caught if issubclass(w.category, SyntaxWarning)]
        assert not syntax_warns, f"{py_path} emitted SyntaxWarning: {syntax_warns}"


def test_ast_hygiene_no_py2_no_globals_pollution_no_sr_roundtrips():
    """Enforce zero unichr, zero six, zero globals() calls, and zero SR round-trips."""
    for py_path in _all_package_py_files():
        src = py_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(py_path))

        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert alias.name != "six", f"Forbidden 'six' import in {py_path}"
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                assert not mod.startswith("six"), f"Forbidden 'six' import in {py_path}"
                assert mod != "sage.symbolic.ring", f"Forbidden SR import in {py_path}"
                assert mod not in ("sage.rings.all", "sage.arith.all"), (
                    f"Deprecated Sage import {mod} in {py_path}"
                )
            elif isinstance(node, ast.Call):
                if isinstance(node.func, ast.Name):
                    assert node.func.id != "unichr", f"Python 2 unichr in {py_path}"
                    assert node.func.id != "globals", f"globals() pollution call in {py_path}"
                    assert node.func.id != "SR", f"BR(SR(...)) anti-pattern in {py_path}"
                elif isinstance(node.func, ast.Attribute):
                    assert node.func.attr not in ("iteritems", "iterkeys", "itervalues"), (
                        f"Python 2 dict iterator .{node.func.attr}() in {py_path}"
                    )


# ---------------------------------------------------------------------------
# 2. Pieri Rules & Direct Super-Schur Transitions (pieri.py)
# ---------------------------------------------------------------------------


def test_pieri_compendium_examples_rmi_and_rmii():
    """Exact verification of Compendium eq. (3430) [RMI] and eq. (3467) [RMII]."""
    lam = SpSpart([2], [4, 1])

    rmi = pieri.row_mult_RMI(lam, 3, ferm=True)
    expected_rmi = {
        SpSpart([7, 2], [1]): -1,
        SpSpart([6, 3], [1]): -1,
        SpSpart([6, 2], [2]): -1,
        SpSpart([6, 2], [1, 1]): -1,
        SpSpart([5, 3], [1, 1]): -1,
        SpSpart([5, 2], [2, 1]): -1,
        SpSpart([5, 3], [2]): -1,
        SpSpart([5, 2], [3]): -1,
        SpSpart([4, 3], [2, 1]): -1,
        SpSpart([4, 2], [3, 1]): -1,
        SpSpart([3, 2], [4, 1]): -1,
        SpSpart([4, 2], [4]): -1,
    }
    assert rmi == expected_rmi

    rmii = pieri.row_mult_RMII(lam, 3, ferm=True)
    expected_rmii = {
        SpSpart([2, 0], [7, 1]): 1,
        SpSpart([1, 0], [6, 3]): 1,
        SpSpart([2, 0], [6, 2]): 1,
        SpSpart([2, 1], [6, 1]): 1,
        SpSpart([1, 0], [5, 4]): 1,
        SpSpart([2, 0], [5, 3]): 1,
        SpSpart([2, 0], [4, 4]): 1,
        SpSpart([3, 2], [4, 1]): -1,
    }
    assert rmii == expected_rmii


def test_pieri_rmi_rule_ii_and_simultaneous_circle_stepdown_regressions():
    """Regressions for the two subtle bugs caught in origin/pieri's is_RMI."""
    # Bug 1 (Rule I(ii)): s_(0;1) * h_2 MUST exclude (1;2) because row 1 of Lambda has length 1 < 2
    res1 = pieri.row_mult_RMI(SpSpart([0], [1]), 2, ferm=False)
    assert SpSpart([1], [2]) not in res1
    assert res1 == {SpSpart([0], [3]): 1, SpSpart([0], [2, 1]): 1}

    # Same Rule I(ii) check for s_(1,0;) * h_2: MUST exclude (2,1;)
    res2 = pieri.row_mult_RMI(SpSpart([1, 0], []), 2, ferm=False)
    assert SpSpart([2, 1], []) not in res2
    assert res2 == {
        SpSpart([3, 0], []): 1,
        SpSpart([2, 0], [1]): 1,
        SpSpart([1, 0], [2]): 1,
    }

    # Bug 2 (greedy circle matching): s_(1,0;2) * p~_2 MUST include (2,1,0;2) with sign +1
    res3 = pieri.row_mult_RMI(SpSpart([1, 0], [2]), 2, ferm=True)
    assert res3[SpSpart([2, 1, 0], [2])] == 1


@pytest.mark.slow
def test_pieri_all_four_predicates_match_superpoly_and_native():
    """Verify RMI, CMI, RMII, CMII and all 4 Pieri transitions against superpoly."""
    # Cross-check against C++20 native Pieri engine up to n=5, m=3
    for n, mm in [(2, 1), (3, 1), (4, 1), (3, 2), (4, 2), (3, 3)]:
        for lam in superpartitions(n, mm):
            for r in range(0, 3):
                if n + r > 5:
                    continue
                got_pt = {(om.fermionic, om.bosonic): c for om, c in pieri.row_mult_RMI(lam, r, True).items()}
                assert got_pt == native_bridge.n1_pieri_ptilde_on_s(lam.fermionic, lam.bosonic, r)
                got_ht = {(om.fermionic, om.bosonic): c for om, c in pieri.row_mult_RMII(lam, r, True).items()}
                assert got_ht == native_bridge.n1_pieri_htilde_on_sstar(lam.fermionic, lam.bosonic, r)
                if r >= 1:
                    got_h = {(om.fermionic, om.bosonic): c for om, c in pieri.row_mult_RMI(lam, r, False).items()}
                    assert got_h == native_bridge.n1_pieri_h_on_s(lam.fermionic, lam.bosonic, r)
                    got_hs = {(om.fermionic, om.bosonic): c for om, c in pieri.row_mult_RMII(lam, r, False).items()}
                    assert got_hs == native_bridge.n1_pieri_h_on_sstar(lam.fermionic, lam.bosonic, r)

    # Verify CMI and CMII column multiplications against superpoly exact products
    for n, mm in [(1, 1), (2, 1), (2, 2)]:
        for lam in superpartitions(n, mm):
            for ferm in (False, True):
                for r in range(0 if ferm else 1, 3):
                    if n + r > 3:
                        continue
                    rhs_s = s[[0], [1] * r] if ferm else s[[], [1] * r]
                    got_cmi = {k: sp.Integer(v) for k, v in pieri.col_mult_CMI(lam, r, ferm).items()}
                    assert got_cmi == (s(lam) * rhs_s).terms

                    rhs_ss = s_star[[0], [1] * r] if ferm else s_star[[], [1] * r]
                    got_cmii = {k: sp.Integer(v) for k, v in pieri.col_mult_CMII(lam, r, ferm).items()}
                    assert got_cmii == (s_star(lam) * rhs_ss).terms


@pytest.mark.slow
def test_pieri_all_four_sector_transitions_no_triangularity_bug():
    """Verify p<->s, h<->s*, e<->sbar, p<->sbar* including exact (-1)^m and (-1)^{m+r} signs."""
    for sector in [(3, 0), (2, 1), (3, 1), (2, 2), (3, 2), (4, 3)]:
        sparts = superpartitions(*sector)
        for kind, src_b, dst_b in [
            ("p_to_s", p, s),
            ("h_to_sstar", h, s_star),
            ("e_to_sbar", e, sbar),
            ("p_to_sbarstar", p, sbar_star),
        ]:
            fwd, inv = pieri.build_pieri_sector_transitions(sparts, kind)
            for la in sparts:
                got_fwd = {k: sp.Rational(v.numerator, v.denominator) for k, v in fwd[la].items()}
                assert got_fwd == dst_b(src_b(la)).terms, f"Forward mismatch {kind} on {la}"
                got_inv = {k: sp.Rational(v.numerator, v.denominator) for k, v in inv[la].items()}
                assert got_inv == src_b(dst_b(la)).terms, f"Inverse mismatch {kind} on {la}"


# ---------------------------------------------------------------------------
# 3. Shared-Machinery Backend Adapter & Monomial Product Regression
# ---------------------------------------------------------------------------


def test_monomial_product_bosonic_summand_pair_regression():
    """Regression test: m[[],[3,2]] * m[[],[2,1]] at m[[],[4,4]] must equal 2, not 1."""
    b = backend.get_backend()
    prod = b.monomial_product(([], [3, 2]), ([], [2, 1]))
    assert prod[((), (4, 4))] == 2

    # Also verify m(h[[],[3,3]]) at m[[],[3,3]] == 4 (not 3)
    assert m(h[[], [3, 3]]).coefficient(SpSpart([], [3, 3])) == 4


def test_sympy_ring_coercion_without_sr():
    """Verify exact sympy_expr_to_sage coercion works standalone without superpoly."""

    class MockField:
        def __init__(self):
            self._gens = {"q": Q, "t": T, "alpha": ALPHA}

        def gens_dict(self):
            return self._gens

        def __call__(self, val):
            return sp.sympify(val)

    ring = MockField()
    expr = (2 * Q**2 * T - 3 * ALPHA + sp.Rational(5, 7)) / (1 - Q * T)
    coerced = backend.sympy_expr_to_sage(expr, ring)
    assert sp.simplify(coerced - expr) == 0
    assert sp.simplify(backend.sage_expr_to_sympy(coerced) - expr) == 0


def test_backend_capabilities_toggle_and_ring_coercion():
    assert HAS_CORE is True and HAS_SUPERPOLY is True
    assert backend.core_available() is True
    assert backend.superpoly_available() is True
    b = backend.get_backend()
    caps = b.capabilities()
    assert caps["core"] is True
    assert caps["superpoly"] is True
    assert caps["flint_engine"] is True
    assert caps["pieri"] is True
    assert caps["n2"] is True

    # Toggle off and back on cleanly
    assert backend.use_superpoly_backend(False) is False
    assert b.is_active is False
    assert backend.use_superpoly_backend(True) is True
    assert b.is_active is True

    # Test sympy_expr_to_sage directly against a mock Sage-like rational function field
    class MockField:
        def __init__(self):
            self._gens = {"q": Q, "t": T, "alpha": ALPHA}

        def gens_dict(self):
            return self._gens

        def __call__(self, val):
            return sp.sympify(val)

    ring = MockField()
    expr = (2 * Q**2 * T - 3 * ALPHA + sp.Rational(5, 7)) / (1 - Q * T)
    coerced = backend.sympy_expr_to_sage(expr, ring)
    assert sp.simplify(coerced - expr) == 0
    assert sp.simplify(backend.sage_expr_to_sympy(coerced) - expr) == 0

    # Verify Jack, Macdonald, and all 4 Schur sectors via backend
    j31 = b.jack_sector(3, 1, base_ring=ring)
    assert len(j31) == 7
    m21 = b.macdonald_sector(2, 1, base_ring=ring)
    assert len(m21) == 4
    for kind in ("s", "sbar", "s*", "sbar*"):
        schur_sec = b.schur_sector_in_m(3, 1, kind=kind, base_ring=ring)
        assert len(schur_sec) == 7


# ---------------------------------------------------------------------------
# 4. Portable JSON Cache Tests (cache.py)
# ---------------------------------------------------------------------------


def test_portable_json_cache_roundtrip_and_legacy_fallback(tmp_path: Path):
    # Test decoding both SageCompendium '2,0;3,1' and superpoly '[2,0];[3,1]' keys
    assert cache.decode_spart_key("2,0;3,1") == ((2, 0), (3, 1))
    assert cache.decode_spart_key("[2,0];[3,1]") == ((2, 0), (3, 1))
    assert cache.decode_spart_key(";") == ((), ())
    assert cache.decode_spart_key("[];[]") == ((), ())

    sample_sector = {
        ((2,), ()): {((2,), ()): sp.Integer(1), ((1,), (1,)): 2 / (ALPHA + 1)},
        ((1,), (1,)): {((1,), (1,)): sp.Integer(1)},
    }
    if HAS_SUPERPOLY:
        sample_sector = backend.get_backend().jack_sector(2, 1)

    # Plain JSON round-trip
    sc = SuperCache(tmp_path, compress=False)
    out_file = sc.update_sector("Jack_m", (2, 1), sample_sector)
    assert out_file.is_file() and out_file.suffix == ".json"
    assert sc.available_sectors("Jack_m") == [(2, 1)]

    loaded = sc.load_basis_cache(
        "Jack_m",
        spart_builder=lambda f, b_parts: (f, b_parts),
        coeff_parser=lambda raw: sp.cancel(sp.sympify(raw)),
    )
    assert loaded[(2, 1)] == sample_sector

    # Gzipped JSON round-trip
    gz_dir = tmp_path / "gz"
    sc_gz = SuperCache(gz_dir, compress=True)
    macdo_sample = backend.get_backend().macdonald_sector(2, 1) if HAS_SUPERPOLY else sample_sector
    gz_file = sc_gz.save_basis_cache("Macdo_m", {(2, 1): macdo_sample})
    assert gz_file.name == "Macdo_m.json.gz"
    loaded_gz = sc_gz.load_basis_cache(
        "Macdo_m",
        spart_builder=lambda f, b_parts: (f, b_parts),
        coeff_parser=lambda raw: sp.cancel(sp.sympify(raw)),
    )
    assert len(loaded_gz[(2, 1)]) == len(macdo_sample)

    # Graceful fallback when only legacy Python 2 .sobj files exist without SageMath
    legacy_dir = tmp_path / "legacy"
    legacy_dir.mkdir()
    (legacy_dir / "Jack_m.sobj").write_bytes(b"corrupt-py2-pickle-bytes")
    sc_legacy = SuperCache(legacy_dir)
    assert sc_legacy.load_basis_cache("Jack_m", allow_legacy_sobj=True) == {}


# ---------------------------------------------------------------------------
# 5. Modernized Superspace Tests (superspace.py with superpoly backend)
# ---------------------------------------------------------------------------


def test_superspace_superpoly_backend_no_globals_pollution():
    before_globals = set(globals().keys())
    ss = superspace(4, backend="core")
    assert isinstance(ss, Superspace)
    assert ss.backend == "core"
    assert set(globals().keys()) == before_globals  # zero globals() pollution!

    # Attribute access and explicit variable injection into a local dict
    assert ss.x_0 == ss.x(0)
    assert ss.theta_1 == ss.theta(1)
    ns: dict = {}
    ss.inject_variables(ns)
    assert ns["x_2"] == ss.x(2) and ns["theta_3"] == ss.theta(3)

    # Differentiation & permutation (including legacy alias apply_permuation)
    expr = ss.theta_0 * ss.theta_1 * ss.x_0 * ss.x_0 * ss.x_2
    assert ss.diff(expr, ss.theta_1) == (-ss.theta_0 * ss.x_0 * ss.x_0 * ss.x_2)
    perm = (1, 0, 2, 3)
    p1 = ss.apply_permutation(expr, perm)
    p2 = ss.apply_permuation(expr, perm)
    assert p1 == p2

    # Monomial expansion, symmetry, projection, and Vandermonde
    sp_ex = SpSpart([2], [1])
    poly_m = ss.monomial(sp_ex)
    assert ss.is_symmetric(poly_m)
    assert ss.get_sector(poly_m) == (3, 1)
    assert ss.var_to_monomials(poly_m) == {sp_ex: sp.Integer(1)}
    assert ss.vandermonde(2) == (ss.x_0 - ss.x_1)

    # Calogero-Sutherland eigenoperators on Jack P^(alpha)_(2;1)
    jack_poly = P_alpha[[2], [1]].expand_vars(4)
    d_j = ss.Djack(jack_poly)
    del_j = ss.DeltaJack(jack_poly)
    lead = next(iter(jack_poly.terms))
    eig_d = sp.cancel(d_j.terms[lead] / jack_poly.terms[lead])
    eig_del = sp.cancel(del_j.terms[lead] / jack_poly.terms[lead])
    assert d_j == jack_poly.scale(eig_d)
    assert del_j == jack_poly.scale(eig_del)

    # Hecke operator T_i and Tw
    sym_lin = ss.x_0 + ss.x_1 + ss.x_2 + ss.x_3
    assert ss.T_i(sym_lin, 0) == sym_lin.scale(T)
    assert ss.Tw(sym_lin, [0, 1]) == sym_lin.scale(T**2)


# ---------------------------------------------------------------------------
# 6. Mock-Sage Sanity Tests for superpartition.py, algebra.py & Root Shims
# ---------------------------------------------------------------------------


def _install_mock_sage(monkeypatch: pytest.MonkeyPatch) -> None:
    """Install minimal mock ``sage.*`` modules so Sage modules can be imported in pytest."""

    def add_mod(name: str, **attrs):
        mod = types.ModuleType(name)
        for k, v in attrs.items():
            setattr(mod, k, v)
        monkeypatch.setitem(sys.modules, name, mod)
        return mod

    class MockClonableArray(list):
        def __init__(self, parent, lst):
            super().__init__(lst)
            self._parent = parent

        def parent(self):
            return self._parent

        def _getitem(self, idx):
            return self[idx]

    class MockParent:
        def __init__(self, *args, **kwargs):
            pass

        @property
        def element_class(self):
            return self.Element

        def __call__(self, *args, **kwargs):
            return self._element_constructor_(*args, **kwargs)

    class MockUniqueRep:
        pass

    class MockCFM:
        class Element:
            pass

        def __init__(self, *args, **kwargs):
            pass

    class MockCategory:
        pass

    class MockSets:
        pass

    add_mod("sage")
    add_mod("sage.arith")
    add_mod("sage.arith.srange", srange=lambda a, b, step=1: list(range(a, b, step)))
    add_mod("sage.arith.functions", lcm=lambda a, b=None: 1)
    add_mod("sage.arith.misc", gcd=lambda a, b=None: 1, lcm=lambda a, b=None: 1)
    add_mod("sage.categories")
    add_mod("sage.categories.sets_cat", Sets=MockSets)
    add_mod("sage.categories.algebras", Algebras=lambda r: MockCategory())
    add_mod("sage.categories.all", Algebras=lambda r: MockCategory())
    add_mod("sage.categories.realizations", Category_realization_of_parent=MockCategory)
    add_mod("sage.combinat")
    add_mod("sage.combinat.free_module", CombinatorialFreeModule=MockCFM)
    add_mod("sage.combinat.partition", Partition=lambda x: x)
    add_mod("sage.combinat.partitions", ZS1_iterator=lambda n: iter([]), ZS1_iterator_nk=lambda n, k: iter([]))
    add_mod("sage.combinat.sf")
    add_mod("sage.combinat.sf.sf", SymmetricFunctions=lambda r: None)
    add_mod("sage.functions")
    add_mod("sage.functions.other", factorial=lambda n: int(sp.factorial(n)))
    add_mod("sage.matrix")
    add_mod("sage.matrix.constructor", Matrix=lambda *a, **kw: None)
    add_mod("sage.misc")
    add_mod("sage.misc.bindable_class", BindableClass=object)
    add_mod("sage.misc.cachefunc", cached_function=lambda f: f, cached_method=lambda f: f)
    add_mod("sage.misc.flatten", flatten=lambda xs: [y for x in xs for y in x])
    add_mod("sage.misc.misc_c", prod=lambda xs: int(sp.prod(xs)))
    add_mod("sage.misc.prandom", randint=lambda a, b: a)
    add_mod("sage.rings")
    add_mod("sage.rings.infinity", Infinity=sp.oo)
    add_mod("sage.rings.integer", Integer=int)
    add_mod("sage.rings.rational_field", QQ=Fraction)
    add_mod("sage.structure")
    add_mod("sage.structure.list_clone", ClonableArray=MockClonableArray)
    add_mod("sage.structure.parent", Parent=MockParent)
    add_mod("sage.structure.richcmp", op_LT=0, op_LE=1, op_EQ=2, op_NE=3, op_GT=4, op_GE=5)
    add_mod("sage.structure.unique_representation", UniqueRepresentation=MockUniqueRep)


def test_mock_sage_superpartition_algebra_and_legacy_shims(monkeypatch: pytest.MonkeyPatch):
    _install_mock_sage(monkeypatch)
    # Remove any cached imports of these modules so they reload cleanly against mock sage
    for mod_name in [
        "sage_compendium.sage.superpartition",
        "sage_compendium.sage.bases_common",
        "sage_compendium.sage.bases_classical",
        "sage_compendium.sage.bases_schur",
        "sage_compendium.sage.bases_orthogonal",
        "sage_compendium.sage.morphisms",
        "sage_compendium.sage.algebra",
        "sage_compendium.superpartition",
        "sage_compendium.algebra",
        "superpartition",
        "sym_superfunct",
        "superspace",
        "all",
    ]:
        monkeypatch.delitem(sys.modules, mod_name, raising=False)

    monkeypatch.syspath_prepend(str(PKG_ROOT))

    sp_mod = importlib.import_module("sage_compendium.sage.superpartition")
    alg_mod = importlib.import_module("sage_compendium.sage.algebra")
    compat_sp = importlib.import_module("sage_compendium.superpartition")
    compat_alg = importlib.import_module("sage_compendium.algebra")
    assert compat_sp.Superpartitions is sp_mod.Superpartitions
    assert compat_alg.SymSuperfunctionsAlgebra is alg_mod.SymSuperfunctionsAlgebra
    assert alg_mod.SymSuperfunctionsAlgebra.Monomial is alg_mod.Monomial
    assert alg_mod.SymSuperfunctionsAlgebra.Jack is alg_mod.Jack
    assert alg_mod.SymSuperfunctionsAlgebra.Macdonald is alg_mod.Macdonald

    # 1. BosonicPartition edge cases: empty conjugate & op_NE on equal partitions!
    bp_empty = sp_mod._BosonicPartitions([])
    assert list(bp_empty.conjugate()) == []
    bp1 = sp_mod._BosonicPartitions([2, 1])
    bp2 = sp_mod._BosonicPartitions([2, 1])
    assert bp1._richcmp_(bp2, 2) is True   # op_EQ
    assert bp1._richcmp_(bp2, 3) is False  # op_NE (fixed bug!)
    assert hash(bp1) == hash(bp2)

    # 2. Superpartitions.sort_by_dominance accepts dict_keys view (Python 3 fix!)
    s1 = sp_mod._Superpartitions([[2], [1]])
    s2 = sp_mod._Superpartitions([[1], [2]])
    d = {s2: 1, s1: 2}
    ordered = sp_mod.Superpartitions.sort_by_dominance(d.keys())
    assert len(ordered) == 2 and set(ordered) == {s1, s2}
    assert s1.diagram_str()  # uses chr(), no unichr

    # 3. Direct regression test of SymSuperfunctionsAlgebra.Monomial.add_altnota_sparts + give_prod_coeff!
    #    m[[],[3,2]] * m[[],[2,1]] at m[[],[4,4]] MUST give coefficient 2!
    left = sp_mod._Superpartitions([[], [3, 2]])
    right = sp_mod._Superpartitions([[], [2, 1]])
    alt_a = left.switch_notation("a", len(right))
    alt_b = right.switch_notation("b", len(left))
    perms_b = alg_mod.unique_perm_list_elements(alt_b)
    sums = {
        added
        for x in perms_b
        if x and (added := alg_mod.SymSuperfunctionsAlgebra.Monomial.add_altnota_sparts(alt_a, x)) != ()
    }
    coeff_44 = sum(
        alg_mod.SymSuperfunctionsAlgebra.Monomial.give_prod_coeff(x)
        for x in sums
        if list(sp_mod.Superpartitions.switch_back(x)[1]) == [4, 4]
    )
    assert coeff_44 == 2, f"Expected 2 for m[[],[3,2]]*m[[],[2,1]] at [4,4], got {coeff_44}"

    # 4. Verify morph_Schur_to_SchurBarStar uses self._SchurBarStar (NOT self._SchurStar!)
    segment = inspect.getsource(alg_mod.SymSuperfunctionsAlgebra.morph_Schur_to_SchurBarStar)
    assert "_SchurBarStar" in segment
    assert "self._SchurStar(" not in segment

    # 5. Verify thin backwards-compatible shims at repo root re-export exact objects
    shim_sp = importlib.import_module("superpartition")
    shim_alg = importlib.import_module("sym_superfunct")
    shim_ss = importlib.import_module("superspace")
    assert shim_sp.Superpartitions is sp_mod.Superpartitions
    assert shim_alg.SymSuperfunctionsAlgebra is alg_mod.SymSuperfunctionsAlgebra
    assert shim_ss.superspace is Superspace
    assert shim_ss.Superspace is Superspace


    # 6. Verify modular Sage N=2 wrapper imports cleanly in mock-Sage mode
    monkeypatch.delitem(sys.modules, "sage_compendium.sage.n2_algebra", raising=False)
    n2_alg_mod = importlib.import_module("sage_compendium.sage.n2_algebra")
    assert n2_alg_mod.N2SymSuperfunctionsAlgebra.Monomial is n2_alg_mod.N2Monomial
    assert n2_alg_mod.N2SymSuperfunctionsAlgebra.Jack is n2_alg_mod.N2Jack


# ---------------------------------------------------------------------------
# 7. Notebook Validation & End-to-End Execution Tests
# ---------------------------------------------------------------------------


def test_sage_compendium_notebook_is_valid_python3():
    nb_path = PKG_ROOT / "SageCompendium.ipynb"
    nb = nbformat.read(str(nb_path), as_version=4)
    nbformat.validate(nb)
    assert len(nb.cells) == 338
    assert nb.metadata["kernelspec"]["display_name"] == "SageMath"
    assert nb.metadata["language_info"]["pygments_lexer"] == "ipython3"

    for idx, cell in enumerate(nb.cells):
        if cell.cell_type != "code":
            continue
        src = cell.source
        assert "apply_permuation" not in src, f"Misspelled apply_permuation in cell {idx}"
        assert ".keys()[" not in src, f"Python 2 dict_keys indexing in cell {idx}"
        assert ".items()[" not in src, f"Python 2 dict_items indexing in cell {idx}"
        with warnings.catch_warnings(record=True) as caught:
            warnings.simplefilter("always")
            ast.parse(src, filename=f"SageCompendium.ipynb#cell-{idx}")
        syntax_warns = [w for w in caught if issubclass(w.category, SyntaxWarning)]
        assert not syntax_warns, f"Cell {idx} emitted SyntaxWarning: {syntax_warns}"


@pytest.mark.slow
def test_superpoly_compendium_notebook_validates_and_executes_end_to_end():
    nb_path = PKG_ROOT / "SuperpolyCompendium.ipynb"
    nb = nbformat.read(str(nb_path), as_version=4)
    nbformat.validate(nb)
    code_cells = [c for c in nb.cells if c.cell_type == "code"]
    assert len(code_cells) >= 8

    ns: dict = {}
    for idx, cell in enumerate(code_cells):
        exec(compile(cell.source, f"SuperpolyCompendium.ipynb#code-{idx}", "exec"), ns)


@pytest.mark.slow
def test_n2_compendium_notebook_validates_and_executes_end_to_end():
    nb_path = PKG_ROOT / "notebooks" / "03_N2_Superpolynomials.ipynb"
    nb = nbformat.read(str(nb_path), as_version=4)
    nbformat.validate(nb)
    code_cells = [c for c in nb.cells if c.cell_type == "code"]
    assert len(code_cells) >= 4

    ns: dict = {}
    for idx, cell in enumerate(code_cells):
        exec(compile(cell.source, f"03_N2_Superpolynomials.ipynb#code-{idx}", "exec"), ns)
