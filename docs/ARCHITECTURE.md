# `SageCompendium` v3.0 Architecture & Bug-Fix Analysis

## Package Layout

| Path | Responsibility | Requires Sage? |
| --- | --- | :---: |
| `pyproject.toml` & `CITATION.cff` | PEP 621 / Hatchling package (`sage-compendium` v3.0.0) with core `sympy`/`numpy`/`python-flint`, optional `[native]`/`[docs]`/`[dev]`, pytest `slow` markers, `ruff`/`mypy`, and Zenodo-ready citation metadata. | No |
| `src/sage_compendium/core/n1/` (`sage_compendium.n1`) | Standalone pure-Python + FLINT + C++20 $\mathcal{N}=1$ engine (`superpartition`, `algebra`, `flint_engine`, `pieri`, `bernstein`, `cherednik`, `superspace`). | No |
| `src/sage_compendium/core/n2/` (`sage_compendium.n2`) | Standalone published $\mathcal{N}=2$ engine (`1511.05002`, `1801.02421`: `superpartition`, `algebra`, `flint_n2`, 6 $S_3$ modes, FLINT Jacks, sCMS Hamiltonian & conserved charges `Ibarbar`/`Ibar`/`Iubar`, Maple table loader). | No |
| `cpp/superpoly_core.cpp`, `cpp/build_native.py` | Optional 24-kernel C++20 pybind11 accelerator (`57×–314×` combinatorics speedup) with automatic pure-Python fallback. | No |
| `src/sage_compendium/pieri.py` | Pure-Python bug-fixed Pieri rules (`is_RMI`, `is_CMI`, `is_RMII`, `is_CMII`) and direct rational transition matrices. | No |
| `src/sage_compendium/backend.py` | Built-in adapter delegating heavy SageMath operations to `sage_compendium.core` and coercing exact rational functions into `QQ['q','t','alpha'].fraction_field()` without touching `SR`. | No |
| `src/sage_compendium/cache.py` | Versioned portable JSON / `.json.gz` cache (`SuperCache`) with graceful read-only fallback to legacy `.sobj` pickles. | No |
| `src/sage_compendium/sage/` | Modular SageMath 9–10+ `CombinatorialFreeModule` layer for both $\mathcal{N}=1$ (`SymSuperfunctionsAlgebra`) and $\mathcal{N}=2$ (`N2SymSuperfunctionsAlgebra`). | Yes (except `superspace` w/ `backend="core"`) |
| `src/sage_compendium/{algebra,superpartition,superspace}.py` & root `*.py` | Thin backwards-compatible shims preserving `load('all.py')` and all existing imports. | Thin shim |
| `SuperpolyCompendium.ipynb` & `notebooks/03_N2_Superpolynomials.ipynb` | Standalone executable pure-Python companion notebooks for $\mathcal{N}=1$ (`1903.07777`) and $\mathcal{N}=2$ (`1511.05002`, `1801.02421`). | No |
| `SageCompendium.ipynb` | 338-cell SageMath companion notebook modernized to Python 3 / SageMath 9–10+. | Yes |
| `AGENTS.md` (`CLAUDE.md`), `.agents/skills/`, `docs/`, `mkdocs.yml` | Cross-agent contract, bundled skills, Rosetta Stone, machine-readable `CONJECTURES.yaml`, literature map, and MkDocs Material + KaTeX docs. | No |
| `tests/{test_sage_compendium.py,n1/,n2/,fixtures/n2_jacks/}` | Unified test suite covering AST hygiene, N=1 core/FLINT/Cherednik/Bernstein/Pieri, N=2 core/sCMS/charges + 16/16 Maple `Jacks_*.txt` parity fixtures, mock-Sage layers, and notebooks. | No |

---

## Shared Machinery with `superpoly`

```text
SymSuperfunctionsAlgebra (SageMath)
   ├── Monomial.product_on_basis ──▶ backend.monomial_product ──▶ superpoly._native_bridge (C++20) / superpoly.n1
   ├── Jack._gram_sector         ──▶ backend.jack_sector      ──▶ superpoly.n1.flint_engine (FLINT Q(alpha))
   ├── Macdonald._gram_sector    ──▶ backend.macdonald_sector ──▶ superpoly.n1.flint_engine (FLINT Q(q,t))
   ├── Schur/Bar/Star/BarStar    ──▶ sage_compendium.pieri    ──▶ exact QQ Pieri matrices (no Macdonald limits!)
   ├── SuperCache                ──▶ portable .json / .json.gz (compatible with superpoly.cache key format)
   └── Superspace                ──▶ Singular (in Sage) OR superpoly.n1.superspace (without Singular)
```

Calling `sage_compendium.use_superpoly_backend(False)` cleanly disables delegation and exercises the pure-SageMath fallback paths.

---

## Mathematical & Python 3 Bugs Fixed (Audited Against `arXiv:1903.07777`)

### Fixed from `master`
1. **Monomial product bosonic summand-pair bug (`algebra.py`)**: Original `add_altnota_sparts` / `give_prod_coeff` omitted original bosonic part values from row tags, collapsing distinct decompositions summing to the same part (e.g., `3+1` and `2+2` in `m[[],[3,2]] * m[[],[2,1]]` at `m[[],[4,4]]` gave `1` instead of `2`, and `m(h[[],[3,3]])` gave `3` instead of `4` at `m[[],[3,3]]`). Fixed by recording the exact summand signature `(val_a, kind_a, val_b, kind_b)` and computing exact multinomial counts.
2. **`morph_Schur_to_SchurBarStar` (`algebra.py`)**: Previously constructed elements in `self._SchurStar` instead of `self._SchurBarStar`. Fixed and simplified via exact $\hat{\omega}$-duality $s_\Lambda = (-1)^{\binom{m}{2}} \hat{\omega}(\bar{s}^*_{\Lambda'})$.
3. **`BR(SR(...))` symbolic-ring round-trips (`algebra.py`)**: Eliminated from `_gram_schmidt`, `omega_alpha`, `omega_qt`, `collect`, and `_schur_qt_limit` (which now computes exact univariate rational limits in $\mathbb{Q}(t)$ without Maxima).
4. **`BosonicPartition._richcmp_` & `conjugate()` (`superpartition.py`)**: Fixed `op_NE` returning `True` for equal partitions, fixed `conjugate()` crashing on `[]`, fixed `Superpartition._richcmp_` hash-based inequality, fixed off-by-one `randint` in `Superpartitions._an_element_`, and converted `sort_by_dominance` to accept arbitrary iterables including Python 3 `dict_keys`.
5. **`morph_gqt_to_p` & `Powersum._rho_qt_spart` (`algebra.py`)**: Replaced positional `BR.gens()` unpacking (which broke when `BR` had 2 vs 3 generators) with `BR.gens_dict()['q']`, `BR.gens_dict()['t']`.
6. **`part_scalar_jack` (`algebra.py`)**: Now uses signed `z_lambda_signed()` including $(-1)^{\binom{m}{2}}$.
7. **`Superspace` `globals()` pollution & typo (`superspace.py`)**: Removed all `globals()[...]` mutations, added canonical `apply_permutation` (retaining `apply_permuation` alias), and fixed Python 3 `list(range(...))` in `_mac_from_ns`.
8. **`SageCompendium.ipynb`**: Updated kernelspec/language_info from SageMath 8.1 / Python 2.7 to modern SageMath / Python 3; fixed `dict_keys`/`dict_values`/`dict_items` indexing and concatenation (`cells 167, 207, 215, 264, 276, 280`), `range(...).reverse()` (`cells 172, 311`), integer division `// 2` (`cells 200, 207`), raw LaTeX strings (`cells 282, 319, 320, 324, 325`), `apply_permutation` (`cell 61`), and explicit `ss.x_vars()`/`ss.theta_vars()` unpacking (`cells 48, 239, 246, 305`).

### Fixed from `origin/pieri` (commits `b3ee2c9..4713e46`)
1. **`is_RMI` Rule I(ii) bug**: Original code checked the *old* circle column `circ[1] > Lambda.star()[circ[0]-2]` instead of the *new* column `d > Lambda.star()[r-2]`, spuriously accepting `(1; 2)` in `s_{(0;1)} * h_2` and `(2, 1;)` in `s_{(1,0;)} * h_2`.
2. **`is_RMI` greedy circle-matching bug**: Original code iterated over unordered `LamCircles` with `if/elif`, missing valid diagrams when two adjacent circles simultaneously stepped down one row (e.g., `(2, 1, 0; 2)` in `s_{(1,0;2)} * \tilde{p}_2`). Fixed using the unique order-preserving bijection between sorted circles of $\Lambda$ and $\Omega$.
3. **`is_RMII` Python 3 bug**: Replaced `j_coord[...] != range(...)` (always `False` in Python 3) with `list(range(...))` and exact remaining-circle count validation.
4. **Missing graded signs in `sbar` and `sbar*` Pieri rules**: Added the exact $(-1)^m$ sign to $\bar{s}_\Lambda \cdot \tilde{e}_r$ and the exact $(-1)^{m+r}$ sign to $\bar{s}^*_\Lambda \cdot \tilde{p}_r$ (on `origin/pieri`, `p -> sbar*` was off by $(-1)^{|\Lambda^a|}$ whenever $|\Lambda^a|$ was odd).
5. **Non-triangularity of dual super-Schurs (commit `9062893`)**: All four super-Schur coercions (`p <-> s`, `h <-> s*`, `e <-> sbar`, `p <-> sbar*`) use exact full-matrix inversion over $\mathbb{Q}$ rather than faulty triangular inversion assumptions.
