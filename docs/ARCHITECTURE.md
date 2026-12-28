# `SageCompendium` v2.1 Architecture & Bug-Fix Analysis

## Package Layout

| Path | Responsibility | Requires Sage? |
| --- | --- | :---: |
| `pyproject.toml` | Standard PEP 621 / Hatchling package definition (`sage-compendium` v2.1.0), pytest `slow` markers, `ruff` & `mypy` config. | No |
| `AGENTS.md` (`CLAUDE.md`) & `.agents/skills/` | Cross-agent research contract, mathematical sign-trap checklist, and bundled agent skills (`verify-superpoly`, `add-basis-or-operator`, `check-conventions`). | No |
| `docs/{NOTATION_ROSETTA.md,CONJECTURES.yaml,LITERATURE_MAP.md}` | Unified sign/notation dictionary, machine-readable open-problem catalog, and paper-to-code index. | No |
| `.github/workflows/{ci.yml,sage-ci.yml}` | Multi-OS Python 3.10–3.12 lint/pytest CI and SageMath 10 container integration CI. | No |
| `src/sage_compendium/__init__.py` | Top-level public API with lazy SageMath exports so pure-Python submodules always import cleanly. | No |
| `src/sage_compendium/pieri.py` | Bug-fixed combinatorial Pieri rules (`is_RMI`, `is_CMI`, `is_RMII`, `is_CMII`), row/column multiplications, pure-Python bosonic Murnaghan–Nakayama/Pieri seeds, and direct rational transition matrices (`p <-> s`, `h <-> s*`, `e <-> sbar`, `p <-> sbar*`). | No |
| `src/sage_compendium/backend.py` | Shared-machinery adapter detecting `superpoly` (including C++20 `_native_bridge`, FLINT `flint_engine`, FLINT `pieri`, and `cache`) and coercing exact SymPy/FLINT rational functions directly into Sage's `QQ['q','t','alpha'].fraction_field()` without touching `SR`. | No |
| `src/sage_compendium/cache.py` | Versioned portable JSON / `.json.gz` cache (`SuperCache`) accepting both `a1,a2;b1,b2` and `superpoly`'s `[a1,a2];[b1,b2]` keys, with graceful read-only fallback to legacy `.sobj` pickles. | No |
| `src/sage_compendium/sage/` | Modular SageMath 9–10+ `CombinatorialFreeModule` layer split cleanly into `superpartition.py`, `superspace.py`, `bases_common.py`, `bases_classical.py`, `bases_schur.py`, `bases_orthogonal.py`, `morphisms.py`, and `algebra.py` (with zero `BR(SR(...))` anti-patterns). | Yes (except `superspace` w/ pure-Python backend) |
| `src/sage_compendium/{algebra,superpartition,superspace}.py` & root `*.py` | Thin backwards-compatible shims preserving `load('all.py')` and all existing imports. | Thin shim |
| `SageCompendium.ipynb` | 338-cell SageMath companion notebook modernized to Python 3 / SageMath 9–10+. | Yes |
| `SuperpolyCompendium.ipynb` | Runnable pure-Python companion notebook covering all 7 sections of `arXiv:1903.07777` via `superpoly` + `sage_compendium`. | No |
| `tests/test_sage_compendium.py` | Fast (`pytest -m "not slow"`) + full pytest suite covering AST hygiene, Pieri rules, monomial regressions, backend coercion, JSON caches, `Superspace`, modular `sage/` mock-Sage checks, shims, and notebooks. | No |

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
