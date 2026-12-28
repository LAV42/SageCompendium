# `AGENTS.md` — AI Research & Engineering Guide for `SageCompendium`

Welcome to `SageCompendium`, the companion library and executable research compendium for symmetric superpolynomials in superspace (`arXiv:1903.07777` and related Laval/Talca literature).

This file defines the mathematical conventions, verification protocols, and engineering guardrails required for any human contributor or AI agent working in this repository.

---

## 1. Critical Mathematical Conventions & Sign Traps

Always check [`docs/NOTATION_ROSETTA.md`](docs/NOTATION_ROSETTA.md) before deriving signs or translating formulas from papers into code:

1. **$\alpha$ vs. $\beta = 1/\alpha$**:
   - `SageCompendium` and Jack/Macdonald papers use **$\alpha$**.
   - Physics / CMS / CFT singular-vector papers frequently use **$\beta = 1/\alpha$**. Always confirm which convention a formula uses before testing.
2. **Graded commutativity**:
   - Homogeneous superfunctions of fermionic degrees $m_f, m_g$ satisfy $f \cdot g = (-1)^{m_f m_g} g \cdot f$.
3. **Fermionic sign $(-1)^{\binom{m}{2}}$**:
   - Power-sum scalar product: $\langle p_\Lambda, p_\Omega \rangle = (-1)^{\binom{m}{2}} z_{\Lambda^s}\,\delta_{\Lambda,\Omega}$, where $m = \underline{\Lambda}$ is the fermionic degree.
   - Super-Schur $\hat{\omega}$-duality: $s_\Lambda = (-1)^{\binom{m}{2}} \hat{\omega}(\bar{s}^*_{\Lambda'})$ and $s^*_\Lambda = (-1)^{\binom{m}{2}} \hat{\omega}(\bar{s}_{\Lambda'})$.
   - `Jack.calc_norm(spart, signed=False)` returns the **positive** combinatorial norm matching `SageCompendium.ipynb`; pass `signed=True` for $\langle P^{(\alpha)}_\Lambda, P^{(\alpha)}_\Lambda \rangle_\alpha$.
4. **Power-sum involution $\hat{\omega}$**:
   - $\hat{\omega}(\tilde{p}_k) = (-1)^k \tilde{p}_k$ and $\hat{\omega}(p_k) = (-1)^{k-1} p_k$, giving $\hat{\omega}(p_\Lambda) = (-1)^{|\Lambda| - \ell(\Lambda^s)} p_\Lambda$.
5. **Non-triangularity of dual super-Schurs**:
   - Unlike classical Schur functions, $p \leftrightarrow s$, $h \leftrightarrow s^*$, $e \leftrightarrow \bar{s}$, and $p \leftrightarrow \bar{s}^*$ are **not** all triangular in dominance order. Always invert full sector matrices over $\mathbb{Q}$ (`pieri.build_pieri_sector_transitions`).
6. **Zero `BR(SR(...))` symbolic-ring round-trips**:
   - Never import `sage.symbolic.ring.SR` or call `SR(...)` inside `src/sage_compendium/`. Perform all rational arithmetic natively in `QQ['q', 't', 'alpha'].fraction_field()` (or exact rational/FLINT arithmetic).
   - Never mutate `globals()` inside library code (AST tests enforce both rules!).

---

## 2. Dual-Path Verification Rule

Never assert a mathematical identity, sign, or bugfix from a single computational path. Cross-verify every non-trivial formula via at least **two independent constructions**:

- **Super-Schurs**: Direct Pieri rules (`pieri.py`) vs. $\hat{\omega}$-duality vs. $q = t \to 0, \infty$ limits of $P^{(q,t)}_\Lambda$.
- **Jack superpolynomials**: Gram–Schmidt / FLINT orthogonalization vs. explicit superspace eigenoperators ($D_{\text{Jack}}, \Delta_{\text{Jack}}$) vs. closed norm & evaluation formulas.
- **Macdonald superpolynomials**: Exact $\mathbb{Q}(q,t)$ orthogonalization vs. specialization formula vs. Jack limit ($q = t^\alpha, t \to 1$) vs. $\hat{\omega}_{q,t}$ / $\hat{\rho}_{q,t}$ dualities.
- **Monomial products**: Always include bosonic summand-pair collision regressions such as $m_{;3,2} \cdot m_{;2,1}\big|_{m_{;4,4}} = 2$.

---

## 3. Fast vs. Full Test & Lint Commands

Use the fast suite during rapid iteration (`< 5 s`), and run the full suite + linter before opening a PR:

```bash
# Fast unit & AST hygiene suite (skips heavy sector sweeps and notebook execution)
pytest -m "not slow" -v

# Full mathematical verification suite
pytest -v

# Static lint & import order check
ruff check src tests
```

### Sector-Scaling Guardrails
When sweeping sectors $(n, m)$ over $\mathbb{Q}(\alpha)$ or $\mathbb{Q}(q,t)$, **always scale incrementally**:
- Start at $n \le 3$ (instant), step to $n = 4$, then $n = 5$ while monitoring wall time and memory.
- Persist expensive sectors with `SuperCache` (`.json` / `.json.gz`) rather than recomputing inside loops.

---

## 4. Repository Map

| Path | Role | Requires SageMath? |
| --- | --- | :---: |
| `src/sage_compendium/pieri.py` | Pure-Python bug-fixed Pieri rules (RMI/CMI/RMII/CMII) & exact $\mathbb{Q}$ transition matrices | No |
| `src/sage_compendium/cache.py` | Versioned portable JSON / `.json.gz` sector cache with legacy `.sobj` fallback | No |
| `src/sage_compendium/backend.py` | Optional high-performance backend adapter & exact SymPy-to-Sage ring coercion | No |
| `src/sage_compendium/sage/` | Modular SageMath 9–10+ `CombinatorialFreeModule` layer (`superpartition`, `superspace`, `bases_common`, `bases_classical`, `bases_schur`, `bases_orthogonal`, `morphisms`, `algebra`) | Yes (except `superspace` w/ pure-Python backend) |
| `src/sage_compendium/{algebra,superpartition,superspace}.py` & root `*.py` | Backwards-compatible re-export shims (preserve `load('all.py')` and existing imports) | Thin shim |
| `.agents/skills/` | Reusable agent workflows (`verify-superpoly`, `add-basis-or-operator`, `check-conventions`) | No |
| `docs/NOTATION_ROSETTA.md` | Unified notation & sign dictionary across papers and code | No |
| `docs/CONJECTURES.yaml` | Machine-readable catalog of open problems (`arXiv:1903.07777`, `1511.05002`, `1801.02421`) | No |
| `docs/LITERATURE_MAP.md` | Paper-and-equation to code cross-reference index | No |
