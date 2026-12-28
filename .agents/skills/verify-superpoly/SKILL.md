---
name: verify-superpoly
description: Protocol for exact symbolic verification, dual-path cross-checks, and incremental sector sweeps in SageCompendium.
---

# Skill: `verify-superpoly`

Use this skill whenever testing a mathematical conjecture, verifying an identity from the literature, or writing regression tests for `SageCompendium`.

## 1. Dual-Path Verification Checklist

Before trusting any computed coefficient, sign, or norm:
1. **Check the base case ($m = 0$)**: Confirm the identity reproduces the standard bosonic symmetric-function formula (Macdonald's book).
2. **Check fermionic degree $m = 1$ and $m = 2$**: Signs like $(-1)^{\binom{m}{2}}$ are invisible at $m = 0, 1$ and only trigger at $m \ge 2$! Always test at least $m = 2$ (and $m = 3$ when feasible).
3. **Cross-check two independent paths**:
   - Pieri expansion (`pieri.py`) vs. $\hat{\omega}$-duality or full-algebra product.
   - Monomial expansion vs. explicit variable expansion (`Superspace`) and CMS eigenoperator action (`Djack`, `DeltaJack`).
   - Parameter specialization ($q = t^\alpha, t \to 1$ from Macdonald to Jack; $q = t \to 0, \infty$ from Macdonald to super-Schurs).

## 2. Incremental Sector-Sweep Template

Never launch an unbounded $\mathbb{Q}(q, t)$ sweep at $n \ge 6$ without timing smaller sectors first:

```python
for n in range(1, 5):
    for m in range(0, min(n + 1, 3)):
        # Run exact check on sector (n, m) and print timing
        ...
```

## 3. Caching & Test Hygiene

- Use `sage_compendium.cache.SuperCache(tmp_path)` inside tests so tests never pollute repo-root `super_cache/`.
- Tag exhaustive multi-sector sweeps and full notebook executions with `@pytest.mark.slow`.
- Run `pytest -m "not slow" -v` for fast feedback (`< 5 s`), then `pytest -v && ruff check src tests` before finishing.
