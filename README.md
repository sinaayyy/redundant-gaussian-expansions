# Redundant expansions in the Gaussian bases −n + i

Paper, formal proof and verification script for

> **Maximal multiplicity of fixed-length redundant expansions in the Gaussian bases −n + i**
> Yanis Bardes, 2026. [PDF](paper/main.pdf)

**Visual explanation (no math background needed):** https://sinaayyy.github.io/redundant-gaussian-expansions/

## The result in a few lines

Every Gaussian integer has a unique finite expansion in base β = −n + i with digits 0, 1, …, n².
Add one redundant digit, n² + 1, and let g_k(z) be the number of digit words of length k whose value is z.

* The maximum of g_k over all Gaussian integers is always attained at **z = 0**.
* For Penney's base −1 + i it equals the number of compositions of k into parts 1, 3, 5
  (OEIS [A060961](https://oeis.org/A060961)): 1, 1, 1, 2, 3, 5, 8, 12, 19, 30, 47, …
* For every n ≥ 2 it equals, independently of n, the number of compositions of k into parts 1, 3
  (OEIS [A000930](https://oeis.org/A000930)): 1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 28, …

The words of value 0 are exactly the concatenations of a few fixed blocks (0, 221, 20111 for n = 1;
0 and the block (n²+1, 2n, 1) for n ≥ 2). The proof is a short induction on sums of g_k over a few
neighbouring points.

## Contents

| Path | What it is |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | the paper |
| `lean/RedundantPenney.lean` | Lean 4 proof of the two main theorems |
| `scripts/verify_tables.py` | checks the case tables of the proof and recomputes the maxima by brute force |
| `docs/index.html` | the visual explanation (served by GitHub Pages) |

## Checking the results

**Formal proof.** Lean 4.36.0, core library only (no Mathlib), no `sorry`, only the standard axioms.

```
lean lean/RedundantPenney.lean
```

It compiles in a few seconds and prints the axioms used by each main theorem. The formal proof follows
the paper (Section 3) for every n ≥ 1.

| Statement | Lean theorem |
|---|---|
| g_k(0) = a_k for β = −1 + i | `penney_zero_eq_comp` |
| g_k(z) ≤ g_k(0) for β = −1 + i | `penney_max_multiplicity` |
| g_k(0) = b_k for β = −n + i, n ≥ 2 | `general_zero_eq_comp` |
| g_k(z) ≤ g_k(0) for β = −n + i, n ≥ 2 | `general_max_multiplicity` |

**Script.** Python 3 with NumPy.

```
python scripts/verify_tables.py
```

## License

Code (`lean/`, `scripts/`, `docs/`): MIT, see `LICENSE`. Paper: © Yanis Bardes.
