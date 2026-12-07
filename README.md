# One extra digit: how many ways to write a point of the plane?

Paper, formal proof and verification script for

> **Maximal multiplicity of fixed-length redundant expansions in the Gaussian bases −n + i**
> Yanis Bardes, 2026. [PDF](paper/main.pdf)

**Interactive visual explanation (no math background needed):**
https://sinaayyy.github.io/redundant-gaussian-expansions/

## The idea in plain words

In base 2 with the digits 0 and 1, every number has exactly one spelling. Allow one digit too many
(0, 1 and 2) and some numbers get several spellings: 4 can be written `100`, `020` or `012`.

We ask the same question for the **points of the plane with integer coordinates**. They can be written with
digits too, using the complex number −1 + i as a base (Penney, 1965), or more generally −n + i. With one
digit too many, the same point gets several spellings, and we ask:

> **For words of a given length, which point has the most spellings, and how many?**

## The answer

![Number of words of length 10 landing on each point](docs/img/heatmap.png)

*Each square is a point of the plane; darker means more words of length 10 land on it. The circled points
hold the record (47 words). The orange one is the center 0.*

1. **The record is always held by the center 0**, whatever the length and whatever the base −n + i.
2. **The words that land on 0 are built from a few blocks**, glued in any order. So their number is the
   number of ways to tile a strip with these blocks.

   ![The 8 words of length 6 that land on 0, as tilings](docs/img/zero_words.png)

   *For the base −1 + i the blocks are `0`, `122` and `11102`, of lengths 1, 3 and 5.*

3. **One exception.** For every base −n + i with n ≥ 2 there are only two blocks, of lengths 1 and 3, so
   the record is the same for all of them. Penney's base −1 + i is the only exception, because of its extra
   block of length 5. Its record grows faster: by a factor of about 1.570 at each step, against 1.466 for all
   the other bases.

   ![Record number of spellings by word length](docs/img/growth.png)

## What is new

* **The exact answer.** Redundant spellings have been studied for a long time, mostly to find the shortest or
  lightest spelling. Counting all spellings of a given length and finding the record holder had been done for
  base 2 and a few other bases, but, as far as we know, not for the complex bases −n + i.
* **A simple reason**: the record sits at 0, and the words of value 0 are tilings by a few blocks.
* **An explained exception**: Penney's base −1 + i.
* **A short proof, checked by computer**: the two main theorems are verified in the proof assistant Lean.

It is a small, precise result, not a new theory.

## For mathematicians

Let β = −n + i, N = n² + 1, digits {0, …, N}, and let g_k(z) be the number of words of length k with value z.
Then max_z g_k(z) = g_k(0), equal to the number of compositions of k into parts 1, 3, 5 for n = 1
(OEIS [A060961](https://oeis.org/A060961)) and into parts 1, 3 for every n ≥ 2
(OEIS [A000930](https://oeis.org/A000930)). The proof bounds sums of g_k over a few neighbouring points
and shows that these bounds reproduce themselves when the last digit is removed, with a finite table of
cases that does not depend on n.

## Contents

| Path | What it is |
|---|---|
| `paper/main.tex`, `paper/main.pdf` | the paper |
| `lean/RedundantPenney.lean` | Lean 4 proof of the two main theorems |
| `scripts/verify_tables.py` | checks the case tables of the proof and recomputes the records by brute force |
| `docs/` | the interactive explanation (GitHub Pages) and the figures of this page |

## Checking the results

**Formal proof.** Lean 4.36.0, core library only (no Mathlib), no `sorry`, only the standard axioms.
`lean lean/RedundantPenney.lean` compiles in a few seconds and prints the axioms used by each theorem.
The formal proof follows the paper (Section 3) for every n ≥ 1.

| Statement | Lean theorem |
|---|---|
| g_k(0) = a_k for β = −1 + i | `penney_zero_eq_comp` |
| g_k(z) ≤ g_k(0) for β = −1 + i | `penney_max_multiplicity` |
| g_k(0) = b_k for β = −n + i, n ≥ 2 | `general_zero_eq_comp` |
| g_k(z) ≤ g_k(0) for β = −n + i, n ≥ 2 | `general_max_multiplicity` |

**Script.** Python 3 with NumPy: `python scripts/verify_tables.py`.

## License

Code (`lean/`, `scripts/`, `docs/`): MIT, see `LICENSE`. Paper: © Yanis Bardes.
