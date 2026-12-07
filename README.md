**English** | [Français](README.fr.md)

# One extra digit

**When numbers can be written in several ways, which one has the most spellings?**
For the points of the plane, the answer is always the center, and the number of spellings is a simple
tiling count.

**[See the interactive explanation](https://sinaayyy.github.io/redundant-gaussian-expansions/)**
&nbsp;·&nbsp; [Read the paper (PDF)](paper/main.pdf)

## The question

In base 2 with the digits 0 and 1, every number has exactly one spelling. Add the digit 2, and the number 4
has three: `100`, `020`, `012`. The same happens for the points of a grid, using the complex number −1 + i as
a base. So we ask: with words of a given length, **which point has the most spellings?**

## The answer: the center always wins

![Number of words of length 10 landing on each point](docs/img/heatmap.png)

*Each square is a point of the grid; darker means more spellings. The circled points hold the record
(47 spellings with 10 digits), and the center is always one of them.*

## Why: the spellings of the center are tilings

![The 8 spellings of the center with 6 digits, drawn as tilings](docs/img/zero_words.png)

*Every spelling of the center is a chain of the blocks `0`, `122` and `11102`. Counting them means counting
the ways to tile a strip.*

## The exception

![Record number of spellings by word length](docs/img/growth.png)

*All bases −n + i share the same two blocks. Only −1 + i has an extra block, and its record grows faster.*

## What we proved

* **The center wins**: for every length and every base −n + i, no point has more spellings than the center.
* **The record is a tiling count**: tiles of length 1, 3, 5 for the base −1 + i, and 1, 3 for all other bases.
* **Checked by computer**: the proof is short, and verified line by line in the proof assistant Lean.

As far as we know, this question had been answered for base 2 and a few other bases, but not for these complex
bases. It is a small, precise result: a clean answer to a natural question.

<details>
<summary><b>For mathematicians</b></summary>

Let β = −n + i, N = n² + 1, digits {0, …, N}, and g_k(z) the number of words of length k with value z.
Then max_z g_k(z) = g_k(0): the number of compositions of k into parts 1, 3, 5 for n = 1
(OEIS [A060961](https://oeis.org/A060961)) and into parts 1, 3 for every n ≥ 2
(OEIS [A000930](https://oeis.org/A000930)). The words of value 0 form a free monoid on explicit blocks.
The proof bounds sums of g_k over a few neighbouring points and shows that these bounds reproduce themselves
when the last digit is removed, with a finite table of cases independent of n.

**Files.** `paper/` (LaTeX and PDF), `lean/RedundantPenney.lean` (Lean 4.36.0, core library only, no `sorry`;
`lean lean/RedundantPenney.lean` runs in a few seconds), `scripts/verify_tables.py` (checks the case tables
and recomputes the records by brute force), `docs/` (the interactive page).

| Statement | Lean theorem |
|---|---|
| g_k(0) = a_k for β = −1 + i | `penney_zero_eq_comp` |
| g_k(z) ≤ g_k(0) for β = −1 + i | `penney_max_multiplicity` |
| g_k(0) = b_k for β = −n + i, n ≥ 2 | `general_zero_eq_comp` |
| g_k(z) ≤ g_k(0) for β = −n + i, n ≥ 2 | `general_max_multiplicity` |

</details>

Code: MIT (see `LICENSE`). Paper: © Yanis Bardes, 2026.
