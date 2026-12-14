# Zero has the most representations: fixed-length expansions with one extra digit in the bases $-n + i$

**Author:** Yanis Bardes  
**Preprint (Zenodo):** [doi:10.5281/zenodo.25186964](https://doi.org/10.5281/zenodo.25186964) · **Paper:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex)) · **Short page (FR/EN):** [sinaayyy.github.io/redundant-gaussian-expansions](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) · **Lean 4 proofs:** [`lean/RedundantPenney.lean`](lean/RedundantPenney.lean), [`lean/QuadraticBases.lean`](lean/QuadraticBases.lean) · **Version française :** [`README.fr.md`](README.fr.md)

## The question

A **Gaussian integer** is a number $a + bi$ with $a$ and $b$ integers. For every $n \ge 1$, each Gaussian integer is written in exactly one way in base $\beta = -n + i$ with the digits $0, \dots, n^2$ (Penney 1965 for $n = 1$, Kátai and Szabó 1975).

We allow **one more digit**, $N = n^2 + 1$. A **representation** of length $k$ of a number $z$ is a string of $k$ digits $d_0 d_1 \cdots d_{k-1}$ (least significant digit first) with $d_0 + d_1\beta + \dots + d_{k-1}\beta^{k-1} = z$. A number can now have several representations of the same length: for $n = 1$, the digit strings `000` and `221` are both representations of $0$, because $2 + 2\beta + \beta^2 = 0$.

**Which Gaussian integer has the most representations of length $k$?**

## The answer

**Theorem 1.2.** For every $n \ge 1$ and every $k \ge 0$, no Gaussian integer has more representations of length $k$ than $0$. The number of representations of length $k$ of $0$ is the number of ways to write $k$ as an ordered sum of

- 1s, 3s and 5s if $n = 1$ (this number is called $a_k$, OEIS A060961);
- 1s and 3s if $n \ge 2$ (this number is called $b_k$, OEIS A000930); it is the same for every $n \ge 2$.

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $n = 1$ | 1 | 1 | 1 | 2 | 3 | 5 | 8 | 12 | 19 | 30 | 47 | 74 | 116 |
| $n \ge 2$ | 1 | 1 | 1 | 2 | 3 | 4 | 6 | 9 | 13 | 19 | 28 | 41 | 60 |

![Number of representations of length 5 of each Gaussian integer, base -1+i](docs/figures/map_k5.svg)

Base $-1 + i$, digits $0, 1, 2$, length $5$. Each cell is a Gaussian integer and the number in it counts its representations of length 5. The outlined cell is $0$: it has 5 representations, and no cell has more (5 others have as many).

![The representations of length 5 of 0, split into blocks](docs/figures/zero_representations_k5.svg)

Every representation of $0$ splits in exactly one way into blocks: `0`, `221`, `20111` for $n = 1$; `0` and the three digits $N$, $2n$, $1$ for $n \ge 2$. This gives the count.

## The proof in three lines

1. Removing the first digit of a digit string goes from length $k$ to length $k - 1$: the count of a number becomes the count of another number, or the sum of two counts when the number is a multiple of $\beta$ (Lemma 2.1).
2. So a bound for a single number cannot be proved by induction. Instead we bound the sum of the counts over six small groups of neighbouring numbers, which reduce to one another: 12 cases for $n = 1$, and 36 cases that serve for every $n \ge 2$ (Section 3).
3. The proof uses no computer. Theorem 1.2 is also checked in Lean 4, and a script rechecks the tables.

## Also in the paper

- **Corollary 4.1.** $B^{k-4} \le a_k \le B^k$ and $\psi^{k-2} \le b_k \le \psi^k$, where $B \approx 1.5701$ is the positive root of $x^5 = x^4 + x^2 + 1$ and $\psi \approx 1.4656$ the positive root of $x^3 = x^2 + 1$.
- **Proposition 4.2.** Other numbers have as many representations as $0$, for instance $\beta^{k-1}$.
- **Theorem 5.1 (other quadratic bases).** The same proof works for every base $\beta$ that is a non-integer root of $x^2 + tx + N$, with integers $2 \le t \le N$ and the digits $0, \dots, N$: no number $u + v\beta$ ($u$, $v$ integers) has more representations of length $k$ than $0$, which has $b_k$ of them if $t < N$ and $a_k$ if $t = N$. The bases $-n + i$ are the case $t = 2n$, $N = n^2 + 1$, and $n = 1$ is the only case with $t = N$.
- **Proposition 5.2.** The bases $-n - i$, $n + i$ and $n - i$ have the same maximum as $-n + i$.

## Checked by machine

- **Lean 4** ([`lean/RedundantPenney.lean`](lean/RedundantPenney.lean)): Lean 4.36.0, core library only, no `sorry`, no `native_decide`. It proves Theorem 1.2, for the bases $-n + i$ only. In this file $a_k$ and $b_k$ are defined by their recurrences; the splitting into blocks is not formalized, only the resulting count. 
- **Lean 4, all bases** ([`lean/QuadraticBases.lean`](lean/QuadraticBases.lean)): same rules. It proves Theorem 5.1 for all $2 \le t \le N$ (`quadratic_zero_count`, `quadratic_max_multiplicity`), the splitting into blocks and its uniqueness (`zero_words_are_block_words`, `block_splitting_unique`), Proposition 5.2 (`neg_quadratic_max`, `gaussian_four_bases`), the counterexample for $t = 1$ (`counterexample_t1`), and Theorem 1.2 again on true Gaussian integers (`gaussian_zero_count`, `gaussian_max_multiplicity`). The growth bounds of Corollary 4.1 are proved with any rational number in place of $B$ or $\psi$ (`aSeq_upper`, `aSeq_lower`, `bSeq_upper`, `bSeq_lower`). Proposition 4.2 is not formalized.

| Statement | Lean theorem |
| :--- | :--- |
| $0$ has $a_k$ representations of length $k$, $n = 1$ | `penney_zero_eq_comp` |
| no number has more representations than $0$, $n = 1$ | `penney_max_multiplicity` |
| $0$ has $b_k$ representations of length $k$, $n \ge 2$ | `general_zero_eq_comp` |
| no number has more representations than $0$, $n \ge 2$ | `general_max_multiplicity` |

- **Python** ([`scripts/verify_tables.py`](scripts/verify_tables.py), requires `numpy`): checks the two tables of Section 3 cell by cell ($n = 1$ and $2 \le n \le 40$), and recomputes the maximum and all the numbers that tie with $0$ by exhaustive enumeration ($n = 1$: $k \le 18$; $n = 2$: $k \le 10$; $n = 3$: $k \le 7$).

```bash
lean lean/RedundantPenney.lean     # about 10 s, Lean 4.36.0
lean lean/QuadraticBases.lean      # about 20 s
python scripts/verify_tables.py   # requires numpy
```

Observed by this computation, not proved: for $n = 1$ and $9 \le k \le 18$, and for $n = 2$ and $8 \le k \le 10$, the numbers of Proposition 4.2 are the only ones that tie with $0$. We do not know whether this holds for all large $k$.
