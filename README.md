# Zero Has the Most Representations: Fixed-Length Expansions with One Extra Digit in the Bases $-n + i$

**Author:** Yanis Bardes  
**Paper:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex)) · **Interactive site (FR/EN):** [Live Interactive Page](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) · **Lean 4 proof:** [`lean/RedundantPenney.lean`](lean/RedundantPenney.lean) · **Version française :** [`README.fr.md`](README.fr.md)

## The Problem in 30 Seconds

A **Gaussian integer** is a complex number $a + bi$ with $a$ and $b$ integers. Penney (1965) and Kátai and Szabó (1975) showed that, for every $n \ge 1$, each Gaussian integer can be written in exactly one way as a finite sum $\sum_j d_j \beta^j$ of powers of $\beta = -n + i$ with digits $d_j \in \lbrace 0, \dots, N - 1 \rbrace$, where $N = n^2 + 1$.

We allow **one more digit**, $N$, so the digits are $\mathcal{D} = \lbrace 0, \dots, N \rbrace$. A **word** of length $k$ is a string of $k$ digits $d_0 d_1 \cdots d_{k-1}$ (least significant digit first), and its value is $\sum_j d_j \beta^j$. For each $z$ we count the words of length $k$ with value $z$:

$$
g_k(z) := \left\lvert \lbrace (d_0, \dots, d_{k-1}) \in \mathcal{D}^k : \sum_{j=0}^{k-1} d_j (-n + i)^j = z \rbrace \right\rvert, \qquad M_n(k) := \max_{z \in \mathbb{Z}[i]} g_k(z).
$$

Example, $n = 1$ ($\beta = -1 + i$, digits $\lbrace 0, 1, 2 \rbrace$). Because $2 + 2\beta + \beta^2 = 0$, the number $0$ has several words:
- At $k = 3$, $0$ has **$2$** words: `000` and `221`.
- At $k = 5$, a second block `20111` appears, and $0$ has **$5$** words: `00000`, `22100`, `02210`, `00221`, `20111`.

**Theorem 1.1.** For every $n \ge 1$, every $k \ge 0$ and every Gaussian integer $z$, no $z$ has more words than $0$: $g_k(z) \le g_k(0) = M_n(k)$. Moreover:
- **$n = 1$ (Penney's base $-1+i$):** $M_1(k) = a_k$, the number of ways to write $k$ as an ordered sum of 1s, 3s and 5s (OEIS A060961: `1, 1, 1, 2, 3, 5, 8, 12, 19, 30, ...`).
- **Every $n \ge 2$:** $M_n(k) = b_k$, the number of ways to write $k$ as an ordered sum of 1s and 3s (OEIS A000930: `1, 1, 1, 2, 3, 4, 6, 9, 13, 19, ...`), the same for every $n \ge 2$. So $n = 1$ is the only exception.

**Corollary 4.1 (growth).** $M_1(k)^{1/k} \to B \approx 1.5701$, the real root of $x^5 - x^4 - x^2 - 1$, and $M_n(k)^{1/k} \to \psi \approx 1.4656$, the real root of $x^3 - x^2 - 1$, for every $n \ge 2$.

![Maximum count in base 2, for n = 1 and for n >= 2](docs/figures/fig1_phase_transition.svg)

## Comparison

| System | Digits | Where the maximum is | Exact maximum $M(k)$ | Growth rate |
| :--- | :--- | :--- | :--- | :--- |
| Base $2$ (Stern 1858) | $\lbrace 0, 1, 2 \rbrace$ | not at $0$ ($g_k(0) = 1$) | Fibonacci number | $\varphi \approx 1.6180$ |
| $n = 1$ ($\beta = -1 + i$) | $\lbrace 0, 1, 2 \rbrace$ | at $0$, and at points that tie with $0$ | ordered sums of 1s, 3s and 5s (A060961) | $B \approx 1.5701$ |
| Every $n \ge 2$ ($\beta = -n + i$) | $\lbrace 0, \dots, n^2+1 \rbrace$ | at $0$, and at points that tie with $0$ | ordered sums of 1s and 3s (A000930) | $\psi \approx 1.4656$ |
| The four bases $\pm n \pm i$ | $\lbrace 0, \dots, n^2+1 \rbrace$ | | same $M_n(k)$ (Proposition 4.3) | $B$ or $\psi$ |

![Number of words of each value for n = 1](docs/figures/fig2_gaussian_heatmap.svg)

## Proof Ideas

The proof in [`paper/main.tex`](paper/main.tex) is elementary, self-contained and uses no computer.

1. **Words of value $0$ (Proposition 2.2).** Every word of value $0$ splits in exactly one way into **blocks**: `0` and `(N, 2n, 1)` for every $n$, plus `20111` for $n = 1$. After a first digit $N$, the remaining value is $\gamma = n + i$, which leaves the remainder $2n$ on division by $\beta$. For $n \ge 2$ we have $0 < 2n < N$, so the next digit must be $2n$. Only for $n = 1$ does $2n = N$ allow a second choice, $0$, which gives the block `20111` of length $5$.

![The blocks of value 0 drawn as closed paths in the plane](docs/figures/fig3_zero_blocks_paths.svg)

2. **Induction on six small groups of neighbouring points (Section 3).** Removing the first (least significant) digit sends a point to one or two points at length $m - 1$ (Lemma 2.1). A bound on $g_m(x)$ alone cannot be proved this way, so we bound the sum of $g_m$ over six small groups of neighbouring points at once (`S, P, Q, A, B, F` for $n = 1$; `S, P, Q, I, A, B` for every $n \ge 2$). The cases form a table of 12 cases for $n = 1$ and a single table of 36 cases for all $n \ge 2$.

3. **Points that tie with $0$, and the other bases (Section 4).** Raising the two most significant digits, and replacing each digit $d$ by $N - d$, gives $2N((n-1)^2 + 1)$ points that tie with $0$ ($4$ for $n = 1$, $20$ for $n = 2$, $100$ for $n = 3$), all distinct for $k \ge 4$ (Proposition 4.2). Complex conjugation, and replacing $d$ by $N - d$ in odd positions, show that the four bases $\pm n \pm i$ have the same $M_n(k)$ (Proposition 4.3).

## Observation by computation (not a theorem)

What follows is only observed by exhaustive computation with `scripts/verify_tables.py`. It is **not proved** and is not stated in the paper. The script lists all the points that tie with $0$ for $n = 1$ up to $k = 18$, for $n = 2$ up to $k = 10$ and for $n = 3$ up to $k = 7$:
- for $n = 1$, the four points of Proposition 4.2 are exactly the points that tie with $0$ for every $9 \le k \le 18$; for $k \in \lbrace 2, 5, 6, 7, 8 \rbrace$ there are other points that tie with $0$;
- for $n = 2$, the $20$ points of Proposition 4.2 are exactly the points that tie with $0$ for $8 \le k \le 10$;
- for $n = 3$, there are other points that tie with $0$ for $k = 5, 6, 7$, where the computation stops.

We do not know whether, for large $k$, the points of Proposition 4.2 are all the points that tie with $0$.

## Explore and Verify

- **Interactive visual explorer:** Open [Live Interactive Page](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) directly in a browser (FR/EN and Light/Dark toggles, no server required).
- **Lean 4 formalization ([`lean/RedundantPenney.lean`](lean/RedundantPenney.lean)):** Lean 4.36.0, core library only (`Init`), no `sorry`, no `native_decide`. It proves Theorem 1.1:

  | Statement | Lean theorem |
  | :--- | :--- |
  | $g_k(0) = a_k$ for $n = 1$ | `penney_zero_eq_comp` |
  | $g_k(z) \le g_k(0)$ for $n = 1$ | `penney_max_multiplicity` |
  | $g_k(0) = b_k$ for $n \ge 2$ | `general_zero_eq_comp` |
  | $g_k(z) \le g_k(0)$ for $n \ge 2$ | `general_max_multiplicity` |

  In the Lean file $a_k$ and $b_k$ are defined by their recurrences; the description of the words of value $0$ by blocks (Proposition 2.2) is not formalized, only the resulting count. The growth rates (Corollary 4.1) and the rest of Section 4 are proved on paper only.
- **Python script ([`scripts/verify_tables.py`](scripts/verify_tables.py), requires `numpy`):** checks the two induction tables of Section 3 cell by cell ($n = 1$ and every $2 \le n \le 40$), and recomputes $M_n(k)$ and all the points that tie with $0$ by exhaustive enumeration for the lengths listed above.

```bash
lean lean/RedundantPenney.lean
python scripts/verify_tables.py   # requires numpy
```
