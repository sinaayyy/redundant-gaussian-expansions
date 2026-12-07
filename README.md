# Maximal Multiplicity of Fixed-Length Redundant Expansions in the Gaussian Bases $-n + i$

**Author:** Yanis Bardes  
**Paper:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex)) · **Interactive site (FR/EN):** [Live Interactive Page](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) · **Lean 4 proof:** [`lean/RedundantPenney.lean`](lean/RedundantPenney.lean) · **Version française :** [`README.fr.md`](README.fr.md)

## The Problem in 30 Seconds

In base $2$, every nonnegative integer has a unique expansion with digits $\lbrace 0, 1 \rbrace$. Adding one redundant digit $\lbrace 0, 1, 2 \rbrace$ (Stern, 1858) gives multiple expansions: on length-$k$ words, the maximum multiplicity is the Fibonacci number $F_{k+1} \sim \varphi^k$, while $0$ has only one expansion (`00...0`).

In the Gaussian integers $\mathbb{Z}[i]$, Penney (1965) and Kátai and Szabó (1975) showed that every element has a unique expansion in base $\beta_n = -n + i$ ($n \ge 1$, $N = n^2 + 1$) with canonical digits $\lbrace 0, \dots, N - 1 \rbrace$.

What happens when we add **one** redundant digit, allowing $\mathcal{D} = \lbrace 0, \dots, N \rbrace$? For each length $k \ge 0$ and $z \in \mathbb{Z}[i]$, let

$$
g_k(z) := \left\lvert \lbrace (d_0, \dots, d_{k-1}) \in \mathcal{D}^k : \sum_{j=0}^{k-1} d_j (-n + i)^j = z \rbrace \right\rvert, \qquad M_n(k) := \max_{z \in \mathbb{Z}[i]} g_k(z).
$$

Take Penney's base $n = 1$ ($\beta = -1 + i$, digits $\lbrace 0, 1, 2 \rbrace$). Because $2 + 2\beta + \beta^2 = 0$, the origin $z = 0$ immediately gains nontrivial words:
- At $k = 3$, $0$ has **$2$** representations: `(0,0,0)` and `(2,2,1)`.
- At $k = 5$, a second primitive loop `(2,0,1,1,1)` appears, giving **$5$** representations of $0$: `(0,0,0,0,0)`, `(2,2,1,0,0)`, `(0,2,2,1,0)`, `(0,0,2,2,1)`, `(2,0,1,1,1)`.

**Theorem 1.1.** For every $n \ge 1$, $k \ge 0$, and $z \in \mathbb{Z}[i]$, the origin $z = 0$ is a global maximizer ($g_k(z) \le g_k(0) = M_n(k)$), with a sharp phase transition at $n = 1$:
- **$n = 1$ (Penney $-1+i$):** $M_1(k) = a_k$ counts compositions of $k$ into $\lbrace 1, 3, 5 \rbrace$ (OEIS A060961: `1, 1, 1, 2, 3, 5, 8, 12, 19, 30, ...`), growing as $B^k$ where $B \approx 1.5701473$ is the real root of $x^5 - x^4 - x^2 - 1 = 0$.
- **All $n \ge 2$ ($\beta_n = -n+i$):** $M_n(k) = b_k$ counts compositions of $k$ into $\lbrace 1, 3 \rbrace$ (OEIS A000930: `1, 1, 1, 2, 3, 4, 6, 9, 13, 19, ...`), independent of $n$, growing as $\psi^k$ where $\psi \approx 1.4655712$ is the supergolden ratio ($x^3 - x^2 - 1 = 0$).

![Phase transition from real base 2 to Penney n=1 and general n>=2](docs/figures/fig1_phase_transition.svg)

## Comparison

| System | Digits | Global maximizer | Exact $M(k)$ | Growth rate |
| :--- | :--- | :--- | :--- | :--- |
| Real base $2$ (Stern 1858) | $\lbrace 0, 1, 2 \rbrace$ | Alternating bits ($g_k(0)=1$) | Fibonacci $F_{k+1}$ | $\varphi \approx 1.61803$ |
| Penney $n = 1$ ($\beta = -1 + i$) | $\lbrace 0, 1, 2 \rbrace$ | $z = 0$ ($4$ universal maximizers) | $\lbrace 1, 3, 5 \rbrace$-compositions (A060961) | $B \approx 1.57015$ |
| General $n \ge 2$ ($\beta_n = -n + i$) | $\lbrace 0, \dots, n^2+1 \rbrace$ | $z = 0$ ($2N((n-1)^2+1)$ maximizers) | $\lbrace 1, 3 \rbrace$-compositions (A000930) | $\psi \approx 1.46557$ |
| All four bases $\pm n \pm i$ | $\lbrace 0, \dots, n^2+1 \rbrace$ | Shifted for $+n \pm i$ | Identical $M_n(k)$ | $B$ or $\psi$ |

![Gaussian lattice multiplicity heatmap for Penney base n=1](docs/figures/fig2_gaussian_heatmap.svg)

## Proof Ideas

The proof in [`paper/main.tex`](paper/main.tex) is elementary, self-contained, and computer-free.

1. **Free monoid of zero-sums and the $2n < N$ threshold (Proposition 2.2).** Every word summing to $0$ factors uniquely into primitive blocks: `(0)` and `(N, 2n, 1)` for all $n \ge 1$. After $d_0 = N$, the quotient $\gamma = n + i$ satisfies $\gamma \equiv 2n \pmod{\beta}$. For every $n \ge 2$, we have $0 < 2n < N$, which forces $d_1 = 2n$. Only at $n = 1$ does $2n = N$ allow the extra branch $d_1 = 0$, closing in $5$ steps as `(2, 0, 1, 1, 1)`.

![Complex vector paths of primitive zero-sum blocks](docs/figures/fig3_zero_blocks_paths.svg)

2. **Unified 6-pattern simultaneous induction (Section 3).** Stripping the least significant digit maps a point to either one child or a pair $\lbrace y, y + \gamma \rbrace$. Bounding $g_m(x)$ alone cannot close an induction, so we bound sums of $g_m$ over six neighbor constellations simultaneously (`{S, P, Q, A, B, F}` for $n = 1$, `{S, P, Q, I, A, B}` uniformly for all $n \ge 2$). Each constellation maps into translates of the same six at length $m - 1$.

3. **Universal maximizers and sign symmetries (Section 4).** Modifying the top two digits and applying digit complement $d_j \mapsto N - d_j$ yields $2N((n-1)^2 + 1)$ universal maximizers ($4$ for $n=1$, $20$ for $n=2$, $100$ for $n=3$), pairwise distinct for $k \ge 4$. Complex conjugation and alternating complement on odd positions show that all four bases $\pm n \pm i$ share the same $M_n(k)$.

## Explore and Verify

- **Interactive visual explorer:** Open [Live Interactive Page](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) directly in a browser (FR/EN and Light/Dark toggles, no server required).
- **Lean 4 formalization ([`lean/RedundantPenney.lean`](lean/RedundantPenney.lean)):** Pure Lean 4.36.0 (`Init` only, zero `sorry`, zero `native_decide`). Formally proves Theorem 1.1 (`penney_zero_eq_comp`, `penney_max_multiplicity`, `general_zero_eq_comp`, `general_max_multiplicity`) plus finite algebraic irreducibility and Routh-Hurwitz witnesses. Fekete growth-rate limits and Section 4 (maximizers and $\pm n \pm i$ symmetries) are proved on paper.
- **Python verification scripts:** Independently check all induction tables ($n=1$ and $2 \le n \le 40$) and small-$k$ exhaustive counts.

```bash
lean lean/RedundantPenney.lean
python scripts/verify_tables.py
```
