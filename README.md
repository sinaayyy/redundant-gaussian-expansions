# Maximal Multiplicity of Fixed-Length Redundant Expansions in the Gaussian Bases $-n + i$

**Author:** Yanis Bardes  
**Paper:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex)) · **Interactive visual site (FR/EN):** [Live Interactive Page](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) · **Formal proof (Lean 4):** [`lean/RedundantPenney.lean`](lean/RedundantPenney.lean) · **Version française :** [`README.fr.md`](README.fr.md)

---

## 1. The Problem in 30 Seconds

In ordinary base $2$, every nonnegative integer has a **unique** representation with digits $\{0, 1\}$. Add **one redundant digit** — allowing $\{0, 1, 2\}$ (*hyperbinary* representations) — and numbers suddenly have multiple representations (Stern's diatomic sequence, 1858). On length-$k$ words, the maximum multiplicity is the Fibonacci number $F_{k+1} \sim \varphi^k$ ($\varphi \approx 1.61803$), while $0$ itself has only **$1$** representation (`00...0`).

Now move from $\mathbb{Z}$ to the **Gaussian integers** $\mathbb{Z}[i] = \{a + bi : a, b \in \mathbb{Z}\}$. By a theorem of Penney (1965) and Kátai–Szabó (1975), every Gaussian integer has a **unique** finite expansion in the complex base
$$\beta_n = -n + i \qquad (n \ge 1, \quad N = |\beta_n|^2 = n^2 + 1)$$
using the canonical digit set $\{0, 1, \dots, N - 1\}$.

**What happens when we add just one redundant digit, allowing $\mathcal{D} = \{0, 1, \dots, N\}$?**

Fix a word length $k \ge 0$, and for each $z \in \mathbb{Z}[i]$ count how many words $d_0 d_1 \cdots d_{k-1} \in \mathcal{D}^k$ evaluate to $z$:
$$g_k(z) \;:=\; \#\left\{(d_0, \dots, d_{k-1}) \in \{0, 1, \dots, N\}^k \;:\; \sum_{j=0}^{k-1} d_j (-n + i)^j = z\right\}, \qquad M_n(k) \;:=\; \max_{z \in \mathbb{Z}[i]} g_k(z).$$

### A Tiny Concrete Example ($n = 1$, Penney's Base $\beta = -1 + i$, Digits $\{0, 1, 2\}$)

Powers of $\beta = -1 + i$ spiral in the complex plane: $\beta^0 = 1,\; \beta^1 = -1+i,\; \beta^2 = -2i,\; \beta^3 = 2+2i,\; \beta^4 = -4$.  
Because $2 + 2\beta + \beta^2 = 0$, the origin $z = 0$ already has **nontrivial** representations!
- At **$k = 3$**, $0$ has **$2$** representations: `(0,0,0)` and `(2,2,1)`.
- At **$k = 5$**, a brand-new primitive loop `(2,0,1,1,1)` appears ($2 + 0\beta - 2i + (2+2i) - 4 = 0$), giving **$5$** representations of $0$:
  `(0,0,0,0,0)`, `(2,2,1,0,0)`, `(0,2,2,1,0)`, `(0,0,2,2,1)`, `(2,0,1,1,1)`.

**Main Theorem (Theorem 1.1):** For **every** $n \ge 1$, **every** length $k \ge 0$, and **every** Gaussian integer $z \in \mathbb{Z}[i]$, the origin $z = 0$ is a **global maximizer** ($g_k(z) \le g_k(0) = M_n(k)$), with a sharp **phase transition** between $n = 1$ and $n \ge 2$:
- **$n = 1$ (Penney $-1+i$, digits $\{0, 1, 2\}$):** $M_1(k) = a_k$ counts **compositions of $k$ into $\{1, 3, 5\}$** (OEIS A060961: `1, 1, 1, 2, 3, 5, 8, 12, 19, 30, 47, 74, 116, ...`), with growth rate $B \approx 1.5701473$ (real root of $x^5 - x^4 - x^2 - 1 = 0$).
- **All $n \ge 2$ ($\beta_n = -n+i$, digits $\{0, \dots, n^2+1\}$):** $M_n(k) = b_k$ counts **compositions of $k$ into $\{1, 3\}$** (OEIS A000930: `1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 28, 41, 60, ...`), **completely independent of $n \ge 2$**, with growth rate the **supergolden ratio** $\psi \approx 1.4655712$ (real root of $x^3 - x^2 - 1 = 0$).

Penney's base $n = 1$ is therefore the **unique exceptional member** of the entire family of Gaussian canonical number systems!

![Phase transition from real base 2 to Penney n=1 and general n>=2](docs/figures/fig1_phase_transition.svg)

---

## 2. What Is Genuinely New?

| System | Digit set | Where is the max? | Exact $M(k)$ | Growth rate | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Real base $2$** (Stern 1858, Reznick 1990) | $\{0, 1, 2\}$ | Alternating bits `101010...` ($g_k(0)=1$) | Fibonacci $F_{k+1}$ | $\varphi \approx 1.61803$ ($x^2 - x - 1$) | Classical |
| **Minimal-weight $w$-NAF** (Heuberger–Krenn 2013, Blažek–Pelantová–Svobodová 2024) | Signed / minimal weight | Weight-constrained | Optimal-weight counts | Depends on weight constraint | Prior art |
| **Penney $n = 1$ ($\beta = -1 + i$)** | $\{0, 1, 2\}$ (or $\{-1,0,1\}$ shifted) | **$z = 0$** (and $4$ universal maximizers) | $\{1, 3, 5\}$-compositions $a_k$ (**A060961**) | **$B \approx 1.57015$** ($x^5 - x^4 - x^2 - 1$) | **New** (Thm. 1.1) |
| **All $n \ge 2$ ($\beta_n = -n + i$)** | $\{0, 1, \dots, n^2+1\}$ | **$z = 0$** (and $2N((n-1)^2+1)$ maximizers) | $\{1, 3\}$-compositions $b_k$ (**A000930**) | **$\psi \approx 1.46557$** ($x^3 - x^2 - 1$) | **New** (Thm. 1.1) |
| **All 4 sign variants $\pm n \pm i$** | $\{0, 1, \dots, n^2+1\}$ | Shifted for $+n \pm i$ | **Identical $M_n(k)$** | Identical ($B$ or $\psi$) | **New** (Prop. 4.2) |

Equivalently, $M_n(k)$ is the **maximum cardinality of a residue class** among degree-$< k$ polynomials with coefficients in $\{0, \dots, N\}$ modulo $X^2 + 2nX + N$. For $n = 1$ with symmetric signed digits $\{-1, 0, 1\}$, $w = 0$ has multiplicity **$1$**, while the shifted target $w = -\sum_{j=0}^{k-1} \beta^j$ achieves the global maximum $a_k$.

![Gaussian lattice multiplicity heatmap for Penney base n=1](docs/figures/fig2_gaussian_heatmap.svg)

---

## 3. The New Ideas of the Proof

The entire proof in `paper/main.tex` is **elementary, self-contained, and computer-free**. It rests on three conceptual ideas:

1. **Free Monoid of Zero-Sums & the $2n < N$ Threshold (Proposition 2.2)**  
   Read least-to-most significant digit, every word summing to $0$ factors **uniquely** into primitive zero-sum blocks:
   - Always `(0)` (length $1$) and `(N, 2n, 1)` (length $3$, from $N + 2n\beta + \beta^2 = 0$).
   - Why does **only** $n = 1$ get a third block? After choosing $d_0 = N$, the remaining quotient is $-N/\beta = \gamma = n + i \equiv 2n \pmod{\beta}$. For every $n \ge 2$, we have $0 < 2n < N$, so $d_1 = 2n$ is **forced**. At $n = 1$ alone, $2n = 2 = N$, so $\gamma = 1+i$ is divisible by $\beta$, opening a second branch $d_1 = 0$ that closes in $5$ steps as the extra block `(2, 0, 1, 1, 1)`!

   ![Complex vector paths of primitive zero-sum blocks](docs/figures/fig3_zero_blocks_paths.svg)

2. **Unified 6-Pattern Simultaneous Induction (Section 3, Proposition 3.1)**  
   Why does $z = 0$ beat every other $z \in \mathbb{Z}[i]$? Stripping the least significant digit (Lemma 2.1) maps one point $x$ to either $1$ child (when $N \nmid s$) or $2$ children $y$ and $y + \gamma$ (when $N \mid s$). Bounding $g_m(x)$ alone is too weak to close an induction because $2$ children immediately create pairs $\{y, y + \gamma\}$. The key idea is to bound sums of $g_m$ over **six tiny neighbor constellations simultaneously** — `{S, P, Q, A, B, F}` for $n = 1$ (only $2$ residue classes mod $2$) and `{S, P, Q, I, A, B}` for $n \ge 2$ (only $6$ residue ranges, **uniformly for all $n \ge 2$**!). Under the transition rule, every constellation decomposes into translates of the same six constellations at level $m - 1$, closing the induction in a single table.

3. **Universal Maximizer Families & Sign Symmetries (Section 4)**  
   Because every zero word ends in a restricted pair of top digits $(d_{k-2}, d_{k-1})$, incrementing the top two digits injects all zero words into $N((n-1)^2 + 1)$ distinct targets; applying the digit-complement involution $d_j \mapsto N - d_j$ doubles this to **$2N((n-1)^2 + 1)$ universal maximizers** ($4$ for $n=1$, $20$ for $n=2$, $100$ for $n=3$), proved pairwise distinct for $k \ge 4$ (Proposition 4.1). Exhaustive checks suggest these are the *only* maximizers for all sufficiently large $k$ (Open Question 5.1). Finally, complex conjugation and alternating digit complement on odd positions prove that all four bases $\pm n \pm i$ have the exact same $M_n(k)$ (Proposition 4.2).

---

## 4. Explore & Verify Reproducibly

- **Interactive Visual Exploration:** Open [Live Interactive Page](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) directly in any web browser (no server or build step needed, FR/EN toggle) to explore the Gaussian lattice heatmap $g_k(z)$ and animate the complex zero-sum block paths.
- **Full Paper:** [`paper/main.pdf`](paper/main.pdf) (compiled from [`paper/main.tex`](paper/main.tex)).
- **Machine-Checked Lean 4 Proof (`lean/RedundantPenney.lean`):** Pure Lean 4.36.0 (`Init` only, no Mathlib, **zero `sorry`**, **zero `native_decide`**, standard axioms only).
  - *Formally verified in Lean 4:* `penney_zero_eq_comp`, `penney_max_multiplicity`, `general_zero_eq_comp`, `general_max_multiplicity` (full Theorem 1.1 for both $n=1$ and all $n \ge 2$, directly from word-count definitions via the 6-pattern induction), plus the finite algebraic irreducibility and Routh–Hurwitz witnesses for $x^5 - x^4 - x^2 - 1$.
  - *Proved on paper:* Fekete growth-rate limits and Section 4 (maximizer families & sign symmetries).
  ```bash
  lean lean/RedundantPenney.lean
  ```
- **Independent Python Verification:** Checks every cell of the Section 3 induction tables for $n = 1$ and $2 \le n \le 40$, plus exhaustive $M_n(k)$ and maximizer counts:
  ```bash
  python scripts/verify_tables.py
  ```
