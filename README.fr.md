# Multiplicité maximale des écritures redondantes en bases gaussiennes $-n + i$

**Auteur :** Yanis Bardes  
**Article :** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex)) · **Site interactif (FR/EN) :** [Page interactive en ligne](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) · **Preuve Lean 4 :** [`lean/RedundantPenney.lean`](lean/RedundantPenney.lean) · **English version:** [`README.md`](README.md)

## Le problème en 30 secondes

En base $2$, tout entier naturel possède une unique écriture avec les chiffres $\lbrace 0, 1 \rbrace$. Avec un chiffre redondant $\lbrace 0, 1, 2 \rbrace$ (Stern, 1858), les écritures se multiplient : sur les mots de longueur $k$, le maximum vaut le nombre de Fibonacci $F_{k+1} \sim \varphi^k$, tandis que $0$ n'a qu'une seule écriture (`00...0`).

Dans les entiers de Gauss $\mathbb{Z}[i]$, Penney (1965) puis Kátai et Szabó (1975) ont montré que tout élément admet une unique écriture en base $\beta_n = -n + i$ ($n \ge 1$, $N = n^2 + 1$) avec les chiffres canoniques $\lbrace 0, \dots, N - 1 \rbrace$.

Que se passe-t-il si l'on ajoute **un seul** chiffre redondant, avec $\mathcal{D} = \lbrace 0, \dots, N \rbrace$ ? Pour chaque longueur $k \ge 0$ et chaque $z \in \mathbb{Z}[i]$, posons

$$
g_k(z) := \left\lvert \lbrace (d_0, \dots, d_{k-1}) \in \mathcal{D}^k : \sum_{j=0}^{k-1} d_j (-n + i)^j = z \rbrace \right\rvert, \qquad M_n(k) := \max_{z \in \mathbb{Z}[i]} g_k(z).
$$

Prenons la base de Penney $n = 1$ ($\beta = -1 + i$, chiffres $\lbrace 0, 1, 2 \rbrace$). Comme $2 + 2\beta + \beta^2 = 0$, l'origine $z = 0$ possède aussitôt des écritures non triviales :
- Pour $k = 3$, $0$ a **$2$** écritures : `(0,0,0)` et `(2,2,1)`.
- Pour $k = 5$, une seconde boucle primitive `(2,0,1,1,1)` apparaît, donnant **$5$** écritures de $0$ : `(0,0,0,0,0)`, `(2,2,1,0,0)`, `(0,2,2,1,0)`, `(0,0,2,2,1)`, `(2,0,1,1,1)`.

**Théorème 1.1.** Pour tout $n \ge 1$, tout $k \ge 0$ et tout $z \in \mathbb{Z}[i]$, l'origine $z = 0$ est un maximiseur global ($g_k(z) \le g_k(0) = M_n(k)$), avec une transition de phase nette en $n = 1$ :
- **$n = 1$ (Penney $-1+i$) :** $M_1(k) = a_k$ compte les compositions de $k$ en parts $\lbrace 1, 3, 5 \rbrace$ (OEIS A060961 : `1, 1, 1, 2, 3, 5, 8, 12, 19, 30, ...`), de croissance $B^k$ où $B \approx 1{,}5701473$ est la racine réelle de $x^5 - x^4 - x^2 - 1 = 0$.
- **Tout $n \ge 2$ ($\beta_n = -n+i$) :** $M_n(k) = b_k$ compte les compositions de $k$ en parts $\lbrace 1, 3 \rbrace$ (OEIS A000930 : `1, 1, 1, 2, 3, 4, 6, 9, 13, 19, ...`), indépendamment de $n$, de croissance $\psi^k$ où $\psi \approx 1{,}4655712$ est le nombre super d'or ($x^3 - x^2 - 1 = 0$).

![Transition de phase entre base 2 réelle, Penney n=1 et tout n>=2](docs/figures/fig1_phase_transition.svg)

## Comparaison

| Système | Chiffres | Maximiseur global | Formule exacte $M(k)$ | Taux de croissance |
| :--- | :--- | :--- | :--- | :--- |
| Base $2$ réelle (Stern 1858) | $\lbrace 0, 1, 2 \rbrace$ | Bits alternés ($g_k(0)=1$) | Fibonacci $F_{k+1}$ | $\varphi \approx 1{,}61803$ |
| Penney $n = 1$ ($\beta = -1 + i$) | $\lbrace 0, 1, 2 \rbrace$ | $z = 0$ ($4$ maximiseurs universels) | Compositions en $\lbrace 1, 3, 5 \rbrace$ (A060961) | $B \approx 1{,}57015$ |
| Cas général $n \ge 2$ ($\beta_n = -n + i$) | $\lbrace 0, \dots, n^2+1 \rbrace$ | $z = 0$ ($2N((n-1)^2+1)$ maximiseurs) | Compositions en $\lbrace 1, 3 \rbrace$ (A000930) | $\psi \approx 1{,}46557$ |
| Les quatre bases $\pm n \pm i$ | $\lbrace 0, \dots, n^2+1 \rbrace$ | Décalé pour $+n \pm i$ | Même $M_n(k)$ | $B$ ou $\psi$ |

![Carte de chaleur des multiplicités sur le réseau gaussien pour n=1](docs/figures/fig2_gaussian_heatmap.svg)

## Idées de la démonstration

La preuve dans [`paper/main.tex`](paper/main.tex) est élémentaire, autonome et sans ordinateur.

1. **Monoïde libre des zéros et seuil $2n < N$ (Proposition 2.2).** Tout mot de somme $0$ se factorise de façon unique en blocs primitifs : `(0)` et `(N, 2n, 1)` pour tout $n \ge 1$. Après $d_0 = N$, le quotient $\gamma = n + i$ vérifie $\gamma \equiv 2n \pmod{\beta}$. Pour tout $n \ge 2$, on a $0 < 2n < N$, ce qui force $d_1 = 2n$. Seul $n = 1$ vérifie $2n = N$, ce qui ouvre la branche $d_1 = 0$ et produit le bloc supplémentaire `(2, 0, 1, 1, 1)` de longueur $5$.

![Trajectoires complexes des blocs primitifs de somme nulle](docs/figures/fig3_zero_blocks_paths.svg)

2. **Récurrence simultanée sur 6 motifs (Section 3).** Retirer le premier chiffre envoie un point vers un enfant ou une paire $\lbrace y, y + \gamma \rbrace$. Majorer $g_m(x)$ seul ne suffit pas à refermer la récurrence ; on majore donc simultanément des sommes de $g_m$ sur six constellations voisines (`{S, P, Q, A, B, F}` pour $n = 1$, `{S, P, Q, I, A, B}` uniformément pour tout $n \ge 2$). Chaque constellation se décompose en translatées de ces mêmes six motifs au rang $m - 1$.

3. **Maximiseurs universels et symétries de signes (Section 4).** Modifier les deux derniers chiffres et appliquer le complément $d_j \mapsto N - d_j$ fournit $2N((n-1)^2 + 1)$ maximiseurs universels ($4$ pour $n=1$, $20$ pour $n=2$, $100$ pour $n=3$), deux à deux distincts pour $k \ge 4$. La conjugaison complexe et le complément alterné sur les indices impairs montrent que les quatre bases $\pm n \pm i$ ont le même $M_n(k)$.

## Explorer et vérifier

- **Site interactif :** Ouvrir [Page interactive en ligne](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) directement dans un navigateur (bascules FR/EN et Clair/Sombre, sans serveur).
- **Preuve formelle Lean 4 ([`lean/RedundantPenney.lean`](lean/RedundantPenney.lean)) :** Pur Lean 4.36.0 (`Init` seul, zéro `sorry`, zéro `native_decide`). Prouve formellement le Théorème 1.1 (`penney_zero_eq_comp`, `penney_max_multiplicity`, `general_zero_eq_comp`, `general_max_multiplicity`) ainsi que les témoins algébriques finis d'irréductibilité et de Routh-Hurwitz. Les limites de croissance (Fekete) et la Section 4 (maximiseurs et symétries $\pm n \pm i$) sont démontrées sur papier.
- **Scripts Python :** Vérifient indépendamment toutes les tables de récurrence ($n=1$ et $2 \le n \le 40$) et les comptages exhaustifs pour petits $k$.

```bash
lean lean/RedundantPenney.lean
python scripts/verify_tables.py
```
