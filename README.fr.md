# Multiplicité maximale des écritures redondantes en bases gaussiennes $-n + i$

**Auteur :** Yanis Bardes  
**Article :** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex)) · **Site interactif (FR/EN) :** [Page interactive en ligne](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) · **Preuve formelle (Lean 4) :** [`lean/RedundantPenney.lean`](lean/RedundantPenney.lean) · **English version:** [`README.md`](README.md)

---

## 1. Le problème en 30 secondes

En base $2$ usuelle, tout entier naturel possède une **unique** écriture avec les chiffres $\{0, 1\}$. Ajoutez **un seul chiffre redondant** — les chiffres $\{0, 1, 2\}$ (*écritures hyperbinaires*, suite diatomique de Stern, 1858) — et les entiers admettent soudain de nombreuses écritures : sur les mots de longueur $k$, le maximum vaut le nombre de Fibonacci $F_{k+1} \sim \varphi^k$ ($\varphi \approx 1{,}61803$), tandis que $0$ lui-même n'a qu'**une seule** écriture (`00...0`).

Passons maintenant de $\mathbb{Z}$ aux **entiers de Gauss** $\mathbb{Z}[i] = \{a + bi : a, b \in \mathbb{Z}\}$. Par un théorème classique de Penney (1965) et Kátai–Szabó (1975), tout entier de Gauss possède une **unique** écriture finie dans la base complexe
$$\beta_n = -n + i \qquad (n \ge 1, \quad N = |\beta_n|^2 = n^2 + 1)$$
avec les chiffres canoniques $\{0, 1, \dots, N - 1\}$.

**Que se passe-t-il si l'on ajoute un unique chiffre redondant, en autorisant $\mathcal{D} = \{0, 1, \dots, N\}$ ?**

Fixons une longueur $k \ge 0$, et comptons pour chaque $z \in \mathbb{Z}[i]$ le nombre de mots $d_0 d_1 \cdots d_{k-1} \in \mathcal{D}^k$ de valeur $z$ :
$$g_k(z) \;:=\; \#\left\{(d_0, \dots, d_{k-1}) \in \{0, 1, \dots, N\}^k \;:\; \sum_{j=0}^{k-1} d_j (-n + i)^j = z\right\}, \qquad M_n(k) \;:=\; \max_{z \in \mathbb{Z}[i]} g_k(z).$$

### Un tout petit exemple concret ($n = 1$, base de Penney $\beta = -1 + i$, chiffres $\{0, 1, 2\}$)

Les puissances de $\beta = -1 + i$ spiralent dans le plan complexe : $\beta^0 = 1,\; \beta^1 = -1+i,\; \beta^2 = -2i,\; \beta^3 = 2+2i,\; \beta^4 = -4$.  
Comme $2 + 2\beta + \beta^2 = 0$, l'origine $z = 0$ possède déjà des écritures **non triviales** !
- Pour **$k = 3$**, $0$ a **$2$** écritures : `(0,0,0)` et `(2,2,1)`.
- Pour **$k = 5$**, une boucle primitive supplémentaire `(2,0,1,1,1)` apparaît ($2 + 0\beta - 2i + (2+2i) - 4 = 0$), donnant **$5$** écritures de $0$ :
  `(0,0,0,0,0)`, `(2,2,1,0,0)`, `(0,2,2,1,0)`, `(0,0,2,2,1)`, `(2,0,1,1,1)`.

**Théorème principal (Théorème 1.1) :** Pour **tout** $n \ge 1$, **toute** longueur $k \ge 0$ et **tout** entier de Gauss $z \in \mathbb{Z}[i]$, l'origine $z = 0$ est un **maximiseur global** ($g_k(z) \le g_k(0) = M_n(k)$), avec une **transition de phase** nette entre $n = 1$ et $n \ge 2$ :
- **$n = 1$ (Penney $-1+i$, chiffres $\{0, 1, 2\}$) :** $M_1(k) = a_k$ compte les **compositions de $k$ en parts $\{1, 3, 5\}$** (OEIS A060961 : `1, 1, 1, 2, 3, 5, 8, 12, 19, 30, 47, 74, 116, ...`), de taux de croissance $B \approx 1{,}5701473$ (racine réelle de $x^5 - x^4 - x^2 - 1 = 0$).
- **Tout $n \ge 2$ ($\beta_n = -n+i$, chiffres $\{0, \dots, n^2+1\}$) :** $M_n(k) = b_k$ compte les **compositions de $k$ en parts $\{1, 3\}$** (OEIS A000930 : `1, 1, 1, 2, 3, 4, 6, 9, 13, 19, 28, 41, 60, ...`), **indépendamment de $n \ge 2$**, de taux de croissance le **nombre super d'or** $\psi \approx 1{,}4655712$ (racine réelle de $x^3 - x^2 - 1 = 0$).

La base de Penney $n = 1$ est donc l'**unique exception** parmi toute la famille des systèmes canoniques gaussiens !

![Transition de phase : base 2 réelle vs Penney n=1 vs tout n>=2](docs/figures/fig1_phase_transition.svg)

---

## 2. Ce qui est vraiment nouveau

| Système | Chiffres | Où est le maximum ? | Formule exacte $M(k)$ | Taux de croissance | Statut |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Base $2$ réelle** (Stern 1858, Reznick 1990) | $\{0, 1, 2\}$ | Bits alternés `101010...` ($g_k(0)=1$) | Fibonacci $F_{k+1}$ | $\varphi \approx 1{,}61803$ ($x^2 - x - 1$) | Classique |
| **Écritures optimales $w$-NAF** (Heuberger–Krenn 2013, Blažek–Pelantová–Svobodová 2024) | Signés / poids minimal | Contrainte de poids minimal | Multiplicités optimales | Dépend du poids | Littérature |
| **Penney $n = 1$ ($\beta = -1 + i$)** | $\{0, 1, 2\}$ (ou $\{-1,0,1\}$ décalés) | **$z = 0$** (et $4$ maximiseurs universels) | Compositions en $\{1, 3, 5\}$ (**A060961**) | **$B \approx 1{,}57015$** ($x^5 - x^4 - x^2 - 1$) | **Nouveau** (Thm. 1.1) |
| **Tout $n \ge 2$ ($\beta_n = -n + i$)** | $\{0, 1, \dots, n^2+1\}$ | **$z = 0$** (et $2N((n-1)^2+1)$ maximiseurs) | Compositions en $\{1, 3\}$ (**A000930**) | **$\psi \approx 1{,}46557$** ($x^3 - x^2 - 1$) | **Nouveau** (Thm. 1.1) |
| **Les 4 variantes $\pm n \pm i$** | $\{0, 1, \dots, n^2+1\}$ | Décalé pour $+n \pm i$ | **Même $M_n(k)$** | Identique ($B$ ou $\psi$) | **Nouveau** (Prop. 4.2) |

De façon équivalente, $M_n(k)$ est la **taille maximale d'une classe résiduelle** de polynômes de degré $< k$ à coefficients dans $\{0, \dots, N\}$ modulo $X^2 + 2nX + N$. Pour $n = 1$ en chiffres signés symétriques $\{-1, 0, 1\}$, l'origine $w = 0$ n'a qu'**une seule** écriture, tandis que la cible translatée $w = -\sum_{j=0}^{k-1} \beta^j$ atteint le maximum global $a_k$.

![Carte de chaleur des multiplicités sur le réseau gaussien pour n=1](docs/figures/fig2_gaussian_heatmap.svg)

---

## 3. Les idées nouvelles de la démonstration

Toute la preuve de `paper/main.tex` est **élémentaire, autonome et sans ordinateur**. Elle repose sur trois idées clés :

1. **Le monoïde libre des zéros et le seuil $2n < N$ (Proposition 2.2)**  
   Lus du chiffre de poids faible au poids fort, tous les mots de somme $0$ se factorisent de façon **unique** en blocs primitifs :
   - Toujours `(0)` (longueur $1$) et `(N, 2n, 1)` (longueur $3$, issu de $N + 2n\beta + \beta^2 = 0$).
   - Pourquoi **seul** $n = 1$ possède-t-il un troisième bloc ? Après $d_0 = N$, le quotient restant est $-N/\beta = \gamma = n + i \equiv 2n \pmod{\beta}$. Pour tout $n \ge 2$, on a $0 < 2n < N$, donc $d_1 = 2n$ est **forcé**. Uniquement pour $n = 1$, $2n = 2 = N$, si bien que $\gamma = 1+i$ est divisible par $\beta$, ouvrant une seconde branche $d_1 = 0$ qui se referme en $5$ étapes sur le bloc supplémentaire `(2, 0, 1, 1, 1)` !

   ![Trajectoires complexes des blocs primitifs de somme nulle](docs/figures/fig3_zero_blocks_paths.svg)

2. **La récurrence simultanée sur 6 motifs (Section 3, Proposition 3.1)**  
   Pourquoi $z = 0$ bat-il tout autre point $z \in \mathbb{Z}[i]$ ? Retirer le premier chiffre (Lemme 2.1) envoie un point $x$ vers $1$ enfant (si $N \nmid s$) ou $2$ enfants $y$ et $y + \gamma$ (si $N \mid s$). Majorer $g_m(x)$ seul ne suffit donc pas à refermer la récurrence, car une branche double crée aussitôt des paires $\{y, y + \gamma\}$. L'idée clé est de majorer simultanément les sommes de $g_m$ sur **six petites constellations voisines** — `{S, P, Q, A, B, F}` pour $n = 1$ ($2$ classes mod $2$) et `{S, P, Q, I, A, B}` pour $n \ge 2$ ($6$ plages de résidus, **uniformément pour tout $n \ge 2$** !). Par la règle de transition, chaque constellation se décompose en translatées de ces mêmes six constellations au niveau $m - 1$, refermant la récurrence en un unique tableau.

3. **Maximiseurs universels et symétries de signes (Section 4)**  
   Comme tout mot de somme nulle se termine par une paire restreinte de chiffres de poids fort $(d_{k-2}, d_{k-1})$, incrémenter les deux derniers chiffres injecte les mots nuls dans $N((n-1)^2 + 1)$ cibles ; l'involution complémentaire $d_j \mapsto N - d_j$ double ce nombre en **$2N((n-1)^2 + 1)$ maximiseurs universels** ($4$ pour $n=1$, $20$ pour $n=2$, $100$ pour $n=3$), deux à deux distincts pour $k \ge 4$ (Proposition 4.1). Enfin, conjugaison complexe et complément alterné sur les indices impairs montrent que les quatre bases $\pm n \pm i$ ont exactement le même $M_n(k)$ (Proposition 4.2).

---

## 4. Explorer et vérifier de façon reproductible

- **Site interactif :** Ouvrir [Page interactive en ligne](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) directement dans n'importe quel navigateur (sans serveur ni compilation, bascule FR/EN) pour explorer la carte de chaleur $g_k(z)$ sur $\mathbb{Z}[i]$ et animer les chemins complexes des blocs de somme nulle.
- **Article complet :** [`paper/main.pdf`](paper/main.pdf) (compilé depuis [`paper/main.tex`](paper/main.tex)).
- **Preuve formelle Lean 4 (`lean/RedundantPenney.lean`) :** Pur Lean 4.36.0 (`Init` seul, sans Mathlib, **zéro `sorry`**, **zéro `native_decide`**, axiomes standards uniquement).
  - *Formellement prouvé en Lean 4 :* `penney_zero_eq_comp`, `penney_max_multiplicity`, `general_zero_eq_comp`, `general_max_multiplicity` (Théorème 1.1 complet pour $n=1$ et tout $n \ge 2$, directement depuis la définition par comptage de mots via la récurrence sur 6 motifs), plus les témoins algébriques finis d'irréductibilité et de Routh–Hurwitz pour $x^5 - x^4 - x^2 - 1$.
  - *Prouvé sur papier :* limites de croissance (Fekete) et Section 4 (maximiseurs et symétries $\pm n \pm i$).
  ```bash
  lean lean/RedundantPenney.lean
  ```
- **Vérification Python indépendante :** Vérifie chaque cellule des tableaux de la Section 3 pour $n = 1$ et $2 \le n \le 40$, ainsi que les $M_n(k)$ et maximiseurs exhaustifs :
  ```bash
  python scripts/verify_tables.py
  ```
