# Zéro a le plus d'écritures : écritures de longueur fixe avec un chiffre en plus dans les bases $-n + i$

**Auteur :** Yanis Bardes  
**Article :** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex)) · **Site interactif (FR/EN) :** [Page interactive en ligne](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) · **Preuve Lean 4 :** [`lean/RedundantPenney.lean`](lean/RedundantPenney.lean) · **English version:** [`README.md`](README.md)

## Le problème en 30 secondes

Un **entier de Gauss** est un nombre complexe $a + bi$ avec $a$ et $b$ entiers. Penney (1965) puis Kátai et Szabó (1975) ont montré que, pour tout $n \ge 1$, chaque entier de Gauss s'écrit d'une seule façon comme somme finie $\sum_j d_j \beta^j$ de puissances de $\beta = -n + i$, avec des chiffres $d_j \in \lbrace 0, \dots, N - 1 \rbrace$, où $N = n^2 + 1$.

On autorise **un chiffre de plus**, $N$ : les chiffres sont $\mathcal{D} = \lbrace 0, \dots, N \rbrace$. Un **mot** de longueur $k$ est une suite de $k$ chiffres $d_0 d_1 \cdots d_{k-1}$ (chiffre de poids faible en premier), et sa valeur est $\sum_j d_j \beta^j$. Pour chaque $z$, on compte les mots de longueur $k$ de valeur $z$ :

$$
g_k(z) := \left\lvert \lbrace (d_0, \dots, d_{k-1}) \in \mathcal{D}^k : \sum_{j=0}^{k-1} d_j (-n + i)^j = z \rbrace \right\rvert, \qquad M_n(k) := \max_{z \in \mathbb{Z}[i]} g_k(z).
$$

Exemple, $n = 1$ ($\beta = -1 + i$, chiffres $\lbrace 0, 1, 2 \rbrace$). Comme $2 + 2\beta + \beta^2 = 0$, le nombre $0$ a plusieurs mots :
- pour $k = 3$, $0$ a **$2$** mots : `000` et `221` ;
- pour $k = 5$, un second bloc `20111` apparaît, et $0$ a **$5$** mots : `00000`, `22100`, `02210`, `00221`, `20111`.

**Théorème 1.2.** Pour tout $n \ge 1$ et tout $k \ge 0$, aucun entier de Gauss n'a plus de mots de longueur $k$ que $0$ : $g_k(z) \le g_k(0) = M_n(k)$. De plus :
- **$n = 1$ (base de Penney $-1+i$) :** $M_1(k) = a_k$, le nombre de façons d'écrire $k$ comme somme ordonnée de 1, de 3 et de 5 (OEIS A060961 : `1, 1, 1, 2, 3, 5, 8, 12, 19, 30, ...`).
- **Tout $n \ge 2$ :** $M_n(k) = b_k$, le nombre de façons d'écrire $k$ comme somme ordonnée de 1 et de 3 (OEIS A000930 : `1, 1, 1, 2, 3, 4, 6, 9, 13, 19, ...`), le même pour tout $n \ge 2$. Ainsi $n = 1$ est la seule exception.

**Corollaire 4.1 (croissance).** $M_1(k)^{1/k} \to B \approx 1{,}5701$, la racine réelle de $x^5 - x^4 - x^2 - 1$, et $M_n(k)^{1/k} \to \psi \approx 1{,}4656$, la racine réelle de $x^3 - x^2 - 1$, pour tout $n \ge 2$.

![Maximum en base 2, pour n = 1 et pour n >= 2](docs/figures/fig1_phase_transition.svg)

## Comparaison

| Système | Chiffres | Où est le maximum | Maximum exact $M(k)$ | Croissance |
| :--- | :--- | :--- | :--- | :--- |
| Base $2$ (Stern 1858) | $\lbrace 0, 1, 2 \rbrace$ | pas en $0$ ($g_k(0) = 1$) | nombre de Fibonacci | $\varphi \approx 1{,}6180$ |
| $n = 1$ ($\beta = -1 + i$) | $\lbrace 0, 1, 2 \rbrace$ | en $0$, et en des points à égalité avec $0$ | sommes ordonnées de 1, 3 et 5 (A060961) | $B \approx 1{,}5701$ |
| Tout $n \ge 2$ ($\beta = -n + i$) | $\lbrace 0, \dots, n^2+1 \rbrace$ | en $0$, et en des points à égalité avec $0$ | sommes ordonnées de 1 et 3 (A000930) | $\psi \approx 1{,}4656$ |
| Les quatre bases $\pm n \pm i$ | $\lbrace 0, \dots, n^2+1 \rbrace$ | | même $M_n(k)$ (Proposition 4.3) | $B$ ou $\psi$ |

![Nombre de mots de chaque valeur pour n = 1](docs/figures/fig2_gaussian_heatmap.svg)

## Idées de la démonstration

La preuve dans [`paper/main.tex`](paper/main.tex) est élémentaire, autonome et n'utilise pas d'ordinateur.

1. **Mots de valeur $0$ (Proposition 2.2).** Tout mot de valeur $0$ se découpe d'une seule façon en **blocs** : `0` et `(N, 2n, 1)` pour tout $n$, plus `20111` pour $n = 1$. Après un premier chiffre $N$, la valeur restante est $\gamma = n + i$, dont le reste dans la division par $\beta$ vaut $2n$. Pour $n \ge 2$, on a $0 < 2n < N$, donc le chiffre suivant est forcément $2n$. Seul $n = 1$ donne $2n = N$, ce qui autorise un second choix, $0$, et produit le bloc `20111` de longueur $5$.

![Les blocs de valeur 0 dessinés comme chemins fermés dans le plan](docs/figures/fig3_zero_blocks_paths.svg)

2. **Récurrence sur six petits groupes de points voisins (Section 3).** Retirer le premier chiffre (de poids faible) envoie un point sur un ou deux points de longueur $m - 1$ (Lemme 2.1). Majorer $g_m(x)$ seul ne permet pas de conclure ; on majore donc en même temps la somme de $g_m$ sur six petits groupes de points voisins (`S, P, Q, A, B, F` pour $n = 1$ ; `S, P, Q, I, A, B` pour tout $n \ge 2$). Les cas forment une table de 12 cases pour $n = 1$ et une seule table de 36 cases pour tous les $n \ge 2$.

3. **Points à égalité avec $0$, et les autres bases (Section 4).** Augmenter les deux chiffres de poids fort, et remplacer chaque chiffre $d$ par $N - d$, donne $2N((n-1)^2 + 1)$ points à égalité avec $0$ ($4$ pour $n = 1$, $20$ pour $n = 2$, $100$ pour $n = 3$), tous distincts pour $k \ge 4$ (Proposition 4.2). La conjugaison complexe, et le remplacement de $d$ par $N - d$ aux positions impaires, montrent que les quatre bases $\pm n \pm i$ ont le même $M_n(k)$ (Proposition 4.3).

## Observation par calcul (pas un théorème)

Ce qui suit est seulement observé par calcul exhaustif avec `scripts/verify_tables.py`. Ce n'est **pas démontré** et ce n'est pas énoncé dans l'article. Le script liste tous les points à égalité avec $0$ pour $n = 1$ jusqu'à $k = 18$, pour $n = 2$ jusqu'à $k = 10$ et pour $n = 3$ jusqu'à $k = 7$ :
- pour $n = 1$, les quatre points de la Proposition 4.2 sont exactement les points à égalité avec $0$ pour tout $9 \le k \le 18$ ; pour $k \in \lbrace 2, 5, 6, 7, 8 \rbrace$ il y a d'autres points à égalité avec $0$ ;
- pour $n = 2$, les $20$ points de la Proposition 4.2 sont exactement les points à égalité avec $0$ pour $8 \le k \le 10$ ;
- pour $n = 3$, il y a d'autres points à égalité avec $0$ pour $k = 5, 6, 7$, où le calcul s'arrête.

On ne sait pas si, pour $k$ grand, les points de la Proposition 4.2 sont tous les points à égalité avec $0$.

## Explorer et vérifier

- **Site interactif :** ouvrir la [Page interactive en ligne](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) directement dans un navigateur (bascules FR/EN et Clair/Sombre, sans serveur).
- **Preuve formelle Lean 4 ([`lean/RedundantPenney.lean`](lean/RedundantPenney.lean)) :** Lean 4.36.0, bibliothèque de base seule (`Init`), aucun `sorry`, aucun `native_decide`. Elle prouve le Théorème 1.2 :

  | Énoncé | Théorème Lean |
  | :--- | :--- |
  | $g_k(0) = a_k$ pour $n = 1$ | `penney_zero_eq_comp` |
  | $g_k(z) \le g_k(0)$ pour $n = 1$ | `penney_max_multiplicity` |
  | $g_k(0) = b_k$ pour $n \ge 2$ | `general_zero_eq_comp` |
  | $g_k(z) \le g_k(0)$ pour $n \ge 2$ | `general_max_multiplicity` |

  Dans le fichier Lean, $a_k$ et $b_k$ sont définis par leurs récurrences ; la description des mots de valeur $0$ par blocs (Proposition 2.2) n'est pas formalisée, seul le comptage qui en résulte l'est. Les taux de croissance (Corollaire 4.1) et le reste de la Section 4 sont démontrés sur papier seulement.
- **Script Python ([`scripts/verify_tables.py`](scripts/verify_tables.py), nécessite `numpy`) :** vérifie case par case les deux tables de récurrence de la Section 3 ($n = 1$ et tout $2 \le n \le 40$), et recalcule $M_n(k)$ et tous les points à égalité avec $0$ par énumération exhaustive pour les longueurs indiquées ci-dessus.

```bash
lean lean/RedundantPenney.lean
python scripts/verify_tables.py   # nécessite numpy
```
