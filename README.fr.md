# Zéro a le plus d'écritures : écritures de longueur fixe avec un chiffre en plus dans les bases $-n + i$

**Auteur :** Yanis Bardes  
**Prépublication (Zenodo) :** [doi:10.5281/zenodo.25186964](https://doi.org/10.5281/zenodo.25186964) · **Article :** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex)) · **Page courte (FR/EN) :** [sinaayyy.github.io/redundant-gaussian-expansions](https://sinaayyy.github.io/redundant-gaussian-expansions/) ([`docs/index.html`](docs/index.html)) · **Preuves Lean 4 :** [`lean/RedundantPenney.lean`](lean/RedundantPenney.lean), [`lean/QuadraticBases.lean`](lean/QuadraticBases.lean) · **English version:** [`README.md`](README.md)

## La question

Un **entier de Gauss** est un nombre $a + bi$ avec $a$ et $b$ entiers. Pour tout $n \ge 1$, chaque entier de Gauss s'écrit d'une seule façon en base $\beta = -n + i$ avec les chiffres $0, \dots, n^2$ (Penney 1965 pour $n = 1$, Kátai et Szabó 1975).

On autorise **un chiffre de plus**, $N = n^2 + 1$. Une **écriture** de longueur $k$ d'un nombre $z$ est une suite de $k$ chiffres $d_0 d_1 \cdots d_{k-1}$ (chiffre de poids faible en premier) telle que $d_0 + d_1\beta + \dots + d_{k-1}\beta^{k-1} = z$. Un nombre peut alors avoir plusieurs écritures de même longueur : pour $n = 1$, les suites de chiffres `000` et `221` sont deux écritures de $0$, car $2 + 2\beta + \beta^2 = 0$.

**Quel entier de Gauss a le plus d'écritures de longueur $k$ ?**

## La réponse

**Théorème 1.2.** Pour tout $n \ge 1$ et tout $k \ge 0$, aucun entier de Gauss n'a plus d'écritures de longueur $k$ que $0$. Le nombre d'écritures de longueur $k$ de $0$ est le nombre de façons d'écrire $k$ comme somme ordonnée

- de 1, de 3 et de 5 si $n = 1$ (ce nombre est noté $a_k$, OEIS A060961) ;
- de 1 et de 3 si $n \ge 2$ (ce nombre est noté $b_k$, OEIS A000930) ; c'est le même pour tout $n \ge 2$.

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $n = 1$ | 1 | 1 | 1 | 2 | 3 | 5 | 8 | 12 | 19 | 30 | 47 | 74 | 116 |
| $n \ge 2$ | 1 | 1 | 1 | 2 | 3 | 4 | 6 | 9 | 13 | 19 | 28 | 41 | 60 |

![Nombre d'écritures de longueur 5 de chaque entier de Gauss, base -1+i](docs/figures/map_k5.svg)

Base $-1 + i$, chiffres $0, 1, 2$, longueur $5$. Chaque case est un entier de Gauss et le nombre qu'elle contient compte ses écritures de longueur 5. La case encadrée est $0$ : elle a 5 écritures, et aucune case n'en a plus (5 autres en ont autant).

![Les écritures de longueur 5 de 0, découpées en blocs](docs/figures/zero_representations_k5.svg)

Toute écriture de $0$ se découpe d'une seule façon en blocs : `0`, `221`, `20111` pour $n = 1$ ; `0` et les trois chiffres $N$, $2n$, $1$ pour $n \ge 2$. Le compte en découle.

## La preuve en trois lignes

1. Retirer le premier chiffre d'une suite de chiffres fait passer de la longueur $k$ à la longueur $k - 1$ : le compte d'un nombre devient le compte d'un autre nombre, ou la somme de deux comptes quand le nombre est un multiple de $\beta$ (lemme 2.1).
2. Une borne sur un seul nombre ne se prouve donc pas par récurrence. On borne à la place la somme des comptes sur six petits groupes de nombres voisins, qui se ramènent les uns aux autres : 12 cas pour $n = 1$, et 36 cas qui servent pour tous les $n \ge 2$ (section 3).
3. La preuve n'utilise pas d'ordinateur. Le théorème 1.2 est aussi vérifié en Lean 4, et un script revérifie les tables.

## Aussi dans l'article

- **Corollaire 4.1.** $B^{k-4} \le a_k \le B^k$ et $\psi^{k-2} \le b_k \le \psi^k$, où $B \approx 1{,}5701$ est la racine positive de $x^5 = x^4 + x^2 + 1$ et $\psi \approx 1{,}4656$ la racine positive de $x^3 = x^2 + 1$.
- **Proposition 4.2.** D'autres nombres ont autant d'écritures que $0$, par exemple $\beta^{k-1}$.
- **Théorème 5.1 (autres bases quadratiques).** La même preuve vaut pour toute base $\beta$ qui est une racine non entière de $x^2 + tx + N$, avec $t$ et $N$ entiers, $2 \le t \le N$, et les chiffres $0, \dots, N$ : aucun nombre $u + v\beta$ ($u$, $v$ entiers) n'a plus d'écritures de longueur $k$ que $0$, qui en a $b_k$ si $t < N$ et $a_k$ si $t = N$. Les bases $-n + i$ sont le cas $t = 2n$, $N = n^2 + 1$, et $n = 1$ est le seul cas où $t = N$.
- **Proposition 5.2.** Les bases $-n - i$, $n + i$ et $n - i$ ont le même maximum que $-n + i$.

## Vérifié par machine

- **Lean 4** ([`lean/RedundantPenney.lean`](lean/RedundantPenney.lean)) : Lean 4.36.0, bibliothèque de base seule, aucun `sorry`, aucun `native_decide`. Il prouve le théorème 1.2, pour les bases $-n + i$ seulement. Dans ce fichier, $a_k$ et $b_k$ sont définis par leurs récurrences ; le découpage en blocs n'est pas formalisé, seulement le compte qui en résulte. 
- **Lean 4, toutes les bases** ([`lean/QuadraticBases.lean`](lean/QuadraticBases.lean)) : mêmes règles. Il prouve le théorème 5.1 pour tous $2 \le t \le N$ (`quadratic_zero_count`, `quadratic_max_multiplicity`), le découpage en blocs et son unicité (`zero_words_are_block_words`, `block_splitting_unique`), la proposition 5.2 (`neg_quadratic_max`, `gaussian_four_bases`), le contre-exemple pour $t = 1$ (`counterexample_t1`), et de nouveau le théorème 1.2 sur les vrais entiers de Gauss (`gaussian_zero_count`, `gaussian_max_multiplicity`). Les bornes de croissance du corollaire 4.1 sont prouvées avec n'importe quel rationnel à la place de $B$ ou $\psi$ (`aSeq_upper`, `aSeq_lower`, `bSeq_upper`, `bSeq_lower`). La proposition 4.2 n'est pas formalisée.

| Énoncé | Théorème Lean |
| :--- | :--- |
| $0$ a $a_k$ écritures de longueur $k$, $n = 1$ | `penney_zero_eq_comp` |
| aucun nombre n'a plus d'écritures que $0$, $n = 1$ | `penney_max_multiplicity` |
| $0$ a $b_k$ écritures de longueur $k$, $n \ge 2$ | `general_zero_eq_comp` |
| aucun nombre n'a plus d'écritures que $0$, $n \ge 2$ | `general_max_multiplicity` |

- **Python** ([`scripts/verify_tables.py`](scripts/verify_tables.py), nécessite `numpy`) : vérifie case par case les deux tables de la section 3 ($n = 1$ et $2 \le n \le 40$), et recalcule par énumération exhaustive le maximum et tous les nombres à égalité avec $0$ ($n = 1$ : $k \le 18$ ; $n = 2$ : $k \le 10$ ; $n = 3$ : $k \le 7$).

```bash
lean lean/RedundantPenney.lean     # environ 10 s, Lean 4.36.0
lean lean/QuadraticBases.lean      # environ 20 s
python scripts/verify_tables.py   # nécessite numpy
```

Observé par ce calcul, non prouvé : pour $n = 1$ et $9 \le k \le 18$, et pour $n = 2$ et $8 \le k \le 10$, les nombres de la proposition 4.2 sont les seuls à égalité avec $0$. On ne sait pas si c'est vrai pour tout $k$ assez grand.
