[English](README.md) | **Français**

# Un chiffre de trop

**Quand on peut écrire les nombres de plusieurs façons, lequel a le plus d'écritures ?**
Pour les points du plan, la réponse est toujours le centre, et le nombre d'écritures se compte comme de simples
pavages.

**[Voir l'explication interactive](https://sinaayyy.github.io/redundant-gaussian-expansions/?lang=fr)**
&nbsp;·&nbsp; [Lire l'article (PDF, en anglais)](paper/main.pdf)

## La question

En base 2, avec les chiffres 0 et 1, chaque nombre s'écrit d'une seule façon. Ajoutons le chiffre 2 : le
nombre 4 a alors trois écritures, `100`, `020` et `012`. Il se passe la même chose pour les points d'une grille,
en prenant le nombre complexe −1 + i comme base. D'où la question : avec des mots d'une longueur donnée,
**quel point a le plus d'écritures ?**

## La réponse : le centre gagne toujours

![Nombre de mots de longueur 10 qui arrivent sur chaque point](docs/img/heatmap.png)

*Chaque carré est un point de la grille ; plus c'est foncé, plus il a d'écritures. Les points entourés
détiennent le record (47 écritures avec 10 chiffres), et le centre en fait toujours partie.*

## Pourquoi : les écritures du centre sont des pavages

![Les 8 écritures du centre avec 6 chiffres, dessinées comme des pavages](docs/img/zero_words.png)

*Chaque écriture du centre est une suite des blocs `0`, `122` et `11102`. Les compter revient à compter les
façons de paver une bande.*

## L'exception

![Record du nombre d'écritures selon la longueur des mots](docs/img/growth.png)

*Toutes les bases −n + i ont les deux mêmes blocs. Seule −1 + i a un bloc de plus, et son record grandit plus
vite.*

## Ce que nous avons démontré

* **Le centre gagne** : pour toute longueur et toute base −n + i, aucun point n'a plus d'écritures que le centre.
* **Le record est un compte de pavages** : blocs de longueur 1, 3, 5 pour la base −1 + i, et 1, 3 pour toutes
  les autres bases.
* **Vérifié par ordinateur** : la preuve est courte, et vérifiée ligne à ligne avec l'assistant de preuve Lean.

À notre connaissance, cette question avait été résolue pour la base 2 et quelques autres bases, mais pas pour
ces bases complexes. C'est un résultat modeste et précis : une réponse nette à une question naturelle.

<details>
<summary><b>Pour les mathématiciens</b></summary>

Soit β = −n + i, N = n² + 1, les chiffres {0, …, N}, et g_k(z) le nombre de mots de longueur k de valeur z.
Alors max_z g_k(z) = g_k(0) : c'est le nombre de compositions de k en parts 1, 3, 5 pour n = 1
(OEIS [A060961](https://oeis.org/A060961)) et en parts 1, 3 pour tout n ≥ 2
(OEIS [A000930](https://oeis.org/A000930)). Les mots de valeur 0 forment un monoïde libre sur des blocs
explicites. La preuve borne des sommes de g_k sur quelques points voisins et montre que ces bornes se
reproduisent quand on retire le dernier chiffre, avec une table finie de cas indépendante de n.

**Fichiers.** `paper/` (LaTeX et PDF), `lean/RedundantPenney.lean` (Lean 4.36.0, bibliothèque de base
seulement, sans `sorry` ; `lean lean/RedundantPenney.lean` tourne en quelques secondes),
`scripts/verify_tables.py` (vérifie les tables de la preuve et recalcule les records par force brute),
`docs/` (la page interactive).

| Énoncé | Théorème Lean |
|---|---|
| g_k(0) = a_k pour β = −1 + i | `penney_zero_eq_comp` |
| g_k(z) ≤ g_k(0) pour β = −1 + i | `penney_max_multiplicity` |
| g_k(0) = b_k pour β = −n + i, n ≥ 2 | `general_zero_eq_comp` |
| g_k(z) ≤ g_k(0) pour β = −n + i, n ≥ 2 | `general_max_multiplicity` |

</details>

Code : MIT (voir `LICENSE`). Article : © Yanis Bardes, 2026.
