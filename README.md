# Distances épinglées : notes sur le problème d'Erdős n° 604

Pour un ensemble `A` de `n` points du plan, `d(x)` est le nombre de distances
différentes entre `x` et les autres points. On pose
`f(n) = min_A max_{x ∈ A} d(x)`.

La question encore ouverte est : a-t-on `f(n) ≫ n/√log n` ?

**Ce dépôt ne résout pas cette question et n'améliore aucune borne connue.** Il contient
des lemmes élémentaires vérifiés en Lean, des calculs numériques, les pistes essayées
(y compris les mauvaises) et la liste de ce qui manque.

## Contenu

| Dossier | Contenu |
|---|---|
| `lean/` | preuves formelles |
| `scripts/` | calculs numériques |
| `docs/idees.md` | pistes essayées, une ligne chacune |
| `docs/reseaux.md` | plan pour les sous-ensembles denses de ℤ² |

## Prouvé en Lean

| Théorème | Énoncé |
|---|---|
| `total_rings_bound` | `n(n−1)(n−2) ≤ 2(D² − D)`, avec `D = Σ d(x)` |
| `exists_pin_sqrt` | un point vérifie `(n−1)(n−2) ≤ 2n·d(x)²`, donc `d(x)` est au moins de l'ordre de `√(n/2)` |
| `pin_ge_weighted` | dans ℤ² : `Σ_{y≠x} 1/r₂(\|x−y\|²) ≤` nombre de normes vues depuis `x` |
| `mod5_increment`, `split_prime_increment` | si beaucoup de paires vérifient `p ∣ \|x−y\|²`, une classe modulo un idéal premier au-dessus de `p` est très remplie |
| `zoom_gen`, `class_dvd`, `zoom_pins` | zoom par un entier de Gauss de norme première ; il conserve le nombre de distances vues |
| `box_pigeonhole` | tiroirs sur un découpage en boîtes |

Aucun `sorry`. Axiomes : `propext`, `Classical.choice`, `Quot.sound`. Ces résultats sont
élémentaires, et la borne en `√n` est classique.

Limites : la définition des distances est propre à ce dépôt, sans pont formel vers
`distinctDistancesFrom` de Formal Conjectures ; la version de Lean diffère aussi.

```
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

## Observé numériquement (pas prouvé)

Plus grand nombre de distances vues depuis un point :

| n | grille carrée | disque de ℤ² | disque triangulaire | n/√log n |
|---|---|---|---|---|
| 100 | 50 | 49 | 37 | 46,6 |
| 400 | 179 | 172 | 128 | 163,4 |
| 1600 | 652 | 605 | 453 | 589,1 |
| 3600 | 1396 | 1283 | 957 | 1258,0 |

- **Moyenne pondérée par `1/r₂`**, divisée par `n/√log n` : 0,285 (L = 60) et 0,272
  (L = 200) pour la grille pleine ; 0,163 et 0,152 pour l'idéal `(2+i)`, le plus bas des
  six ensembles testés.
- **Poids `2^(−Ω)`** : pics de Fourier négatifs aux quatre premiers `p ≡ 1 (mod 4)` testés
  (5, 13, 17, 29). Une heuristique prédit `−1/(2(p−1))` ; les mesures sont 12 à 25 % plus
  petites en valeur absolue et s'en rapprochent quand la boîte grandit.
- **Boîtes de ℤ[ζ₅]** : environ `1,31 n` distances au total jusqu'à `n = 194 481`. Meilleur
  point : `0,65 n` (n = 625, tous les points testés), `0,64 n` (n = 6561, 200 points testés).

Ces tailles sont trop petites pour conclure sur un facteur `√log n`.

## Suites possibles

1. Reformuler la pièce 2 (voir `docs/idees.md`) : l'exemple de ℤ[ζ₅] suggère qu'un réseau
   plan ne suffit pas.
2. Écrire la preuve géométrique du découpage en boîtes après un zoom.
3. Borner `Σ g(z) e(⟨ξ, z⟩)` sur ℤ[i] pour `g = 2^(−Ω)`.
4. Relier les définitions Lean à celles de Formal Conjectures.

## État du travail et contact

Le travail est en pause. Il reprendra quand j'aurai acquis les connaissances nécessaires,
surtout en théorie analytique des nombres et en géométrie d'incidence.

Une idée, une erreur à signaler, une référence à suggérer ? Écrivez-moi :
[heydensavina@gmail.com](mailto:heydensavina@gmail.com).

## Références consultées

Lecture partielle, limitée aux passages utiles.

- L. Guth, N. H. Katz, *On the Erdős distinct distance problem in the plane*, arXiv:1011.4105
- A. Sheffer, *Distinct Distances: Open Problems and Current Bounds*, arXiv:1406.1949
- B. Lund, A. Sheffer, F. de Zeeuw, *Bisector energy and few distinct distances*, arXiv:1411.6868
- B. Lund, G. Petridis, *Bisectors and pinned distances*, arXiv:1810.00765
- O. Roche-Newton, D. Zhelezov, *Convexity, elementary methods, and distances*, arXiv:2311.14781
- S. Dewar et al., *Generalised Erdős distance theory on graphs*, arXiv:2505.06590
- J. Kuś, *Halász theorems for Gaussian ideals in sectors and short intervals*, arXiv:2605.19105
- E. Croot, J. Mao, C. Pohoata, A. Sheffer, C. H. Yip, *A combinatorial large sieve for Sidon
  sets, distances, and norm forms*, arXiv:2606.17487
- E. A. Palsson, J.-A. Wang, *On Densities in the Erdős–Falconer Distance Problems over the
  Integers*, arXiv:2610.10665
- OpenAI, *The weak pinned planar distance theorem*, 2026 (forme faible `n^(1−ε)`)
- [Formal Conjectures, Erdős 604](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/604.lean)
- N. H. Katz, G. Tardos, *A new entropy inequality for the Erdős distance problem*, 2004
  (cité d'après les sources ci-dessus, non lu)
