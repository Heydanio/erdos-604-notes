# Pistes essayées

## Découpage visé

1. Peu de triangles isocèles : Cauchy–Schwarz donne `max d ≥ n(n−1)²/T`, où `T` compte les
   triplets `(x, y, z)` avec `|xy| = |xz|`. Si `T ≤ n²√log n`, on obtient l'ordre `n/√log n`.
2. Tout point voit peu de distances ⇒ l'ensemble a une structure arithmétique. **Ouvert.**
3. Sous-ensemble dense de ℤ² ⇒ un point voit `≫ n/√log n` distances. **Plan incomplet.**

Même le cas du nombre total de distances est ouvert : Guth–Katz donnent `n/log n`.

## Bilan

| Piste | Résultat |
|---|---|
| Se placer sur un cercle très peuplé | correct, donne l'ordre `√n` ; argument aussi valable sur un corps fini, donc insuffisant |
| Se placer au bout d'un arc | gain d'une constante seulement |
| Faire la moyenne sur tous les points | correct, prouvé en Lean, ordre `√n` |
| Choisir un point d'après sa position | bon sur les grilles testées, piégé par un arc et son centre |
| Recherche aléatoire d'un placement pire | aucun gain (n = 100 et 196, 2000 essais) |
| Réseau triangulaire | 26 à 31 % de moins que la grille carrée, même ordre attendu |
| Compter les triangles isocèles | sur la grille, `T ≈ 0,7 n² log n` : la méthode plafonne à `n/log n` |
| Distinguer grille et quasi-cristal par `T` | échec à n = 400 : valeurs proches (0,73) |
| Rotations de Guth–Katz limitées aux centres de `A` | reformulation, plafond `n/log n` |
| Crible des paires sans petit facteur premier | raisonnement heuristique : encore `n/log n` |
| Réseau plan comme seule structure possible | douteux : voir ci-dessous |

## Pourquoi la pièce 2 doit être reformulée

Les points `a + bζ + cζ² + dζ³` (`ζ = e^(2πi/5)`, coefficients entre `−M` et `M`) donnent
`n = (2M+1)⁴` points. Un réseau plan en contient `O(√n)`. Les carrés des distances sont des
normes relatives dans ℤ[(1+√5)/2], de conjugués `O(M²)` : il y a `O(n)` candidats, et une
densité de type Landau–Ramanujan laisse attendre `O(n/√log n)` valeurs. Cet argument est
heuristique : les calculs faits ici sont trop petits pour le confirmer ou l'infirmer.
De même, le test sur un quasi-cristal (n ≤ 400) ne dit rien sur la limite.

## Erreurs rencontrées

- Un minorant périodique de `1/(v₅+1)` était faux (contre-exemple `3+4i`) ; corrigé avec
  l'indicatrice de `5 ∤ |z|²`, puis remplacé par un double comptage.
- Le coin d'une boîte cyclotomique voit très peu de distances, mais ce n'est pas le meilleur
  point : il faut calculer un maximum.
