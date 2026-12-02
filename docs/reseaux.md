# Sous-ensembles denses de ℤ²

Énoncé visé : pour tout `δ > 0` il existe `c(δ) > 0` tel que tout `A ⊂ [0,L)² ∩ ℤ²` avec
`|A| ≥ δL²` (L assez grand) contienne un point voyant au moins `c(δ)|A|/√log|A|` distances.

Nouveauté non établie : la recherche bibliographique a été partielle.

| Étape | Contenu | État |
|---|---|---|
| L1 | `d(x) ≥ Σ 1/r₂(\|x−y\|²)` | Lean |
| L2 | `4/r₂(\|v\|²) ≥ g(v) = 2^(−Ω(v))`, `Ω` comptant les premiers `≡ 1 (mod 4)` de `\|v\|²` avec multiplicité | preuve courte : `k+1 ≤ 2^k` |
| L3 | incrément de densité pour tout premier `p ≡ 1 (mod 4)` | Lean |
| L4 | zoom par un entier de Gauss de norme `p` | Lean |
| L5 | conservation des distances vues ; composition des zooms | Lean (`zoom_pins`, `gmul_comp`) ; itération non rédigée |
| L6 | retour à une boîte droite après un zoom | tiroirs en Lean ; géométrie non rédigée |
| AN1 | borne des sommes `Σ g(z) e(⟨ξ, z⟩)` hors des fréquences rationnelles de petit dénominateur | manque |
| AN2 | estimation uniforme près des fréquences rationnelles | manque |

## Réduction

Par Fourier, `Σ g(x−y)` s'écrit, à normalisation près, `Σ |Â(ξ)|² ĝ(ξ)`. Comme
`Σ |Â(ξ)|² = δ`, les fréquences où `|ĝ(ξ)| ≤ (δ/4) ĝ(0)` coûtent au plus un quart du terme
principal `δ² ĝ(0)`. Il resterait un nombre de dénominateurs borné en fonction de `δ`, à
traiter par incrément de densité.

Cette réduction est une esquisse : le passage d'un grand coefficient de Fourier à un
incrément, son itération et les constantes ne sont pas rédigés.

## L6, idée

Après un zoom, la région est un carré tourné de côté `ℓ`. Avec des boîtes de côté `ℓ/K`,
celles qui touchent le bord contiennent `O(ℓ²/K)` points, ce qui est négligeable devant
`δℓ²` si `K` est grand devant `1/δ`.
