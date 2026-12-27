# Preuves exploratoires des notes TST v0.10

La cible [TSTV10](../../TSTV10.lean) rassemble les preuves relatives aux trois notes de recherche. Les 37 déclarations écrites avec `theorem` comprennent les résultats principaux, les lemmes intermédiaires et deux cas numériques exacts. Elles restent séparées de l’inventaire des 195 résultats de la v0.9.

## Reproduire les contrôles

À la racine du dépôt, avec la version de Lean indiquée dans `lean-toolchain`, exécuter

```sh
lake build TSTV10 --wfail
lake env lean -DwarningAsError=true scripts/AuditV10.lean
```

La commande `lake build TST TSTV10 --wfail` vérifie les deux cibles avec les avertissements traités comme des erreurs. Pour toutes les cibles par défaut, employer `lake build`. Étendre `--wfail` à tout le dépôt inclut les avertissements de BrownianMotion et de MathFin. L’[audit](../../scripts/AuditV10.lean) examine les dépendances des théorèmes de l’espace de noms `TST.V10`, y compris les auxiliaires générés par Lean. Seuls `propext`, `Classical.choice` et `Quot.sound` sont admis.

## Note 01 · Diagnostic progressif

Dans [Diagnostic.lean](Diagnostic.lean), une histoire `P k i` est l’information disponible au début de la phase k dans le scénario i. Une politique choisit un seul vecteur de volumes par couple (phase, histoire). Le support nul hors de l’histoire permet de sommer sur toutes les histoires. Les théorèmes restent valides pour des familles d’étiquettes plus générales que les calendriers emboîtés de la note.

| Référence | Déclarations | Portée |
|---|---|---|
| Th. 1, p. 2 | `history_cut`, `policy_iff_cuts`, `policy_iff_rate`, `rate_max` | L’existence d’une politique équivaut au respect du maximum des rapports sur les coupes non vides. Les livraisons peuvent dépasser les demandes. La réciproque construit un routage exact via [CutCapacity](../CutCapacity.lean). |
| Th. 2, p. 3 | `refinement_gain`, `gain_iff_pair` | Pour une demande non négative non nulle, un raffinement gratuit réduit strictement le débit si et seulement si chaque coupe active gagne une séparation pendant une phase de durée positive. |

## Note 02 · Rupture collective

| Référence | Déclarations | Portée |
|---|---|---|
| Th. 3, p. 4 | [relative_gap, charge_max, unique_critical](Rupture.lean) | À partir d’un bilan saturé et de poids strictement positifs satisfaisant (3), Lean déduit l’identité (4), la maximalité de la charge et l’unicité de l’annonce à cette charge, même parmi les annonces réalisables non présumées saturées. |
| Th. 6, p. 7 | [loop_max, loop_iff](Loop.lean) | Pour deux sites, les poids (B,A) et les temps critiques sont construits explicitement. Le seuil maximal et le critère (9) sont établis pour les inégalités de faisabilité, avec stocks, capacités et couplages croisés strictement positifs. |

Pour un réseau arbitraire, la construction générale des poids critiques reste ouverte ici. Le critère de faisabilité à deux sites ne traite pas du nombre de points fixes ni de leur stabilité.

## Note 02A · Géométrie critique

| Référence | Déclarations | Portée |
|---|---|---|
| Th. A, p. 2 | [slope_bounds, bregman_balance](Bregman.lean) | Sur le segment reliant les annonces, le plan d’appui est donné. L’inégalité de corde et la dérivée au départ permettent de prouver les signes, la décomposition exacte et la condition d’annulation des termes de bord et de marge. |
| Th. B, p. 4 | [scale_iff, charge_scale, sqrt_concave](Geometry.lean) | Pour la loi réciproque et la rétroaction linéaire (p = r = 1), la faisabilité se transporte dans les deux sens. La loi d’échelle porte sur un maximum atteint. La concavité de sa racine utilise des témoins aux extrémités et une borne supérieure au mélange. |
| Th. D, p. 6 | [support_gap, jensen_gap, jensen_eq_iff](Geometry.lean) | Les identités (5) et (6) sont prouvées pour la même loi avec des profils saturés normalisés et un appui normalisé au mélange. Pour le critère d’égalité on suppose aussi l’optimalité du premier profil. L’égalité équivaut à l’identité des capacités normalisées. |
| Exemple, p. 6 | [initial, balanced](TwoSites.lean) | À stocks (36,16) et couplages unitaires, les maxima exacts sont 0,72 pour (12,6) et 0,81 pour (9,9). Le gain relatif de 1/8 suppose la capacité redistribuable. |

Les exposants généraux, la construction du plan d’appui par séparation et les autres théorèmes des notes restent à formaliser.
