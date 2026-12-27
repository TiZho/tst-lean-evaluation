# Preuves exploratoires des notes TST v0.10

La cible [TSTV10](../../TSTV10.lean) rassemble les preuves relatives aux quatre notes de recherche et à une première extension sur la compensation. Les 75 déclarations écrites avec `theorem` comprennent les résultats principaux, les lemmes intermédiaires et les exemples numériques exacts. Elles restent séparées de l’inventaire des 195 résultats de la v0.9.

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

## Note 03 · Information, réserve et rupture collective

Les tâches sont dédiées à un couple (scénario, site). L’application `L` associe à chaque tâche sa cellule finale. Les tâches d’une même cellule ont en commun l’histoire des observations à chaque phase et la décision finale. Le travail de préparation d’une tâche ne peut pas être réutilisé pour une autre. Le volume garanti en fin de parcours dépend de l’annonce choisie et peut être non linéaire.

| Référence | Module et résultats | Hypothèses et portée |
|---|---|---|
| Th. 1, p. 3 | [Preparation](Preparation.lean) · `need_attained`, `resolves_iff_rate`, `least_rate`, `least_extra` | Sous continuité sur un domaine compact non vide, chaque minimum de préparation est atteint. À durées de phase positives, une politique existe si et seulement si le débit atteint ou dépasse le seuil. Le renfort uniforme minimal est la partie positive du déficit de débit. |
| Th. 2, p. 4 | [RefinedPreparation](RefinedPreparation.lean) · `work_projection`, `duration_projection`, `refined_rate` | Une projection des feuilles et l’oubli d’une partie de chaque observation doivent restituer l’ancien diagnostic. Le débit ne croît pas. Si le débit initial est positif, l’égalité équivaut à l’existence d’une coupe fine qui conserve le travail et la durée d’une ancienne coupe maximale. |
| Th. 3, p. 5 | [Envelope](Envelope.lean) · `resolves_zero_common`, `common_iff`, `threshold_exists` | Sans préparation, les maxima par site peuvent provenir de scénarios différents. Avec des stocks strictement positifs, des cellules non vides et des volumes non négatifs continus sur un compact non vide, Lean construit les enveloppes, les seuils atteints et leur minimum. |
| Exemple, p. 1 et 5 | [Signal](Signal.lean) · `gain_44`, `unit_charge` | Pour les stocks (36,16), (36,9), (16,36), (9,36), les débits (11,11) et les couplages croisés unitaires, le maximum passe de 121/144 à 121/100 avec la localisation. Le bit de volume ne change pas la garantie. Seule la localisation parmi les trois options couvre la charge 1. |

La preuve de suffisance du théorème 1 projette chaque coupe de tâches sur les feuilles correspondantes, puis réutilise le routage de la note 01. Le calcul à deux sites utilise directement `TwoSites.loop_max` via `covers_iff_feasible`, sans supposer de domaine compact pour les annonces à temps strictement positifs. Les théorèmes 4 à 8, dont le calcul général des préparations à deux sites, restent à formaliser. Le changement de question à 130/23 secondes n’est pas encore vérifié par Lean.

## Première loi de compensation sur un réseau fini

[Compensation](Compensation.lean) étend le contrat aux ressources préparatoires ayant des accès fixés. Une intervention de taille $t\ge 0$ porte leurs budgets de $b$ à $b+t e$, où $b,e\ge 0$. Ici $b$ désigne le budget de préparation, distinct des débits de récupération inclus dans la fonction de service. Les besoins $G(A)$ sont les sommes des minima de préparation sur les feuilles de $A$. Les coupes $K_b(A)$ et $K_e(A)$ totalisent respectivement le budget initial et le renfort unitaire accessibles à au moins une feuille du groupe.

- `no_restoration_iff` caractérise l’impossibilité de rétablir le contrat. Elle équivaut à l’existence d’une coupe avec $K_e(A)=0$ et $G(A)>K_b(A)$.
- Dans les autres cas, `compensation_iff` et `least_reinforcement` donnent le minimum atteint

$$
t_{\min}=\max\left(\{0\}\cup\left\{\frac{G(A)-K_b(A)}{K_e(A)}\;\middle|\;K_e(A)>0\right\}\right).
$$

- `restores_iff` justifie la réduction des tâches aux cellules. `uniform_iff` restitue le contrat de la note 03 lorsque chaque ressource est une histoire datée et son budget vaut le débit commun multiplié par la durée de la phase.

Cette loi porte sur la faisabilité pour une direction de renfort donnée, avec un service terminal inchangé. Elle ne démontre ni l’équivalence de toutes les politiques futures ni une conversion universelle entre information, temps et énergie.
