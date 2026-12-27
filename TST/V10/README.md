# Preuves exploratoires des notes TST v0.10

La cible [TSTV10](../../TSTV10.lean) rassemble les preuves relatives aux quatre notes de recherche et à une première extension sur la compensation. Les 138 déclarations écrites avec `theorem` comprennent les résultats principaux, les lemmes intermédiaires et les exemples numériques exacts. Elles restent séparées de l’inventaire des 195 résultats de la v0.9.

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
| Th. 4, p. 6 | [Messages](Messages.lean) · `cell_iff`, `greedy`, `minimum_messages` | Pour deux sites, les stocks incorporent la charge. Si les intervalles sont non vides, l’algorithme glouton fournit autant de points de couverture que d’intervalles deux à deux disjoints. Ce nombre minimal de messages détermine le nombre de bits à longueur fixe. |
| Th. 5, p. 7 | [InformationGain](InformationGain.lean) · `information_gain`, `gain_strict_iff`, `refinement_gain` | L’identité (6) sépare la baisse de l’enveloppe et le reste de Bregman. Sous certificats critiques, le minimum augmente strictement si et seulement si chaque sous-cellule d’une cellule auparavant limitante perd au moins un maximum. |
| Th. 6, p. 9 | [Breakpoints](Breakpoints.lean) et [LoopPreparation](LoopPreparation.lean) · `candidate_count`, `dominate`, `minimum_work_exists` | À couplages croisés positifs et stocks non négatifs, une annonce sur la diagonale domine chaque couple d’annonces normalisées. Un minimum sur le domaine continu est atteint parmi au plus deux points par scénario et les deux extrémités. Les durées nulles sont incluses. |
| Th. 7, p. 10 | [Timing](Timing.lean) et [Location](Location.lean) · `plan_iff`, `latest`, `location_iff`, `location_deadline` | Pour deux réponses exclusives et un horizon positif, (8) équivaut à l’existence d’allocations réalisables, y compris aux dates extrêmes. Pour la localisation à débit de préparation 1, la réponse peut arriver jusqu’à 6 s à capacité 9. Sur [9,10], la capacité minimale vaut $\max(9,6+\sqrt{6+t/2})$. |
| Choix du capteur, p. 11 | [SignalTable](SignalTable.lean) et [Question](Question.lean) · `exhaustive`, `score_eq`, `optimal_iff` | Les minima continus des quatorze groupes déterminent les débits des sept bipartitions non triviales. Sur [0,10], seule 123 / 4 minimise le débit avant 130/23 s, seule 12 / 34 après. Ces deux questions sont les seules optimales à la date exacte. |
| Th. 8, p. 12 | [InformationGain](InformationGain.lean) · `family_concavity`, `robust_gap`, `robust_concavity` | Sans préparation, la concavité de la racine du seuil commun découle de la faisabilité aux extrémités et d’une borne supérieure au mélange. Pour une cellule limitante au mélange munie des certificats critiques, (9) et le critère d’égalité font intervenir les écarts aux minima et les capacités normalisées. |
| Contre-exemple, p. 12 | [PreparedThreshold](PreparedThreshold.lean) · `prepared_max`, `prepared_root`, `prepared_strict_convex`, `midpoint_loss` | Avec une unité de préparation, deux stocks égaux et des couplages croisés unitaires, la racine du maximum atteint est $(b+1/b)/2$ pour $b>1$. Elle est strictement convexe. L’écart à la corde entre 2 et 4 vaut exactement 1/48 en 3. |

La preuve de suffisance du théorème 1 projette chaque coupe de tâches sur les feuilles correspondantes, puis réutilise le routage de la note 01. Le calcul à deux sites utilise directement `TwoSites.loop_max` via `covers_iff_feasible`, sans supposer de domaine compact pour les annonces à temps strictement positifs.

**Portée des certificats.** Dans les théorèmes 5 et 8, `Network.Certified` exige un profil saturé, des temps et poids strictement positifs, la stationnarité et la normalisation. `Certified.best` en déduit la maximalité de la charge sur un réseau non vide. La construction de ces données à partir de la seule hypothèse de réseau non négatif, non nul et fortement connexe reste ouverte. La preuve de `family_concavity` est indépendante de cette construction.

**Lecture des exemples.** Dans `SignalTable`, un couple d’entiers encode les racines des stocks. Par exemple, (6,4) représente (36,16). Les cinq minima de la page 9 et les quatorze minima de la page 11 sont certifiés par des bornes sur tous les candidats de (7). Dans `Question`, les indices commencent à zéro et suivent l’ordre du tableau de la note. Les indices 3 et 1 désignent respectivement 123 / 4 et 12 / 34.

## Première loi de compensation sur un réseau fini

[Compensation](Compensation.lean) étend le contrat aux ressources préparatoires ayant des accès fixés. Une intervention de taille $t\ge 0$ porte leurs budgets de $b$ à $b+t e$, où $b,e\ge 0$. Ici $b$ désigne le budget de préparation, distinct des débits de récupération inclus dans la fonction de service. Les besoins $G(A)$ sont les sommes des minima de préparation sur les feuilles de $A$. Les coupes $K_b(A)$ et $K_e(A)$ totalisent respectivement le budget initial et le renfort unitaire accessibles à au moins une feuille du groupe.

- `no_restoration_iff` caractérise l’impossibilité de rétablir le contrat. Elle équivaut à l’existence d’une coupe avec $K_e(A)=0$ et $G(A)>K_b(A)$.
- Dans les autres cas, `compensation_iff` et `least_reinforcement` donnent le minimum atteint

$$
t_{\min}=\max\left(\{0\}\cup\left\{\frac{G(A)-K_b(A)}{K_e(A)}\;\middle|\;K_e(A)>0\right\}\right).
$$

- `restores_iff` justifie la réduction des tâches aux cellules. `uniform_iff` restitue le contrat de la note 03 lorsque chaque ressource est une histoire datée et son budget vaut le débit commun multiplié par la durée de la phase.

Cette loi porte sur la faisabilité pour une direction de renfort donnée, avec un service terminal inchangé. Elle ne démontre ni l’équivalence de toutes les politiques futures ni une conversion universelle entre information, temps et énergie.
