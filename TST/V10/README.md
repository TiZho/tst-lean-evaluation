# Preuves exploratoires des notes TST v0.10

La cible [TSTV10](../../TSTV10.lean) rassemble les preuves relatives aux onze notes de recherche et à une première extension sur la compensation. Les 672 déclarations écrites avec `theorem` comprennent les résultats principaux, les lemmes intermédiaires et les exemples numériques exacts. Elles restent séparées de l’inventaire des 195 résultats de la v0.9.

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

## Note 04 · Valeur résolutionnelle de l'information et conservation des possibilités d'action

Les neuf modules de la note ajoutent 66 déclarations, exemples et lemmes compris. Le modèle distingue l'obligation de s'arrêter en cas de danger et celle d'éviter un ordre prématuré sur voie libre. La marge est exprimée en secondes. Elle peut être négative, auquel cas le contrat conjoint est irréalisable au retard nominal. Cela ne permet pas de conclure à l'impossibilité d'un arrêt.

| Référence | Module et résultats | Hypothèses et portée |
|---|---|---|
| 4.1, p. 2–3 | [Observation](Observation.lean) · `policy_iff`, `resolves_iff`, `refinement`, `safety_only` | L'histoire inclut la réponse reçue à la date de décision. La politique témoin ordonne dès que l'histoire exclut la voie libre ou au repère. La preuve donne une condition nécessaire et suffisante et la monotonie à coût fixé. |
| 4.2, p. 4 | [Observation](Observation.lean) et [Priority](Priority.lean) · `net_value`, `gain_bounds`, `price`, `negative_value` | La valeur nette est le gain brut moins le surcoût de commande. Choisir avant dépense entre l'acquisition et l'abstention donne la partie positive de cette valeur. Deux exemples montrent l'effet négatif d'une acquisition imposée. |
| 4.3, p. 5 | [Observation](Observation.lean) et [Coverage](Coverage.lean) · `launch_iff`, `latest_launch` | Les contraintes de lancement sont indexées par les dangers dont le repère ne suffit pas à tenir l'échéance. Une absence de réponse est représentée par `none`. Si l'ensemble requis est non vide et couvert, sa date limite est atteinte sur la droite réelle. Une date limite négative exclut tout lancement à partir de zéro. |
| 4.4, p. 6 | [Priority](Priority.lean) · `priority`, `truck_dates` | Pour deux dangers, le classement est exact, y compris les égalités. Dans l'exemple, bascule à 3/10 s, égalité tardive dès 13/10 s, derniers lancements réalisables à 4/5 et 2/5 s. |
| 4.5, p. 7 | [Coverage](Coverage.lean) et [Priority](Priority.lean) · `first_dates`, `policy_iff_cover`, `add_channels`, `interactions` | Les messages binaires ont des dates fixes et sont mémorisés. Le premier résultat distinguant chaque danger suffit. Les interactions +3/5 et −3/5 s et le cas de deux bits individuellement sans effet sont calculés à partir des réponses. |
| Corollaire, p. 8 | [SharedProcessor](SharedProcessor.lean) · `program_iff_policy`, `serial_iff`, `minimum_rate` | Un programme commun sans temps mort ordonne les tâches disponibles à zéro. Un même résultat peut couvrir plusieurs dangers. Le minimum est atteint pour un catalogue fini, des dangers requis non vides et couverts, des travaux non négatifs et des échéances strictement positives. |
| Exemple, p. 8 | [ProcessorExample](ProcessorExample.lean) · `boundary`, `above`, `attained`, `jump`, `crossover` | Pour les marges dans [1/10, 9/10[, le seuil est le débit minimal d'un programme réalisant la politique causale. Il vaut 5 au point 1/10. Sa limite à droite vaut 25/4, soit +25 %. Le choix entre B et A puis B bascule à 3/20 s. |
| 4.6, p. 9–10 et 14 | [Visibility](Visibility.lean) · `stop_iff`, `blocked_iff`, `both_visible`, `nearest`, `compensation`, `feasible_speed`, `sensitivity` | Le rayon rencontre l'intérieur du rectangle ou reste visible en cas de tangence. La date d'acquisition dépend de la vitesse fixée en amont. L'équation (1) utilise la distance de freinage à décélération constante. La frontière de vitesse et les tolérances de 1/4 m et 1/2 m sont exactes. |
| 4.7, p. 11–12 | [SafetyGame](SafetyGame.lean) et [TruckGame](TruckGame.lean) · `stabilizes`, `fixed`, `stationary`, `winning_iff`, `kernel_iff_reserve`, `truck_examples` | Sur un ensemble fini d'états d'information suffisants, le noyau est le plus grand invariant. Une politique stationnaire suffit face à toutes les issues. Pour le jeu réduit et une réponse fiable avant le repère, l'appartenance au noyau équivaut à une marge positive ou nulle. Le silence admis fait perdre le contrat à 9 m/s. |
| 4.8, p. 13 | [Latency](Latency.lean) · `serial_target`, `composition`, `correlated`, `collective_failure_interval`, `queue_repair`, `worst_queue` | Sans solution commune au repère, les délais de série s'ajoutent. Le produit des intervalles autorise tous les plafonds simultanément. Pour un ensemble corrélé, on prend le supremum conjoint. Dans l'exemple, conformité locale et rupture collective coexistent pour les débits de [75,100[. La garantie sur toute la file exige 120. |

### Comment lire les preuves

- **Histoires.** Dans `Policy`, la voie libre est le monde `none`. La politique est une date d'ordre par monde, soumise à une contrainte de causalité à tout instant réel. On peut toujours émettre l'ordre au repère sur voie libre dans la politique témoin. Les dates de séparation, tronquées au repère, doivent satisfaire `Dates`. Leur construction pour les canaux binaires finis est prouvée dans `Coverage`.
- **Ordonnancement.** La somme de (7) est indexée par les échéances des dangers. La tâche choisie entre dans la somme à la première échéance qu'elle doit satisfaire, une seule fois grâce à l'image d'un ensemble fini. La preuve construit des clés lexicographiques qui départagent les échéances égales par l'ordre du catalogue. Les codes 0, 1 et 2 désignent A, C et B. Les exemples de délais fixes et ceux du processeur partagé emploient des hypothèses de disponibilité différentes.
- **Portée physique.** Les positions, la loi de freinage, les coûts en secondes et les issues du jeu sont des données de modélisation. Le jeu représente directement la voie libre par un succès avec poursuite jusqu'au repère. L'état de silence impose d'attendre ce repère. Les preuves ne certifient ni des capteurs réels ni le comportement d'un véhicule ou d'un simulateur. La note PDF, antérieure à cette formalisation, reste inchangée.

## Note 05 · Géométrie de la résolvabilité

La note ajoute 84 déclarations `theorem` dans 16 modules. Le tableau distingue les dix théorèmes numérotés des lemmes, des extensions et des applications. Les résultats généraux appartiennent à `TST.V10.Frontier`. Les exemples utilisent `TwoSites`, `Processor` et `Grid` dans `TST.V10`.

### Résultats généraux

| Référence | Module et résultats | Hypothèses et portée |
|---|---|---|
| 5.1, p. 2 | [Certificates](Certificates.lean) · `incidence`, `policies` | La correction et la complétude pour l'existence donnent l'union des domaines. L'égalité des ensembles de politiques requiert la représentation de chaque politique admissible. |
| 5.2, p. 3 | [Certificates](Certificates.lean) · `free_disposal`, `minimal_upper`, `frontier` | Dans un ordre partiel, les besoins minimaux d'une famille finie engendrent la région supérieure et appartiennent à toute famille génératrice. |
| 5.3, p. 4 | [CostLimits](CostLimits.lean) et [ActiveSlopes](ActiveSlopes.lean) · `cost_mono`, `cost_lsc`, `closed_budget`, `left_limit`, `variation` | Chaque coût est continu et non décroissant sur son intervalle fermé. La région est fermée, le minimum est semi-continu inférieurement et continu à gauche en tout point positif. Sur une famille fixe non vide, son écart est borné par le maximum des écarts. |
| 5.4, p. 5 | [CostLimits](CostLimits.lean) et [Certificates](Certificates.lean) · `right_limit`, `jump_iff`, `infinite_jump`, `same_price` | La limite à droite retient les plafonds strictement supérieurs et évalue les coûts au seuil. À coût initial fini, le saut est strict exactement quand tous les optima disparaissent. |
| 5.5, p. 6 | [ActiveSlopes](ActiveSlopes.lean) · `slopes`, `unique_stable`, `gap_stable` | À catalogue fixe et fini, les dérivées à droite et à gauche sont le minimum et le maximum des dérivées actives. L'unicité locale et la borne stricte en fonction de l'écart de coût sont prouvées séparément. |
| 5.6, p. 9 | [RemovalRank](RemovalRank.lean) · `rank_le`, `rank_sorted`, `exhausted`, `loss_mono` | Après au plus k retraits directs, le budget doit couvrir au moins k+1 candidats. Dans une liste triée, le coût de rang k+1 porte l'indice Lean k. Les égalités et l'épuisement du catalogue sont inclus. Avec `same_price`, la monotonie du coût garanti donne celle du surcoût à prix nominal inchangé. |
| 5.7, p. 10–11 | [ShockCost](ShockCost.lean) · `duality`, `strict_observation`, `worst_limit`, `robust_jump` | La condition de budget est équivalente à une marge strictement supérieure au poids autorisé. Le maximum sur les chocs commute à la limite à droite. Appliquer le test au budget initial donne le critère du saut robuste. |
| 5.8, p. 12 | [ReserveRay](ReserveRay.lean) · `deficit_le`, `reserve_le`, `attained_reserve`, `scalar_reserve` | La direction du renfort est non négative. Une coordonnée bloquée peut rendre la compensation impossible. L'intensité est commune à tous les chocs. Dans le cas scalaire, elle est la partie positive du déficit, avec conservation de l'infini. |
| 5.9, p. 13 | [InterfaceCost](InterfaceCost.lean) · `composition`, `common_label`, `no_premium` | Les deux catalogues ont déjà subi le même choc. L'interface est entièrement décrite par l'égalité des étiquettes et les coûts s'additionnent. Le prix du parent égale la somme des minima finis si et seulement si une paire optimale est compatible. |
| 5.10, p. 14 | [Restoration](Restoration.lean) · `residual`, `repaired`, `repair_iff`, `repair_price`, `finite_repair` | Les coupes minimales du catalogue intact suffisent. Les poids sont non négatifs. Les réparations précèdent le prochain choc et les composants réparés peuvent de nouveau tomber en panne. La restauration a un prix fini exactement lorsque le système intact tient la garantie. |

### Extensions et applications

- **Famille compacte, p. 5.** [CompactFrontier](CompactFrontier.lean) construit le minimum par son test pour chaque budget réel. `compact_limit` prouve que le minimum sur l'adhérence des survivants est la limite à droite, sous continuité du plafond et continuité conjointe du coût sur son domaine. La croissance du coût est inutile ici.
- **Plusieurs paramètres, p. 7–8.** [LocalFrontier](LocalFrontier.lean) prouve `local_test` dans un espace topologique et `ray_limit` pour les contraintes affines le long d'un rayon. [TangentSwitch](TangentSwitch.lean) reprend `loop_iff` de la note 02 pour les deux couplages et la formule exacte du renfort uniforme.
- **Pertes successives, p. 15.** [CutErosion](CutErosion.lean) prouve l'identité de perte de réserve et son encadrement pour une famille non vide de coupes, lorsque la perte supplémentaire est disjointe des pertes antérieures.
- **Véhicule, p. 16–17.** [ProcessorLoss](ProcessorLoss.lean) repart du programme série de la note 04 et exclut les traitements indisponibles des témoins autorisés. `protected_iff` prouve (11) sur les deux régimes. Au seuil de 1/10 s, `protected_jump` établit le minimum 25/4, la limite à droite 50/7 et la hausse de 1/7. Le résultat nominal figure dans [ProcessorExample](ProcessorExample.lean).
- **Alimentation exclusive, p. 18–19.** [GridLoss](GridLoss.lean) applique `worst_limit` aux supports avec et sans dépendance commune. Au seuil, le prix garanti est 11 dans les deux cas. À droite, les limites sont 50 et 12. [GridRepair](GridRepair.lean) établit la marge de chaque sous-ensemble réparé après les pertes de a et r, puis les dépenses minimales 3 et 7 pour le retour nominal et la tolérance à une nouvelle perte.
- **Répartition divisible, p. 20.** [GridDispatch](GridDispatch.lean) prouve les deux seuils pour toute charge entre 0 et 6/5, avec allocations réelles. La continuité en 1 et la bascule à un supplément de 1/39 découlent de ces formules.
- **Diagnostic, p. 21.** [RemovalRank](RemovalRank.lean) relie un décodeur à une couverture finie dans `code_iff`. Le théorème `bits` établit le nombre minimal de réponses et le critère de longueur binaire fixe si une couverture existe.

### Conventions et limites

`WithTop ℝ` représente les coûts et les marges, avec le minimum vide égal à l'infini. Les sauts sont décrits par la valeur au seuil et la limite à droite, ce qui évite de soustraire deux infinis. Les budgets et les coûts des applications restent exprimés dans leurs unités respectives.

Le résultat robuste suppose un choc observé avant le choix du certificat. `strict_observation` donne un exemple où ce choix adaptatif réussit alors qu'aucun engagement fixe ne convient. Une information partielle impose de justifier la politique commune à chaque réponse du diagnostic. La validité du catalogue, les délais, les supports et les capacités physiques relèvent du modèle. La formalisation ne constitue pas un essai sur un véhicule ou un réseau réel. Les figures et les énumérations numériques du script de la note restent des contrôles séparés.

## Note 06 · Cyberrésilience tensionnelle

Les 13 modules de la note ajoutent 80 déclarations `theorem`, dont les lemmes et les applications. Les résultats généraux sont dans `TST.V10.Trust` et la maquette de virements internes dans `TST.V10.Bank`. Les dix théorèmes numérotés et leurs hypothèses sont repérés ci-dessous. Le PDF exploratoire, antérieur à ces preuves, reste inchangé.

### Information, temps et interventions

| Référence | Module et résultats | Hypothèses et portée |
|---|---|---|
| 6.1, p. 5 | [CommonPolicy](CommonPolicy.lean) · `common_iff`, `possible_iff`, `operational`, `triangle` | La décision dépend du seul message. Elle doit convenir à tous les mondes compatibles. Les cellules peuvent se recouvrir. Les messages impossibles ne contraignent pas le choix pour un catalogue non vide. La disponibilité opérationnelle découle de la validité sous l'hypothèse explicite de correction. |
| 6.2, p. 6 | [CommonPolicy](CommonPolicy.lean) et [PolicyThresholds](PolicyThresholds.lean) · `refine_policy`, `refined_budget` | Chaque cellule fine possible est incluse dans une cellule grossière. Si les décisions restent valides, la garantie subsiste. À coûts identiques le budget minimal ne croît pas. |
| 6.3, p. 7–8 | [Obstruction](Obstruction.lean) · `margin_iff`, `cut_failure`, `obstruction_identity`, `obstruction_size` | Le seuil obtenu par les premières invalidations de chaque décision égale le minimum des poids maximaux des obstructions minimales. La garantie au niveau k exige un seuil strictement supérieur à k. Une obstruction minimale contient au plus autant de mondes qu'il y a de décisions. |
| 6.4, p. 9 | [PolicyThresholds](PolicyThresholds.lean) · `budget_le`, `partial_duality`, `lost_guarantee`, `observed_shock` | Le maximum sur les messages possibles du minimum par décision du pire coût compatible caractérise tout budget réel suffisant. La perte de garantie s'exprime par le franchissement du seuil, même sans hypothèse sur le coût nominal. Une observation révélant exactement le choc redonne la dualité de la note 05. |
| 6.5, p. 10–11 | [PolicyThresholds](PolicyThresholds.lean) · `latest_iff`, `wait_or_commit` | Les dates limites intègrent déjà le budget et la validité. La réponse peut arriver exactement à la dernière date. L'option immédiate et le diagnostic retardé sont comparés par leurs marges disponibles. |
| 6.6, p. 12 | [TimedReserve](TimedReserve.lean) · `intensity_iff`, `reserve_iff`, `least_reserve` | Pour un lot positif, des débits positifs et des directions non négatives, le minimum fini est atteint. Le temps productif nul ou négatif, la direction bloquée et l'absence de choix commun sont inclus. |
| 6.7, p. 13 | [Equipment](Equipment.lean) · `avoids_failure`, `restoration`, `finite_iff` | Chaque politique déjà qualifiée est disponible si son support est acheté. Pour des coûts non négatifs, le prix minimal des supports est celui des achats échappant à tous les échecs maximaux. Les équipements supplémentaires restent facultatifs. |
| 6.8, p. 14 | [Equipment](Equipment.lean) · `interaction_iff` | Pour tout indicateur monotone de succès, la différence croisée prend les valeurs −1, 0 et 1. Les deux valeurs extrêmes caractérisent les interventions substituables ou complémentaires au seuil choisi. |
| 6.9, p. 17 | [Reinforcement](Reinforcement.lean) · `conservation` | Le jeu de la note 04 est réutilisé avec des états d'information suffisants. Le noyau se stabilise en au plus autant d'étapes que d'états. Il caractérise la victoire contre toutes les suites admises et admet un choix stationnaire. |
| 6.10, p. 18 | [Reinforcement](Reinforcement.lean) · `reinforce_iff`, `rank_iff`, `descends`, `preserve` | Une stratégie causale peut atteindre le noyau supérieur dans le délai donné si et seulement si l'état appartient à la couche correspondante. Le premier rang est le délai minimal. L'inclusion des prédécesseurs assure le maintien du niveau inférieur. |

### Cas bancaire et contre-épreuves

- **Décisions et calendrier, p. 4–12.** [BankPolicy](BankPolicy.lean) et [BankDeadlines](BankDeadlines.lean) modélisent toutes les parties de trois voies et les décisions après observation. À coût d'exploitation maximal de 4, les seuils de première rupture valent 3, 2 et 1 avec information complète, bit sur A et absence de distinction. Les dates limites sont respectivement de 1 minute pour deux pertes avec rapport complet et de 3 minutes pour une perte avec le bit. Si le bit arrive à 4 minutes, le supplément minimal de B est de 150/7 ordres par minute.
- **Équipements, p. 14.** [BankInvestment](BankInvestment.lean) déduit des conditions de service les formules de succès de tous les achats, les coûts minimaux de 5 et 9 points, les deux signes d'interaction et les niveaux des six états. Les points d'équipement sont distincts du coût d'exploitation.
- **Silence, p. 15.** [BankSilence](BankSilence.lean) établit (8) pour un poids réel du silence. Avec des poids conjoints, deux mondes silencieux de poids au plus 1 rendant respectivement A et B invalides suffisent à ramener le seuil à 1 ou moins.
- **Stock, p. 3 et 16.** [BankQueue](BankQueue.lean) traite séparément la variante divisible. Le bilan (1) requiert une sortie strictement positive. La récurrence (9) donne 600 ordres reportés en quatre fenêtres. Le débit de 1 200/7 stabilise le stock. À 200, la première résorption complète intervient après trois fenêtres.
- **Transition, p. 19–20.** [BankGame](BankGame.lean) établit les deux noyaux et le minimum de trois fenêtres depuis S. Le report indéfini ou l'expiration possible en G excluent tout délai garanti depuis S. [BankRecovery](BankRecovery.lean) relie le noyau supérieur au renfort de C. Pour un retard supplémentaire d'une minute, le seuil est 40/3 ordres par minute.
- **Préparation, p. 21.** `preparation_iff` dans [TimedReserve](TimedReserve.lean) prouve (11) pour des réponses possibles, un besoin et un plafond non négatifs par voie. La somme porte sur l'image du décodeur, donc chaque voie est comptée une seule fois. `advance` dans [BankRecovery](BankRecovery.lean) donne une minute réutilisable sur B pour le cas chiffré.

### Interprétation et limites

Les coûts et les seuils utilisent `WithTop ℝ`, les dates `WithBot ℝ`. L'infini positif représente notamment un minimum vide. Le jeu considère l'accès au noyau supérieur comme la fin de la phase de transition. La politique de conservation prend ensuite le relais. Les hypothèses sur les voies, les observations, les droits, la validité des écritures, les débits et les transitions sont des données de la maquette. La formalisation n'atteste aucune sécurité d'exploitation ni conformité d'une banque réelle. Les tests numériques du dossier de publication sont indépendants du build Lean.

## Note 07 · Algèbre causale et composition hiérarchique

Les 17 modules de cette note contiennent 91 déclarations explicites avec `theorem`. Elles incluent les étapes des dix démonstrations, des corollaires et les applications. La première lecture conseillée est [ProfileLoss](ProfileLoss.lean), puis [ClosedTests](ClosedTests.lean) et [ProfileGame](ProfileGame.lean).

| Référence | Modules et résultats | Portée de la preuve |
|---|---|---|
| 7.1, p. 4 | [CausalOrder](CausalOrder.lean) · `bring_forward`, `confluence`, `same_continuations` | À configuration sans conflit fixée, la garde peut refuser une transition. L'échange n'est exigé qu'aux préfixes accessibles. Si un ordre est exécutable, tout ordre linéaire respectant les causes conduit au même état augmenté. |
| 7.2, p. 5 | [CausalReserve](CausalReserve.lean) · `prefix_iff`, `capacity` | Les idéaux sont exactement les préfixes réalisables d'ordres topologiques. Pour des incréments réels fixés et des mises à jour atomiques, leurs deux extrema caractérisent la réserve et le plafond nécessaires pour tous les ordres. |
| 7.3, p. 6 | [PlanObstruction](PlanObstruction.lean) · `survives_iff`, `plan_duality`, `small_cover` | Un indice désigne une politique complète déjà causale. Le maximum des premiers échecs égale le minimum des hauteurs des couvertures de toutes les politiques. À seuil fini il suffit d'au plus un scénario par politique. Le minimum vide vaut l'infini. |
| 7.4, p. 8 | [ProfileJoin](ProfileJoin.lean) et [ProfileTree](ProfileTree.lean) · `flat_node`, `exact_node`, `prune`, `regroup` | Un certificat `Exact` relie la table détaillée et l'interface réduite. La feuille, le raccordement avec élimination des variables privées et l'élagage avec témoins préservent ce certificat. Deux réductions de la même table donnent les mêmes réponses. |
| 7.5, p. 10 | [ProfileLoss](ProfileLoss.lean) et [ProfileFrontier](ProfileFrontier.lean) · `loss_le`, `witness`, `exact_loss`, `all_contexts` | Pour chaque règle source, un même remplacement doit couvrir tous les ports. La pire perte orientée est atteinte par le complément au plafond de la règle la plus coûteuse à remplacer. Deux familles ont les mêmes réponses à tous les tests pondérés exactement quand leurs profils maximaux coïncident. |
| 7.6, p. 11 | [ProfileLoss](ProfileLoss.lean) et [ProfileJoin](ProfileJoin.lean) · `triangle`, `join_bound`, `project_bound` | La perte vérifie l'inégalité triangulaire. Un raccordement donne au plus la somme plafonnée des deux pertes. Une projection seule n'augmente pas la perte. |
| 7.7, p. 12–13 | [ClosedTests](ClosedTests.lean) et [ProfileGame](ProfileGame.lean) · `restricted_iff`, `predecessor`, `kernel_transfer`, `basin_transfer`, `policy_transfer` | L'équation (9) est démontrée pour toute borne entière. Il suffit de tester les seuils pris par les coordonnées des profils. Le jeu réutilise `SafetyGame.Game` et les stratégies causales de la note 06. La perte uniforme décale les niveaux une seule fois, à délai inchangé. |
| 7.8, p. 15 | [Urgency](Urgency.lean) · `serves_iff`, `code_exists`, `symbols`, `questions` | Le critère de taille des classes donne le nombre minimal de symboles, y compris sans urgence possible. Sur le chemin des réponses négatives, le nombre minimal de questions locales est le nombre de sites vulnérables diminué du nombre de places, borné à zéro. |
| 7.9, p. 16 | [ReportTree](ReportTree.lean) · `bundle_counts`, `fusion_counts`, `counts_iff`, `hierarchy` | Induction sur l'arbre des sources, paires et liaisons. Une arité supérieure se décompose en paires avant fusion. Les effectifs indexés par symbole avec défaut distingué décrivent exactement les résumés réalisables. Une remontée déterministe garantit le service si et seulement si chaque classe d'un résumé réalisable tient dans les places disponibles. |
| 7.10, p. 18 | [CollectiveRank](CollectiveRank.lean) · `fill_largest`, `choose_window`, `finish_iff`, `deadline` | Le contrôleur active les plus grands rangs positifs. Quand le ralentissement simultané est possible, le délai minimal est le maximum du rang individuel maximal et du plafond du travail total divisé par le nombre d'équipes. |

### Applications et contre-épreuves

- **Système ouvert et système fermé, p. 13.** [ProfileSeparation](ProfileSeparation.lean) prouve `separation`. Les valeurs des deux catalogues coïncident pour toute cible du jeu fermé. Un test pondéré donne pourtant 5 contre 4. La perte exacte vaut 1.
- **Deux centres, p. 2, 14 et 19.** [BankPriority](BankPriority.lean) utilise les mondes, voies, délais et coûts de la note 06. `two_centres` caractérise la garantie sous deux pertes cumulées sur les deux centres. Une préalerte binaire antérieure à la réservation ou un renfort suffisant sur une seule voie C donne cette garantie. Pour une minute de décalage, le supplément minimal sans préalerte est de 40/3 ordres par minute. Trois pertes concentrées sur un centre excluent la garantie.
- **Neuf centres, p. 17.** [NineSites](NineSites.lean) raisonne sur les six urgences des paires et les trois sites silencieux. Le défaut du relais est numéroté zéro. `overload` et `sharp` donnent une plus grande classe optimale de quatre pour trois priorités. `relay_repair` et `pair_repair` exposent les deux codages qui ramènent le maximum à trois.
- **Transition bancaire, p. 19.** [BankSites](BankSites.lean) et [BankComposition](BankComposition.lean) déduisent les prédicats du jeu de la validité et de la durée des voies. `network_deadline` relie la condition sur le débit ou l'information à l'existence d'une stratégie de renforcement dans le délai. `windows` donne 72 minutes avec une équipe et 36 avec deux, sous préalerte fiable et fenêtres de douze minutes.

### Hypothèses et limites

Les tests pondérés sont entiers et plafonnés. La situation d'échec est `none`. En 7.4, le raccordement est paramétré par les projections d'une affectation commune vers les deux ports. Les incompatibilités ont le coût plafond. L'appelant doit justifier que les tables décrivent toutes les exécutions, que les règles sont conjointement autorisées et que les causes partagées sont décomptées une seule fois. Le certificat se construit par étapes à chaque nœud. Il ne valide pas automatiquement la traduction d'un réseau externe.

Les noyaux supposent des états d'information suffisants et un budget de choc renouvelé à chaque fenêtre. L'arbre de messages suppose au plus une demande urgente, des places interchangeables et aucun autre canal. Les chiffres bancaires sont fictifs. L'existence des témoins mathématiques ne garantit ni la rapidité d'une synthèse de politiques ni la qualification physique des voies.

## Note 08 · Granularité tensionnelle adaptative et frugalité de représentation

Les cinq lots couvrent les douze énoncés numérotés de la note dans les modèles ci-dessous. Les 85 déclarations supplémentaires incluent les lemmes et les applications. Pour suivre le cas industriel de bout en bout, commencer par `Workshop.signal_prices` et remonter à `Thermal.critical` pour la faisabilité puis à `Block.optimum` pour la minimalité.

| Lot et pages | Fichiers et preuves | Portée |
|---|---|---|
| A · 8.1, p. 4 | [ModeInvariant](ModeInvariant.lean) · `conservation` | L’état est le couple du mode et de l’information suffisante. L’action comprend la destination et le protocole de transition. Le prédicat de sûreté couvre toute la transition. Le théorème de la note 06 donne stabilisation finie, équivalence entre victoire causale et appartenance au noyau, et sélection stationnaire. |
| A · 8.2, p. 5 | [ModeInvariant](ModeInvariant.lean) · `uniform_switch`, `interleaving` et [SwitchCredit](SwitchCredit.lean) · `finite_iff`, `least_credit` | Les profils de 7.7 sont comparés au même invariant. La règle témoin tient pour toute suite de modes autorisés. Pour une réserve reportée sans plafond, le crédit minimal est le supremum des débits nets sur les chemins finis. Avec sommets finis et débits majorés, il est fini exactement en l’absence de circuit accessible à débit net positif. Le chemin vide et tous les préfixes sont inclus. |
| A · 8.3, p. 6 | [ModeInvariant](ModeInvariant.lean) · `table`, `conditional_gain`, `refine_gain`, `decisive` | Premier poids d’échec entier. Une commande par message réalise le seuil robuste. Les cellules peuvent se recouvrir. La monotonie utilise une mesure gratuite, avec les mêmes commandes disponibles. |
| B · 8.4, p. 7 | [ThermalDeadline](ThermalDeadline.lean) · `peak_iff`, `deadline`, `last_start`, `band` | Les deux côtés chauds possibles, les erreurs, les chocs et les pentes admissibles donnent les seuils réels exacts. Sans localisation la commande doit être constante. Lorsque le suivi simplifié échoue, l’inégalité de démarrage est stricte. La dernière date entière découle du plafond. |
| B · 8.5, p. 8 | [ThermalDeadline](ThermalDeadline.lean) · `preparation`, `least_work`, `critical` | Travail fractionnable en cycles entiers. La quantité restante doit tenir entre alerte et échéance. À 72 °C et au niveau 2, seul un départ au cycle 0 ou 1 convient. À la date 2, une unité déjà calculée suffit et zéro échoue. |
| C · 8.6, p. 9–10 | [BlockPolicy](BlockPolicy.lean) · `late`, `track`, `optimum` et [BlockPrices](BlockPrices.lean) · `constant_price`, `cheaper`, `too_late` | Un bloc obligatoire, contigu, de longueur connue. La preuve minore toute stratégie sur le début le plus tardif et construit deux stratégies réalisables. Le gain est strict exactement quand les économies sur les lots ordinaires dépassent le prix de l’aller-retour. |
| C · 8.7, p. 11 | [BlockPrices](BlockPrices.lean) · `variable_price`, `ten_lots` et [WorkshopProtocol](WorkshopProtocol.lean) · `protocol`, `signal_prices` | L’achat est facturé même si le bloc commence, la préparation seulement en cas d’abandon. Le minimum des deux précautions à chaque date donne l’optimum conjoint. Les options de la maquette sont aussi déduites des contraintes thermiques. |
| C · 8.8, p. 12 | [ModeBellman](ModeBellman.lean) · `finite_price`, `markov`, `minimax`, `feasible` | Horizon fini, actions et issues finies. Le coût terminal peut imposer le retour ou la continuation. La valeur de Bellman est le minimum des coûts au pire cas des stratégies dépendant de l’histoire. Une règle dépendant du temps et de l’état suffit. La valeur est finie exactement quand le contrat est réalisable. |
| D · 8.9, p. 13 | [ModeStability](ModeStability.lean) · `amortized`, `count`, `dwell` | La variation totale de la trace borne le nombre de changements, hors retour terminal. Avec des variations par pas bornées, le franchissement des deux seuils impose une durée minimale. |
| D · 8.10, p. 14–15 | [BranchLoad](BranchLoad.lean) · `minimal`, `schedule`, `rate_iff` | Les demandes sont connues dès le départ. L’union des chemins donne les tâches indispensables. La famille des inégalités de débit à chaque échéance est nécessaire et suffisante, y compris sans demande. L’ordre construit utilise la première échéance concernée puis la numérotation topologique. |
| E · 8.11, p. 16–19 | [DecisionCodes](DecisionCodes.lean) · `code_iff`, `service_loss`, `incidence` | Un code de taille au plus m existe si et seulement si m commandes au plus couvrent toutes les situations. La perte est celle de 7.5. Toute table d’incidence se traduit en une instance de décision à précision nulle. |
| E · 8.12, p. 20 | [PhaseMemory](PhaseMemory.lean) · `hit`, `replay`, `distinguish`, `least_symbols`, `refresh` | Le temps du premier passage en phase zéro, tronqué à l’horizon, réalise la borne de min(T+1,n) symboles. L’injection des suites distinctes donne la borne inverse. Un bit suffit par décision quand une nouvelle lecture est permise. |

### Applications et extensions finies

- **Supervision de dix lots.** Dans le modèle de [BlockPolicy](BlockPolicy.lean), `n` désigne le nombre de lots ordinaires et `B` le coût de tout le bloc détaillé. Les menus sont indexés en ordre chronologique inverse. Le mode initial est choisi avant le premier signal et le retour est facturé. Le choix au nœud est commun aux deux issues avant observation. Les décisions ultérieures peuvent utiliser l’information acquise. Pour huit lots ordinaires et deux lots critiques, les prix minimaux garantis sont 22 avec alerte à 1, 38 avec alerte à 2 et préparation et 50 sans préparation à 2. Le tarif alterné avec choix entre observation et préparation donne 34. Ces montants portent sur la supervision à niveau de service fixé.
- **Stabilité et partage.** [WorkshopLoad](WorkshopLoad.lean) démontre que six changements et deux changements peuvent coûter autant, soit 34 unités. Deux diagnostics du même groupe demandent quatre tâches et un débit de 1. Deux diagnostics sur des branches distinctes demandent cinq tâches et un débit de 5/4. Une fin à 4 respecte le contrat thermique à 71 °C, une fin à 5 le viole.
- **Complexité minimale.** [ModelCatalogue](ModelCatalogue.lean) établit l’atteinte du prix fini, sa monotonie, ses paliers et la borne de composition à partir de 7.6. [CodeThresholds](CodeThresholds.lean) démontre les paliers de trois, deux puis un symbole du tableau de la page 18, et la disparition du dernier palier au niveau 2.
- **Codage conjoint.** [JointSymbols](JointSymbols.lean) démontre les minima de deux, trois et huit symboles pour une, deux et quatre machines dans le modèle produit. Le mot reçu désigne les situations exclues par les commandes spécialisées. La borne inférieure procède par tranches. Le noyau Lean vérifie que les huit mots proposés couvrent les 81 situations. [PhaseMemory](PhaseMemory.lean) traite séparément le seuil de quatre à cinq symboles pour la machine périodique à six phases.

### Hypothèses et limites

L’état d’information doit rendre compte des obligations, des retards et des corrélations pertinentes. Le modèle thermique suppose un côté chaud fixe, un côté froid sûr et une identification fiable. L’optimum du bloc suppose des alertes fiables, une remise en état commune, des frais de changement sans durée supplémentaire et un seul épisode. Le calendrier du bloc est un arbre spécialisé. La récurrence générale de 8.8 fait l’objet d’une preuve indépendante.

La réduction finie de 8.11 est formalisée. La classification NP-complète avec encodage et temps de calcul, le corollaire asymptotique de couverture fractionnaire (13) et le passage aux catalogues compacts infinis restent hors de ce lot. Les transpositions à la robotique et à l’inférence de la page 21 restent des pistes d’application. Les preuves ne mesurent aucune économie énergétique sur matériel.

## Note 09 · Réserves causales et anticipation collective sous information partielle

Les 69 déclarations de cette note couvrent les cinq lots proposés à la page 28. Une déclaration peut être un lemme, un résultat principal ou un exemple. Les modèles finis utilisent des volumes réels divisibles. Les hypothèses propres aux tâches entières et au choix de voies sont explicites.

### Réserve minimale et valeur d’une information

| Référence | Module et résultat | Portée |
|---|---|---|
| 9.1, (1) et (2) | [ReserveSimplex](ReserveSimplex.lean), [ReserveDual](ReserveDual.lean) · `support`, `weak`, `strong` | Le minimax de Sion donne deux témoins de même valeur, un plan réalisable et un certificat optimal. Les capacités et les prix peuvent être nuls. |
| 9.2, (3) | [ReserveAccess](ReserveAccess.lean) · `terminal` | Pour une fenêtre par message, le minimum atteint est le maximum pondéré sur les prix de messages dans [0,1]. |
| 9.2 et 9.7, (4), (5), (14) et (15) | [ReserveBranch](ReserveBranch.lean), [ReserveHierarchy](ReserveHierarchy.lean), [ReservePrefix](ReservePrefix.lean) | `bestCut` traite les groupes non vides. `feasible` construit un partage causal des budgets. `optimum` ajoute la coupe vide. Avec des capacités aux feuilles seulement, `prefix_optimal` vérifie chaque chemin et le coût total du placement par préfixes. |
| 9.3, (6) et (7) | [ReserveFrontier](ReserveFrontier.lean) · `frontier`, `rateFrontier` | Tester tous les certificats suffit. Pour le stock affecté, prendre comme demande le travail restant et comme capacité le produit du débit par la durée. L’inversion du débit sépare les groupes sans durée des rapports à dénominateur positif. |
| (8) | [ReserveBits](ReserveBits.lean) · `largeGroup`, `balanced`, `budget`, `bits` | À nombre de classes fixé, la répartition équilibrée minimise la pire coupe. Les seuils de la maquette à huit destinations sont 14, 9, 2 et 0. |
| 9.4, (9) et (10) | [ReserveAccess](ReserveAccess.lean) · `access`, `exactPrice` | Un plafond par tâche borne le travail anticipé. Le dual à pénalité atteint le minimum. Il existe même un optimum dont tous les prix de messages sont au plus 1. |
| Paires, p. 11 | [ReserveChoices](ReserveChoices.lean) · `pairs_min`, `binary_cut`, `triangle` | La somme symétrique sur les deux extrémités donne le minimum n/2. Le maximum de l’expression de coupe k − k(k−1)/2 vaut 1. Sur le triangle, le minimum fractionnaire vaut 3/2. |
| 9.5, (11) et (12) | [ReserveChoices](ReserveChoices.lean) · `exclusive`, `simultaneous` | Le premier résultat construit le partage optimal des deux demandes exclusives. Le second calcule la synergie simultanée quand les trois déficits sont actifs. |
| 9.6, (13) | [ReserveDecay](ReserveDecay.lean) · `rearrange`, `cutoff`, `optimum` | En temps continu, la production la plus tardive maximise la réserve effective à volume donné. Le critère de faisabilité et le minimum logarithmique sont démontrés pour un débit maximal et un taux de péremption strictement positifs. Le temps est mesuré depuis la révélation vers le passé. |
| (16) et (17) | [ReserveOrder](ReserveOrder.lean) · `lower`, `universal`, `family`, `rank`, `gap` | Dans le modèle agrégé, chaque classe touche une famille au moins et l’ensemble des classes couvre toutes les familles. Les plans atteignent les deux extrêmes. L’écart est calculé exactement, avec les exemples 2 contre 5 et 2 contre 8. |
| (18) | [ReserveFrontier](ReserveFrontier.lean) · `reinforce` | À partir des deux optima duaux, l’économie est un minimum atteint. Pour un renfort positif, elle est strictement positive si et seulement si chaque certificat optimal initial sollicite le renfort. |
| (19) et 9.8 | [ReserveChoices](ReserveChoices.lean) · `menu`, `indivisible`, `divisible_choice` | Le minimum sur une famille finie non vide de tables admissibles est atteint si chaque coût l’est. Les deux variantes sur les arêtes sont équivalentes à la couverture de sommets sous budget. |
| (20) et (21) | [ReserveCommon](ReserveCommon.lean), [ReserveComposition](ReserveComposition.lean) · `moduleLaw`, `composition`, `interchangeable` | Le résumé signé se calcule avec une charge supérieure à la somme des capacités. Il détermine tous les coûts sous charge commune et se compose au parent. L’exemple mixte donne 5/2. |

### Lecture des modèles et limites

Dans `Anticipation`, les indices sont les tâches, les mondes et les fenêtres. La matrice H indique les fenêtres rencontrées dans chaque monde. Le plan choisit un seul vecteur par fenêtre, identique pour toutes ses continuations. La demande vaut zéro hors support. Pour H positive ou nulle, `supported` construit un optimum dual nul hors des demandes utiles. Pour (20), les prix sont unitaires et H est majorée par 1. Le résultat vaut aussi quand les supports internes se croisent. L’exemple `targeted` montre pourquoi l’égalité des résumés ne garantit rien pour une demande limitée à une branche.

L’arbre d’inclusion est fourni. Les coupes y sont encodées par les sous-arbres touchés et les plans par les travaux communs différés et les budgets propres aux enfants. La grille utilise directement la charge privée résiduelle par classe D = m(u − L). La construction de l’arbre depuis des supports bruts et les traductions automatiques entre le programme général, l’arbre et la grille restent à formaliser. Les preuves de réduction ne comprennent ni l’encodage binaire ni le décompte polynomial des opérations. Le solveur Python, les approximations des dates critiques et les gains sur matériel restent extérieurs à l’audit Lean.

## Note 10 · Géométrie multidirectionnelle des réserves tensionnelles

Cette étape ajoute 59 déclarations écrites avec `theorem` dans 14 modules. Le décompte inclut les lemmes et les exemples. Les cinq théorèmes principaux de la note sont traités sous les hypothèses indiquées ci-dessous.

### Du coût individuel à la couverture commune

| Référence | Déclarations et portée |
|---|---|
| 10.1, (2) | [ReserveProjection](ReserveProjection.lean) · `step`, `projection` éliminent les variables non négatives une par une en combinant leurs bornes inférieures et supérieures. [ReserveCatalogue](ReserveCatalogue.lean) · `catalogue`, `strong` donnent une famille finie de tests de faisabilité, une famille finie non vide de certificats de prix et l’atteinte du prix dual en cas de faisabilité. |
| 10.1, paramétrage | [ReserveParametric](ReserveParametric.lean) · `parametric` donne un maximum fini de formes affines, continu et convexe, croissant pour une matrice de demandes positive ou nulle. L’enveloppe ne décrit le coût que si les tests de faisabilité passent. La loi (3) reste celle de [ReserveCommon](ReserveCommon.lean), note 09. |
| (4) et (7) | [CollectivePrice](CollectivePrice.lean) · `joint_iff`, `joint_price`, `commonWorst` caractérisent la couverture par les maxima des lignes et l’existence d’un seul futur aussi coûteux que l’ensemble. [CollectiveWitness](CollectiveWitness.lean) · `witness_iff` traite toute sélection non vide. Elle conserve le prix exactement quand elle rencontre les maxima de toutes les lignes positives d’au moins un certificat optimal. |
| 10.2, (5) | [FlexibilityGap](FlexibilityGap.lean) · `known`, `small`, `separation` comparent les budgets admissibles avec et sans réaffectation. Au prix entier r ≥ 1, tous les tests sur au plus r futurs concordent. Les r + 1 axes unitaires distinguent les deux architectures. |
| (6) et (8) | [CollectiveHelly](CollectiveHelly.lean) · `budget`, `witness` appliquent Helly à la famille des préparations et à un sous-niveau du prix. [CollectiveBound](CollectiveBound.lean) · `average`, `dimensionBound` donnent la borne r × coût optimal ≤ min(d, nombre de futurs) × L si tout groupe de taille au plus r admet un plan de prix au plus L. L’exemple `axes_price` réalise le facteur limite. |
| (9) | [FlexibilityPrice](FlexibilityPrice.lean) · `threshold` identifie le prix critique au minimum d’une couverture fractionnaire des pointes. Les axes dont le maximum est nul sont supposés écartés. La preuve construit un volume flexible strictement positif dès que le prix est inférieur au seuil. |

### Sensibilité, composition et transmission

| Référence | Déclarations et portée |
|---|---|
| 10.3, (10) | [ReserveRelay](ReserveRelay.lean) · `triangle_min` vérifie les plafonds et les deux placements optimaux. `transition` donne la variation exacte de chaque côté du raccord et la frontière pour tout budget supérieur à 2. |
| (11) à (13) et (20) | [ReserveSensitivity](ReserveSensitivity.lean) · `directional` et `collective` donnent les limites à droite des quotients de différences, y compris en présence d’ex æquo. `margin` teste toute distance proposée contre les rapports des lignes de pente positive. `interaction` traite la partie non affine au raccord de deux formes. |
| 10.4 et 10.5, (14) à (16) | [ReserveInterface](ReserveInterface.lean) · `compose` compare les minorants des coûts réalisables et des valeurs assemblées à réglage commun. `attained` construit un optimum quand celui du parent est atteint. `substitute` et `sharedConflict` distinguent les tests privés des réglages partagés. `enclosure` borne l’erreur des infima par la somme des erreurs uniformes. |
| (17) et (18) | [ReserveFan](ReserveFan.lean) · `onePlan`, `optionPrice` construisent et minorent les plans de toute sélection non vide, même si la destination commune est absente. [ReserveRelay](ReserveRelay.lean) · `relay`, `boundary`, `onset` donnent la loi composée et le premier seuil sous budget pour n > 1. |
| (19) et p. 23 | [ReserveMessages](ReserveMessages.lean) · `code` caractérise un codage réalisable par l’absence de groupe interdit monochrome. `forbidden_size` borne la taille de ces groupes en dimension finie sous faisabilité commune sans plafond de prix. `three` vérifie les coûts chiffrés de la page 21. |

### Expérience commune de la page 26

Dans [CollectiveWitness](CollectiveWitness.lean), `TST.V10.ReserveRelay.three_test` emploie la même transmission et la même fenêtre tardive pour tous les tests. Pour x entre 0 et 3/2, le minimum isolé vaut 1/4 pour chaque destination. Le coût commun a une pente nulle à gauche de 5/4 et une pente de 2 à droite. Au raccord, les deux budgets sont strictement respectés. Une préparation aval de prix au plus 3/8 existe exactement pour x ≤ 21/16.

### Hypothèses et limites

Dans la preuve linéaire, les variables sont positives ou nulles. La matrice A est indexée d’abord par les variables puis par les contraintes. Les coefficients sont réels et les prix positifs ou nuls. La preuve fournit une famille suffisante de certificats sans exiger une énumération minimale des sommets. Le problème collectif part des contraintes déjà projetées sur les engagements communs. Les variables de continuation propres à un futur doivent avoir été éliminées ou explicitement liées avant cette étape.

La borne de dimension est formulée avec un optimum atteint et des ensembles de préparation convexes. La borne quantitative utilise en plus la libre addition, des plans non négatifs et un coût linéaire. Les interfaces sont à coûts réels et les minima locaux sont atteints. Les bornes d’erreur supposent les mêmes réglages possibles dans les modèles comparés.

Le resserrement par le rang, l’optimisation générale du nombre de messages de (19) et la réduction automatique d’un arbre causal brut à ses contraintes projetées restent à formaliser. Le couplage étudié transmet l’écart du coût au repos avant la révélation de la destination. Il ne prouve ni une instabilité de réseaux avec rétroaction ni la validité physique du couplage.
