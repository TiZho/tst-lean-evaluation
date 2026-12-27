# Formalisation Lean de la TST

Les [preuves exploratoires v0.10](TST/V10/README.md) disposent d’une cible distincte `TSTV10` et d’un audit dédié.

Le projet formalise la *Théorie des Systèmes Tensionnels*, formulation canonique v0.9. Les lots 1 à 70 traitent les 195 résultats numérotés de l’[inventaire](INVENTAIRE-PREUVES.md). Aux 194 résultats déjà comptabilisés s’ajoute le [théorème 8.5 précisé](#lot-70). Le bilan d’Itô vaut à tout instant. Pour sa conséquence en espérance, la dérivée est établie presque partout en temps. Une lecture ponctuelle sans hypothèse supplémentaire est réfutée.

| Résultat | Énoncé vérifié | Module |
|---|---|---|
| Lemme 2.4, p. 5 | Sur une fenêtre de bilan complet, si le volume résolu est positif, Δs = (α − 1) Wᵣₑₛ. Les trois signes sont caractérisés. À volume résolu nul, le rapport distingue l’inactivité de l’apport positif et le bilan direct donne Δs = Wᵢₙ. | [Balance](TST/Balance.lean) |
| Proposition 37.4, p. 130 | Sous égalité des commandes disponibles sur chaque fibre, une dynamique sur les observations réalisées existe exactement quand chaque transition sous commande commune respecte les fibres. La division entière par deux fournit le contre-exemple pour la parité. | [Observation](TST/Observation.lean) |
| Proposition 37.7, p. 131 | Chaque trajectoire admissible possède un unique relevé de tensions descriptives. Oublier le relevé restitue les trajectoires et les politiques admissibles sous le contrat d’origine. | [Enrichment](TST/Enrichment.lean) |
| Théorème 20.1, p. 75 | Les couches de viabilité caractérisent les politiques causales sûres à horizon fini. Au plus tard à l’horizon égal au nombre d’états sûrs, le noyau est fixe et maximal. Une même politique stationnaire y protège toute trajectoire indéfiniment. | [Viability](TST/Viability.lean) |
| Théorème 20.3, p. 76 | Pour une cible contrôlée invariante, les couches de récupération croissent dans le noyau viable. Elles caractérisent l’atteinte sûre au plus tard à l’échéance, suivie du maintien dans la cible. Une commande diminue tout rang fini positif pour toutes ses issues. | [Recovery](TST/Recovery.lean) |
| Théorème 20.5, p. 76 | Un état d’information appartient à la couche viable à l’horizon n exactement lorsqu’un même plan sur les observations garantit la sûreté depuis chacun de ses états. Le point fixe fournit une commande commune par croyance viable. | [Belief](TST/Belief.lean) |
| Théorème 20.6, p. 77 | Une simulation avec témoin maintenu à partir des observations transfère les commandes, la sûreté et la cible à horizon fini. Un domaine abstrait contrôlé invariant transfère la sûreté à tout instant discret. | [Simulation](TST/Simulation.lean) |
| Proposition 37.5, p. 130 | L’intersection des commandes et l’union des successeurs sur chaque fibre permettent d’appliquer la même politique d’observation depuis tout état concret de la cellule initiale. | [Envelope](TST/Envelope.lean) |

Le bilan reçoit deux volumes réels déjà cumulés sur le même canal et la même fenêtre. La preuve de fermeture utilise le choix classique d’un représentant de chaque observation réalisée. Pour la proposition 37.7, la faisabilité représente les contraintes d’origine sur les trajectoires. Le type d’information accessible, la relation entre politique et trajectoire, et le contrat sont communs aux deux réalisations. Seules les annotations sont ajoutées.

## Lot 2

**Partie A — état observé.** La politique est un arbre de décisions d’horizon fini. Elle choisit une commande admissible à partir de l’histoire des états observés, puis peut adapter sa continuation à l’état suivant. Les successeurs possibles représentent les différentes perturbations. Le domaine sûr, les commandes et les ensembles de successeurs sont finis. La preuve utilise la taille du domaine sûr, ce qui permet aussi un type d’états ambiant infini. Le rang de récupération est le premier horizon gagnant, avec `none` pour une récupération impossible.

L’exemple 20.2 vérifie l’effet de l’ordre de choix de la commande et de la perturbation. L’exemple 20.4 établit que les états (2, 2) et (2, 0) ont le même potentiel et restent tous deux viables, avec des rangs respectifs de 2 et +∞. [Modèle et preuve de l’exemple 20.4](TST/ReserveExample.lean)

**Partie B — information partielle et abstraction.** La croyance est l’ensemble non vide des états compatibles avec les observations. Après chaque commande, seuls les successeurs correspondant à l’observation reçue sont conservés. Une cellule sûre contient exclusivement des états sûrs. La famille des croyances sûres a exactement $2^{|C|}-1$ éléments pour un domaine sûr $C$, et l’itération se stabilise au plus tard à cet horizon.

La simulation utilise une mémoire mise à jour par la commande effectuée et la nouvelle observation. La preuve transporte le même horizon et vérifie aussi la légalité des commandes concrètes. Pour la proposition 37.5, l’observation courante suffit comme mémoire. Les garanties en temps discret portent sur les instants observés. Les contre-exemples vérifient le blocage de deux états exigeant des commandes incompatibles et une excursion polynomiale entre deux extrémités sûres. [Contre-exemples](TST/ObservationExamples.lean)

## Lot 3

Les définitions 38.1 et 38.4 fixent les politiques causales sur un horizon discret, leurs exécutions et la comparaison de leurs coûts. Une histoire enregistre chaque commande et son état d’arrivée. [Continuations](TST/Continuations.lean)

| Manuscrit | Résultat vérifié |
|---|---|
| 38.2 | Le certificat local construit une politique de la réalisation pour tout horizon fini. Elle peut utiliser un alphabet de commandes différent de celui de la référence. Le transfert s’applique aux propriétés de trace reconnues par un moniteur exact. [Transfert causal](TST/Refinement.lean) |
| 38.3 | Une même histoire source conserve la relation terminale et majore toutes les coordonnées du coût de l’histoire réalisée. La borne inclut les préfixes et, sous une comparaison terminale explicite, les coûts de fin. [Comptes additifs](TST/Refinement.lean) |
| 38.5 | Identité, composition et équivalence par raffinement mutuel à tâche fixée. Le théorème `local_refines` relie le certificat de 38.2–38.3 à ce préordre pour les tâches d’atteinte sûre avec coûts et étiquettes terminales. [Préordre](TST/TaskOrder.lean) |
| 39.1 | L’élagage préserve la non-vacuité et l’infimum de tout objectif monotone sur les coûts complets. Dans le cas fini non vide, un plan retenu atteint le minimum original. [Dominance](TST/Dominance.lean) |
| 39.2 | Une réserve supplémentaire préserve les résolutions et les bornes de coûts lorsque les commandes sont monotones en réserve et les dépenses indépendantes de la réserve. La variante en observation partielle demande un maintien causal du couplage des réserves. [Réserve](TST/Reserve.lean) |
| 39.4 | Les certificats locaux se composent pour des actions librement combinables, des transitions indépendantes et une cible produit au même horizon. Les coûts compatibles se somment sur une famille finie. [Produit synchrone](TST/Product.lean) |
| 40.1 | Flots locaux invariants et resets respectant leurs gardes préservent les domaines modaux. Sur l’horizon d’existence, chaque point visité doit être accessible par un nombre fini de segments et de sauts. [Modes](TST/Services.lean) |
| 40.2 | Affaiblir la spécification de service tout en gardant les contraintes protégées conserve la politique gagnante pour tous les états compatibles. [Services gradués](TST/Services.lean) |
| 40.3 | La politique composée suit le transfert jusqu’à son arrêt observable. Elle choisit alors une continuation commune aux états cachés compatibles, sous le contrat résiduel issu de l’histoire entière. [Transfert puis service](TST/Handoff.lean) |
| 40.4 | Tout choix parmi les commandes admises préserve l’invariant, quelle que soit la règle de classement. Le filtre vérifie aussi la sûreté des états intermédiaires de la transition. [Filtrage](TST/Services.lean) |

L’exemple 39.3 reprend les deux arrivées possibles de la file. À charge initiale 2, une réserve de 4 permet une récupération robuste en deux pas avec arrêt à la cible. Une réserve nulle l’empêche. Trois contre-épreuves portent sur l’anticipation de la perturbation, les témoins d’état et de coût incompatibles et le partage d’une capacité entre deux serveurs. [Exemples du lot 3](TST/ContinuationExamples.lean)

## Lot 4

Les onze résultats de ce lot achèvent les chapitres 2 et 3. Le lemme 2.4, déjà vérifié au lot 1, intervient dans le calcul de l’exposition.

| Manuscrit | Résultat vérifié |
|---|---|
| 2.2, 2.5 | La différentielle de l’application de stocks caractérise les débits compatibles. Un changement commun d’unité conserve le ratio. Un transit compensé conserve le bilan et fait tendre le ratio vers 1. [Comptabilité](TST/StockAccounting.lean) |
| 2.7, 2.9, 2.11 | Les transferts internes s’annulent. Les poids conservés éliminent les conversions. Le pont bilan–capacité vaut à capacité fixe et sa correction est vérifiée à capacité variable. Le contre-exemple à deux canaux établit la perte d’information par scalarisation. [Comptabilité](TST/StockAccounting.lean) |
| 3.1, 3.3 | L’antisymétrie annule la puissance interne et le gradient donne la dérivée du stockage. L’intégration du bilan donne l’inégalité de passivité, y compris pour un assemblage fini à ports internes conservatifs. [Ports et passivité](TST/PortHamiltonian.lean) |
| 3.2 | Sur un domaine compact positivement invariant, les points limites forment un ensemble invariant sur lequel la dissipation est nulle. Si tout tel ensemble est contenu dans le singleton de l’équilibre, chaque trajectoire du domaine y converge. La positivité définie du stockage donne la stabilité de Lyapunov. [Stabilité dissipative](TST/DissipativeStability.lean) |
| 3.4, 3.6 | Le théorème spectral fournit les raideurs positives, les énergies modales et les bornes d’amplitude. Le développement du carré de la résultante donne les termes croisés. L’indice de cohérence est compris entre 0 et le nombre de vecteurs lorsque son dénominateur est positif. [Modes et cohérence](TST/EnergyModes.lean) |
| 3.5 | À entrée constante, la dérivée du champ comprend les variations de l’opérateur interne et du couplage aux ports. La preuve donne aussi les deux cas de réduction à $(J-R)K$. [Linéarisation](TST/PortHamiltonian.lean) |

Pour 3.2, le semi-flot continu des solutions sur le sous-niveau compact est une donnée du modèle Lean. L’existence de ce semi-flot à partir d’un champ localement lipschitzien relève de la théorie des équations différentielles. La preuve établit l’invariance de l’ensemble limite pour chaque durée positive, la convergence et le passage à l’espace ambiant lorsque l’équilibre est intérieur.

## Lot 5

Les treize résultats des chapitres 4 et 5 portent sur les flux, les cascades et la diffusion dans les réseaux finis.

| Résultats | Preuves | Portée |
| --- | --- | --- |
| 4.2, 4.3, 5.4, 5.10 | [NetworkFlows](TST/NetworkFlows.lean) | Capacités en série et en parallèle, coupes, échéance de saturation et budget partagé. |
| 4.4, 5.1 | [GraphSpectrum](TST/GraphSpectrum.lean) | Propagation finie dans un graphe orienté acyclique et rayon spectral par composante fortement connexe. |
| 5.2, 5.3, 5.8, 5.9 | [GraphDiffusion](TST/GraphDiffusion.lean) | Décomposition orthogonale des flux, identification par capteurs, dissipation et convergence à masse fixée. |
| 5.5, 5.7 | [Cascade](TST/Cascade.lean) | Résolvante positive et majoration des charges pour des gains non négatifs de rayon spectral inférieur à un. |
| 5.6 | [EdgeSensitivity](TST/EdgeSensitivity.lean) et [PerronRadius](TST/PerronRadius.lean) | Dérivées de la charge et du rayon spectral par rapport au gain d’une arête. |

Pour **5.6**, Lean établit que le rayon du spectre complexe d’une matrice non négative est une valeur propre réelle. La formule de sensibilité suppose cette valeur propre algébriquement simple, avec des vecteurs propres gauche et droit de produit scalaire non nul. Si le gain est nul, la dérivée est prise à droite pour préserver la non-négativité. Si le gain est strictement positif, la dérivée est bilatérale.

Pour **5.9**, la connexité est exprimée par l’hypothèse que le noyau du laplacien est engendré par le vecteur de masse. Pour une trajectoire de diffusion à masse constante et une énergie quadratique définie positive, les stocks convergent vers l’unique minimiseur à cette masse. L’écart d’énergie est majoré par sa valeur initiale multipliée par exp(−2gt), où g est un minorant strictement positif des valeurs propres positives de √K L √K. On peut choisir la plus petite de ces valeurs lorsqu’il en existe une.

## Lot 6

Le sous-lot **6a** couvre huit résultats sur la réduction exacte et la sécurité. Le sous-lot **6b** couvre les huit résultats sur les erreurs de réduction, de mémoire et de franchissement (6.10, 6.11, 19.1 et 19.3 à 19.7).

| Résultats du 6a | Preuves | Portée |
| --- | --- | --- |
| 6.2, 6.3, 6.9 | [Hierarchy](TST/Hierarchy.lean) | Partition surjective, bilan, annulation des transferts internes, regroupements successifs et maximum des charges locales. |
| 6.4 | [BoundaryContracts](TST/BoundaryContracts.lean) | Invariance par tangence, composition des contrats de frontière et réinitialisations sûres. |
| 6.5, 6.6 | [Projection](TST/Projection.lean) | Critère différentiel nécessaire et suffisant, coefficients linéaires et factorisation sur les fibres. |
| 6.7 | [Memory](TST/Memory.lean) | Élimination exacte de l’état caché avec son terme initial et les deux intégrales de mémoire, supposées intégrables. |
| 6.8 | [Relaxation](TST/Relaxation.lean) | Complétion du carré, minimiseur interne unique et complément de Schur défini positif. |

Pour **6.4**, les contraintes fermées des modules sont exprimées dans l’espace commun. On suppose que la tangence à chaque contrainte implique la tangence à leur intersection. Sur chaque segment, on utilise une borne de Lipschitz en état uniforme en temps sur chaque boule. La régularité locale conjointe du champ suffit à obtenir cette borne en dimension finie. Lean démontre que la distance à l’ensemble sûr reste nulle, puis traite tout enchaînement fini de segments et de sauts sûrs. Cela couvre chaque instant d’une trajectoire sans accumulation de sauts.

Pour **6.5**, chaque paire admissible d’état et d’entrée doit pouvoir initialiser une trajectoire de durée strictement positive. L’unicité de la trajectoire réduite est une hypothèse. Pour **6.9**, les répartitions (300, 140) et (320, 120) donnent la même charge totale pour deux capacités de 300. La première atteint une limite et la seconde la dépasse.

### Lot 6b

| Résultats | Preuves | Portée |
| --- | --- | --- |
| 6.10, 6.11, 19.6, 19.7 | [ReductionError](TST/ReductionError.lean) | Erreur de projection, existence et localisation des zéros, marges de garde et sensibilité du ratio. |
| 19.1 et exemple 19.2 | [MemoryError](TST/MemoryError.lean) | Résidu des deux convolutions sur une même histoire, erreur d’initialisation et contre-exemple du noyau constant. |
| 19.3 | [HistoryError](TST/HistoryError.lean) | Comparaison uniforme sur le passé avec gain de Volterra et résidu borné presque partout. |
| 19.4, 19.5 | [ContractionError](TST/ContractionError.lean) | Contraction en métrique constante, borne spectrale et champ dissipatif. |

Pour **6.11**, la borne δ/v vaut dans la zone de transversalité. Elle ne permet pas d’exclure un zéro antérieur hors de cette zone. Pour **19.3**, la donnée est l’équation intégrale de la différence des deux solutions à commande commune. Le gain est la norme de A augmentée de l’intégrale de la norme du noyau conservé. La fonction `gronwallBound` inclut le cas de gain nul.

Pour **19.4–19.5**, le produit scalaire de l’espace encode la métrique P. Le maintien dans le domaine convexe est supposé. Avec P = R⁻¹, le produit ⟪v, Rw⟫ représente le produit euclidien. La preuve utilise les bornes quadratiques de mobilité et de Hessienne dans ces coordonnées.

**Complément hors inventaire.** Pour une erreur locale de sortie majorée par A exp(−γh) et une erreur globale vérifiant e ≤ erreur locale + ge, `loop_window` garantit e ≤ η dès que h ≥ max(0, log(A/(η(1−g)))/γ), avec g < 1 et A, γ, η strictement positifs. Le seul résidu de 19.1 ne suffit pas à établir l’hypothèse de sortie. Cette fenêtre est suffisante, sa minimalité reste ouverte.

## Lot 7

Les dix-neuf résultats portent sur la géométrie de l’énergie, les temps de franchissement et les garanties de commande.

| Résultats | Preuves | Portée |
| --- | --- | --- |
| 7.1 à 7.3 | [QuadraticGuards](TST/QuadraticGuards.lean) | Passivité relative, gain exact du propagateur et borne spectrale d’une garde anisotrope. |
| 7.4 à 7.6 | [Participations](TST/Participations.lean) | Effet de la phase, concentration et décomposition de l’entropie, y compris les masses nulles. |
| 7.7, 37.6 | [Effort](TST/Effort.lean) | Potentiel d’une forme fermée, intégrales sur les chemins polygonaux et Hessienne composée. |
| 7.8, 9.5, 9.6, 10.3 | [ResolutionTime](TST/ResolutionTime.lean) | Décroissance en trois régimes, premier zéro, coût des sauts, temps moyen entre sauts et atteinte sûre. |
| 9.4, 9.7, 9.8 | [Degradation](TST/Degradation.lean) | Capacité variable, dommage cumulé et seuil spectral de deux couches. |
| 9.3, 10.4 à 10.6 | [SafeControl](TST/SafeControl.lean) | Invariance, coût marginal d’un transfert, barrières simultanées et décalage du plan. |

Pour **7.2**, le gain est le plus petit majorant multiplicatif de la charge. Pour **7.3**, la borne vaut pour tout majorant du spectre et devient une égalité sur un vecteur propre associé. La racine de la métrique est construite par [GraphDiffusion](TST/GraphDiffusion.lean). Pour **7.7**, sur un ouvert étoilé on intègre depuis le centre. Sur un ouvert connexe, il suffit de supposer nulles les intégrales sur les boucles polygonales. **37.6** exprime les deux termes de la Hessienne en forme bilinéaire.

Les comparaisons de **7.8** et **9.5** utilisent l’absolue continuité et des inégalités presque partout. Pour **9.3**, la qualification des contraintes actives et la sûreté des resets sont des hypothèses. La composition des segments et des sauts est vérifiée dans [BoundaryContracts](TST/BoundaryContracts.lean). Pour **10.4**, les deux contributions sont supposées de classe C² sur la droite et le reste quadratique est borné pour les transferts positifs jusqu’à une unité. Pour **10.5**, la preuve suppose une commande admissible satisfaisant toutes les barrières pour chaque perturbation autorisée. Elle ne construit pas cette commande. **10.6** suppose une prédiction exacte et une politique terminale invariante.

## Lot 8

Neuf résultats des chapitres 8 et 11 sont vérifiés. À ce stade, le théorème 8.5 est partiellement formalisé et exclu du total. Voir le [lot 70](#lot-70) pour le résultat final.

| Résultats | Preuves | Portée |
| --- | --- | --- |
| 8.1, 8.4 | [FlowStatistics](TST/FlowStatistics.lean) | Moyenne pondérée, correction par covariance et reconstruction des deux volumes. |
| 8.2 | [RatioLimit](TST/RatioLimit.lean) | Convergence en loi du ratio et variance de sa limite gaussienne. |
| 8.3 | [LagVariance](TST/LagVariance.lean) | Variance cumulée pour des variables de carré intégrable à covariance stationnaire. |
| 8.5 (partiel), 8.6 | [Generator](TST/Generator.lean) | Taylor sur les cordes, correction quadratique, espérance et temps de sortie sous la formule arrêtée de Dynkin. |
| 8.7 | [UniformAlert](TST/UniformAlert.lean) | Surmartingale exponentielle et inégalité de Ville sur tous les instants entiers. |
| 11.1, 11.6 | [DynamicIdentification](TST/DynamicIdentification.lean) | Ambiguïté d’échelle, changement d’horloge et transport du premier événement. |
| 11.2 | [SignatureInformation](TST/SignatureInformation.lean) | Contraction de la divergence à la loi produit et information conditionnelle nulle pour une signature déterministe. |

Pour **8.2**, le TCL bivarié est une hypothèse. La preuve utilise une moyenne limite du dénominateur strictement positive. Lean attribue zéro au quotient si le dénominateur empirique est nul. La preuve de convergence se restreint aux ouverts où il est non nul.

Pour **8.5**, `ito_path` démontre le bilan à partir des limites des sommes de gradient et de Hessienne et d’une borne d’oscillation cumulée tendant vers zéro. `diffusion_trace` identifie la contraction matricielle. `mean_rate` utilise un bruit centré, l’échange des intégrales et la continuité de la dérive moyenne. Le lot 9a donne une preuve stochastique distincte pour deux bruits.

Pour **8.6**, la formule de Dynkin aux temps tronqués, l’intégrabilité du temps de sortie et la disparition en moyenne du terme de frontière sont supposées. Pour **8.7**, le processus est adapté, les facteurs exponentiels des incréments sont intégrables et la borne conditionnelle est prévisible. L’intégrabilité du capital est démontrée par localisation. Pour **11.2**, la loi conditionnelle de la cible sachant les données est fournie. Les conjectures 11.3, 11.4 et 11.7 restent ouvertes.

## Lot 9a

[Le théorème `ito_two`](TSTIto.lean) établit le bilan intégré de 8.5 presque sûrement à un horizon fixé. L’état a une dimension finie quelconque. Pour la diffusion du manuscrit, prendre comme dérive la valeur de F le long de la trajectoire et comme amplitudes les deux colonnes de Σ. `two_trace` conserve les termes croisés entre coordonnées, même lorsque les deux bruits sont indépendants.

La preuve utilise [la formule de Granville Gu dans MathFin](https://github.com/formal-applied-math/formal-mathfin/blob/0804cdc4445fe192803833057feed2542edd59e1/MathFin/Probability/Brownian/Ito/Filtered/CommonItoFormula.lean). Elle suppose deux browniens indépendants à trajectoires continues sur une filtration commune, avec leurs accroissements futurs conjointement indépendants du passé. La solution continue adaptée, issue d’un état déterministe, est donnée sous forme intégrale (`ItoProc`). La dérive est continue presque sûrement et les amplitudes continues adaptées admettent des représentants prévisibles de carré intégrable. Le gradient et la Hessienne de H sont bornés et la Hessienne est uniformément continue (`ItoTest`). Aucune limite de sommes stochastiques n’est supposée.

## Lot 9b

[La formule multidimensionnelle](TSTFinite.lean) est démontrée pour tout stockage de classe C² et deux ensembles finis arbitraires de coordonnées et de bruits. Les estimations de MathFin sur les intégrales et les covariations sont sommées par paire de bruits. Une sous-suite commune permet d’appliquer la formule de Taylor. Les fonctions tronquées coïncident localement avec H sur des boules croissantes. Leurs intégrales stochastiques se stabilisent presque sûrement à chaque horizon (`stabilizes`). Cette limite définit `localNoise`.

- `compensator_eq` identifie l’intégrale du générateur avec la correction de trace.
- `process_ito` construit une modification continue de la limite, avec le bilan simultané sur [0,T]. `Horizons` fournit la représentation intégrale de la même diffusion sur chaque sous-intervalle initial.
- `expected_ito` suppose le bruit localisé intégrable et centré à chaque horizon et le générateur intégrable pour la mesure produit temps × probabilité. Fubini donne le bilan moyen. Sa dérivée vaut le générateur moyen presque partout dans ]0,T[, et partout dans cet intervalle si le générateur moyen est continu.
- `quadratic_ito` et `quadratic_generator` vérifient le stockage x²/2 et le générateur −ax² + σ²/2 pour la dérive −ax et l’amplitude σ.

**Portée de 8.5.** La preuve est complète pour le modèle `Diffusion` à état initial déterministe, dérive continue presque sûrement et amplitudes continues adaptées avec représentants prévisibles de carré intégrable sur l’horizon. Chaque paire de bruits distincts satisfait les conditions de filtration commune du lot 9a. La localisation porte sur H. Le cas de coefficients seulement mesurables ou localement intégrables au sens stochastique reste hors de cet énoncé. Le [lot 70](#lot-70) étend cette preuve aux représentations locales et précise la conclusion en espérance.

## Lot 10

Le lot relie trois résultats de géométrie statistique à un exemple de rupture en réseau. Les preuves utilisent des covariances et des gardes déclarées dans des coordonnées fixées.

| Proposition | Résultat vérifié |
|---|---|
| 12.4 | Un changement affine inversible conserve la valeur du potentiel centré et transforme la précision et l’effort par les matrices inverses appropriées. |
| 12.13 | En coordonnées blanchies, le maximum spectral borne la garde quadratique et une direction propre réalise l’égalité en dimension positive. La garde linéaire admet également une direction d’égalité. |
| 12.14 | Pour une covariance définie positive, la décomposition par complément de Schur sépare le coût du second bloc et le coût résiduel du premier. Pour une précision définie positive, le minimum sur le second bloc est atteint et coïncide avec le potentiel de la covariance marginale. |

[Preuves du chapitre 12](TST/StatisticalGeometry.lean)

Dans l’[exemple de relève](TST/RelayExample.lean), deux fournisseurs A et B desservent C. Le premier pas applique un choc à A. Si sa marge est dépassée, A perd son service et reporte une charge fixée sur B. Au second pas, C perd le service exactement si le choc a dépassé la marge de A et si le report dépasse la réserve de B. L’égalité entre réserve et report suffit à maintenir B. La borne de la garde linéaire de 12.13 donne une condition suffisante de maintien du service. Cet exemple supplémentaire ne compte pas parmi les 195 résultats.

## Lot 11a

Le [module gaussien](TSTGaussian.lean) construit la loi de x = μ + Lz à partir de normales standard indépendantes. Pour toute covariance définie positive, sa racine inversible fournit un tel L et la loi obtenue est la gaussienne multivariée de mathlib.

| Résultat | Énoncé vérifié |
|---|---|
| 12.3 | La densité par rapport au volume de Lebesgue comporte le facteur jacobien constant. Le logarithme négatif du rapport à la densité au centre vaut la moitié du carré de la norme blanchie. Son gradient est la précision appliquée à l’écart centré et sa Hessienne est la précision, inverse de la covariance. |
| 12.5 | Deux fois le potentiel suit la loi du χ² définie comme la somme des carrés de normales standard indépendantes. Le potentiel moyen vaut d/2. Pour d > 0 et 0 < ε < 1, le sous-niveau au quantile 1−ε a exactement cette probabilité. La preuve utilise la nullité des sphères pour obtenir la continuité de la fonction de répartition. |
| 12.6 | Sous la loi échangeable des scores après identification, la probabilité de dépasser strictement le seuil empirique est au plus ε. Le rang est arrondi au supérieur et le seuil vaut +∞ si le rang dépasse la taille de calibration. Le comptage des rangs stricts inclut les ex æquo. [Calibration](TST/Calibration.lean) |

## Lot 11b

- **12.7.** Sur une carte inversible entre ouverts, la densité transportée au point f(x) vaut p(x) divisée par la valeur absolue du déterminant de la dérivée. L’égalité des masses est vérifiée sur l’image de toute partie mesurable de la source. Pour ce représentant de la densité et deux densités ponctuelles positives, le potentiel ancré gagne la différence des logarithmes des jacobiens. [Changement de coordonnées](TST/StatisticalChanges.lean)
- **12.8.** Si la loi réelle de X a une fonction de répartition F continue, F(X) suit la loi uniforme sur (0,1). Le quantile généralisé de la normale standard appliqué à F(X) suit la loi normale standard. La preuve établit aussi que les bornes 0 et 1 sont évitées presque sûrement. [Normalisation par quantiles](TSTGaussian.lean)
- **12.9.** Pour un état, un centre et une covariance différentiables à l’instant considéré, la preuve dérive la précision inverse puis le potentiel quadratique. L’opérateur de covariance est supposé symétrique et inversible à cet instant, ce qui inclut le cas défini positif du manuscrit. La formule sépare les contributions des vitesses de l’état, du centre et de la covariance. [Potentiel mobile](TST/StatisticalChanges.lean)

## Lot 11c

- **12.10 · Loi invariante.** Pour $A=(J-R)Σ⁻¹$, le semi-groupe d’Ornstein–Uhlenbeck envoie un point initial $x$ sur une gaussienne de moyenne $μ+B(x-μ)$ et de covariance $Σ-BΣBᵀ$, où $B=\exp(tA)$. Lean vérifie la positivité de cette covariance, son expression intégrale, la composition des transitions et leurs coefficients infinitésimaux. Une loi de probabilité est invariante si et seulement si elle vaut $N(μ,Σ)$. La preuve d’unicité admet toute loi initiale, même sans moments. La réalisation est formalisée au niveau des lois de transition. La construction d’une solution forte sur un espace brownien fixé reste distincte. [Transitions et preuve d’unicité](TST/GaussianFlow.lean)
- **12.11 · Bilan d’énergie.** Le port apporte la puissance $(Gᵀτ)ᵀu$ et la dissipation vaut $τᵀRτ$. Sans entrée, le plus petit élément du spectre de $K^{1/2}RK^{1/2}$ donne le taux de décroissance exponentielle. Pour une diffusion du lot 9b de dérive $(J-R)τ$ et de bruit $S$, avec $SSᵀ=2R$, Lean vérifie le coefficient stochastique $Sᵀτ$, la correction $\operatorname{tr}(RK)$ et le bilan intégré presque sûr. La racine positive de $2R$ fournit le facteur canonique. [Bilans déterministe et stochastique](TSTStationary.lean)
- **12.12 · Potentiel moyen.** Sous intégrabilité de la dissipation et centrage du bruit intégrable, le bilan en espérance donne la variation du potentiel moyen. Sur une fenêtre de bilan complet de volume résolu positif, cette variation vaut $(α-1)W_{\rm res}$. Sous la loi invariante, le potentiel moyen vaut $d/2$ et la dissipation moyenne vaut $\operatorname{tr}(RK)$. En dimension positive, cette trace est strictement positive, donc $α=1$ sur chaque fenêtre de durée positive. [Moments et ratio](TST/GaussianDynamics.lean)

## Lot 12

Ce lot ouvre le chapitre 13 par les deux résultats de la rubrique I02 sur la non-identifiabilité. [Preuves Lean](TST/InverseObservation.lean)

- **13.2 · Même loi, dynamiques différentes.** En dimension un, pour toute variance $v=σ²>0$ et tout taux $κ>0$, la transition conserve la gaussienne de moyenne $μ$ et de variance $v$. Sur la loi jointe d’un pas, la covariance au retard $h≥0$ vaut $v e^{-κh}$. À tout retard strictement positif, elle distingue deux taux différents. En dimension deux, la covariance identité reste stationnaire pour chaque fréquence $ω$. Le spectre complexe de la dérive est exactement $-r±iω$.
- **13.3 · Flux et seuils invisibles.** Ajouter un même volume $c>0$ à l’apport et à la résolution conserve la variation du stock. Si le volume résolu initial est positif, les deux alphas coïncident exactement quand cette variation est nulle. Pour une trajectoire dont la charge observée est majorée, tout seuil strictement supérieur à cette borne conserve la même évolution observée, quelle que soit la réponse prévue en cas de rupture.

## Lot 13

- **13.4 · Reconstruction par covariance à retards.** Pour l’état complet centré, $C(h)$ place la coordonnée future en ligne et la coordonnée présente en colonne. L’indépendance de l’innovation donne $C(h)=e^{hA}\Sigma$. Si $\Sigma$ est définie positive, la dérivée à droite en zéro détermine $A=C'(0+)\Sigma^{-1}$. En dérivant la covariance marginale stationnaire, Lean obtient l’équation de Lyapunov et sépare $A\Sigma$ en une partie antisymétrique $J$ et une partie dissipative $-R$, avec $R=BB^\top/2$. La preuve travaille avec les moments de population de la transition linéaire. Une réalisation gaussienne construit l’innovation à partir de sa covariance intégrée et accepte un bruit de rang déficient. [Reconstruction temporelle](TST/LagIdentification.lean)
- **13.5 · Ambiguïté de phase.** Dans le modèle plan de 13.2, pour tout pas $\Delta>0$ et tout entier $n$, les fréquences $\omega$ et $\omega+2\pi n/\Delta$ ont la même transition. La covariance du bruit sur un pas vaut $(1-e^{-2r\Delta})I$. La construction conserve l’historique à chaque tirage, ce qui donne l’égalité des lois jointes de tous les préfixes. L’unicité d’une loi à partir de ses projections finies donne l’égalité des lois des suites échantillonnées correspondantes. [Preuve de l’ambiguïté de phase](TST/SampledRotation.lean)

## Lot 14

**13.6 · Identification d’un modèle linéaire discret complet.** Les états mesurés exactement et les commandes connues forment les colonnes de $Z$. Si ses lignes sont indépendantes, l’estimateur $\widehat\Theta=X_+ Z^+$ vérifie $\widehat\Theta-\Theta=EZ^+$, où $\Theta=[A_d\; B_d]$. Pour au moins une ligne de données, la preuve spectrale donne $\|Z^+\|_2=1/\sigma_{\min}(Z)$ et donc $\|\widehat\Theta-\Theta\|_2\leq\|E\|_2/\sigma_{\min}(Z)$. Lorsque $E=0$, les données déterminent exactement les deux matrices. Si le rang est déficient et qu’il existe au moins une coordonnée de sortie, Lean construit pour chaque modèle un autre modèle linéaire donnant les mêmes observations exactes. [Preuve Lean](TST/DiscreteIdentification.lean)

## Lot 15

- **13.8 · Limite de précision d’une sortie scalaire.** Pour un même scénario, soit $\ell$ l’infimum et $r$ le supremum des sorties compatibles avec l’histoire observée. Si cet ensemble est non vide et borné, le supremum des erreurs absolues de toute estimation ponctuelle vaut au moins $(r-\ell)/2$. Le milieu $(\ell+r)/2$ atteint exactement cette erreur, même si les valeurs extrêmes ne sont jamais observées.
- **13.9 · Action sûre commune à un pas.** La commande choisie d’après l’histoire est sûre pour tous les couples modèle–état compatibles exactement quand elle appartient à l’intersection de leurs ensembles de commandes sûres. Pour chacun de ces couples, elle doit être admissible et conduire dans la cible pour toute perturbation autorisée.

Lean vérifie aussi l’effet d’un raffinement de l’information. Restreindre les candidats à un sous-ensemble non vide peut réduire l’erreur optimale et conserve toute commande déjà sûre en commun. [Preuves Lean](TST/PartialInformation.lean)

## Lot 16

**13.10 · Propagation d’une enveloppe d’identification.** Pour une même suite de commandes, si l’écart entre les modèles au pas $k$ est majoré par $ε_k$ pour toute perturbation admissible et que le modèle prédit est $L_k$-lipschitzien sur le domaine de comparaison, la distance entre les trajectoires est majorée par $e_k$, avec $e_{k+1}=L_k e_k+ε_k$. La formule explicite multiplie chaque erreur locale par les gains des pas suivants. Pour une garde prédite de constante de Lipschitz $L_g$ et d’erreur de modèle au plus $δ$, une valeur prédite inférieure ou égale à $-(L_g e_k+δ)$ garantit que la garde réelle est inférieure ou égale à zéro. Le domaine doit contenir les états comparés à chaque application de la borne. [Preuve Lean](TST/IdentificationEnvelope.lean)

## Lot 17

**13.11 · Potentiel relevé et directions invisibles.** Pour une observation $Y$ et un potentiel $H$ de classe $C^2$, le gradient de $H\circ Y$ s’obtient en appliquant l’adjoint de $DY$ au gradient de $H$. Sa Hessienne comporte un terme dû à la courbure de $H$ et un autre dû à celle de $Y$. Au centre gaussien, le second terme s’annule et la Hessienne vaut $DY^\top\Sigma^{-1}DY$. Tout vecteur non nul du noyau de $DY$ y exclut une minoration par $c\|v\|^2$ pour une constante $c>0$ valable dans toutes les directions. Si l’observation est linéaire, le potentiel est exactement constant sur chaque fibre. [Transport du potentiel](TST/ObservedPotential.lean) et [cas gaussien](TSTGaussian.lean).

## Lot 18

Le chapitre 14 illustre les résultats d’identification par cinq exemples synthétiques. Les preuves utilisent les valeurs exactes des paramètres et des expressions de probabilité du manuscrit. [Exemples de reconstruction](TST/ReconstructionExamples.lean)

- **14.1.** Pour une moyenne de 10 et une variance de 4, les temps de relaxation sont 10 s et 0,5 s. Les corrélations à une seconde valent respectivement $e^{-0,1}$ et $e^{-2}$. Pour la loi de transition scalaire, Lean calcule le potentiel moyen, son bilan et sa limite de 1/2. Le potentiel moyen croît depuis le centre et décroît depuis 16.
- **14.2.** Avec une corrélation de 0,95, les écarts (2, 2) et (2, −2) donnent des potentiels joints de 80/39 et 80. La somme des potentiels marginaux vaut 4 dans les deux cas. La décomposition conditionnelle conserve la différence.
- **14.3.** La plage nominale [56, 64] contient 63,5, qui dépasse la garde 63. La valeur 65 est hors de cette plage et respecte la garde 70. Le sous-niveau de potentiel 9/8 correspond exactement à [57, 63]. Sur cent observations normales standard indépendantes, la probabilité d’au moins une sortie de [−2, 2] vaut $1-p^{100}$, où $p$ est la probabilité de rester dans l’intervalle sur une observation.
- **14.4.** Doubler l’écart-type à état fixé ou rapprocher l’état du centre à écart-type fixé produit la même baisse du potentiel de 2 à 1/2.
- **14.5.** Avec un amortissement de 0,4, les fréquences 1 et $1+2π$ ont les mêmes lois jointes aux secondes entières en régime stationnaire. Leurs opérateurs de transition linéaire diffèrent à une demi-seconde. Dans le système à état caché, la même observation 1 admet les vitesses 0 et −2 et laisse indéterminé le signe de la seconde coordonnée. [Rotations échantillonnées](TST/SampledRotation.lean)

## Lot 19

- **15.2 · Interaction géométrique.** Sur le domaine où les trois densités sont positives, le logarithme du rapport entre la densité jointe et le produit des marginales corrige la somme des potentiels marginaux. Lean vérifie la dérivée partielle en $x$ et la dérivée mixte sous les hypothèses locales de différentiabilité. Pour toute loi jointe de probabilité, l’information mutuelle est positive ou nulle et s’annule exactement lorsque la loi est le produit de ses marginales. Elle est invariante sous deux changements de coordonnées bimesurables séparés. En cas d’absolue continuité et d’intégrabilité, elle est l’espérance du logarithme du rapport de vraisemblance. [Preuves de l’interaction](TST/StatisticalCoupling.lean)
- **15.3 · Marginales identiques, couplages distincts.** Pour deux normales standard indépendantes $U,V$, les couples $(U,U)$, $(U,-U)$ et $(U,V)$ ont les mêmes marginales et des covariances respectives de 1, −1 et 0. Pour tout $-1<ρ<1$, la gaussienne bivariée de corrélation $ρ$ a aussi ces deux marginales et admet une densité partout strictement positive. Deux valeurs distinctes de $ρ$ donnent des lois distinctes. [Preuves des couplages gaussiens](TST/GaussianCoupling.lean)

## Lot 20

- **15.4 · Régression gaussienne complète.** Pour une covariance jointe définie positive, la loi de $Y$ conditionnellement à $X=x$ admet une version gaussienne. Sa moyenne est $m(x)=μ_Y+L(x-μ_X)$ avec $L=Σ_{YX}Σ_{XX}^{-1}$, et sa covariance est le complément de Schur $S=Σ_{YY}-LΣ_{XY}$. Lean vérifie que l’intégration des lois conditionnelles sur la marginale de $X$ restitue la loi jointe sur tout ensemble mesurable. Il établit aussi $Dm=L$, $S=K_{YY}^{-1}$ et $L=-K_{YY}^{-1}K_{YX}$ pour $K=Σ^{-1}$. [Preuves de régression](TST/GaussianRegression.lean)
- **15.5 · Moyenne et tension conditionnelles.** Sur un support fixe, la densité conditionnelle est proportionnelle à $e^{-H(x,y)}$. Pour une coordonnée observée, la dérivée de son logarithme vaut l’opposé de la dérivée de $H$ en cette coordonnée, centré sous la loi conditionnelle. Pour une observable réelle $f(Y)$, la dérivée de sa moyenne vaut $-\operatorname{Cov}(f(Y),\partial_x H(x,Y)\mid X=x)$. La preuve dérive le numérateur et la constante de normalisation sous domination locale intégrable. [Preuves de sensibilité](TST/ConditionalResponse.lean)

## Lot 21

- **15.6 · Sensibilité d’un mode conditionnel.** Pour un potentiel de classe $C^2$ près d’un point stationnaire en $y$, la positivité définie du bloc $K_{YY}$ au point donne une unique branche locale de points stationnaires. Sur cette branche, la densité proportionnelle à $e^{-H}$ atteint un maximum local en $y$. La dérivée de la branche vaut $-K_{YY}^{-1} K_{YX}$. Avec une raideur verticale minorée par $m>0$ et un couplage croisé de norme au plus $M$, cette dérivée a une norme au plus $M/m$. [Preuve du théorème implicite appliqué au mode](TST/ConditionalMode.lean)
- **15.7 · Graphe de précision gaussien.** Les coordonnées restantes forment le premier bloc de la loi gaussienne et la paire étudiée le second. Pour la version conditionnelle construite au lot 20, les deux coordonnées sont indépendantes exactement quand $K_{ij}=0$. Le critère vaut aussi presque sûrement sous la marginale des coordonnées observées. La corrélation conditionnelle vaut $-K_{ij}/\sqrt{K_{ii}K_{jj}}$ pour toute valeur observée. [Preuve du critère de précision](TST/PrecisionGraph.lean)

## Lot 22

- **15.8 · Composition logarithmique exacte.** Pour une factorisation finie à facteurs positifs au point considéré, le potentiel joint est la somme des potentiels des facteurs, à la constante d’ancrage près. Si chaque facteur est rapporté à une borne positive propre à ses parents, la formule conserve la correction par les logarithmes des bornes. Intégrer le dernier facteur conditionnel normalisé préserve la masse des prédécesseurs.
- **15.9 · Interaction de trois bits.** Pour chaque $|ε|<1$, les huit masses sont strictement positives et leur somme vaut 1. Chaque marginale simple vaut 1/2 pour chaque valeur du bit, et chaque marginale par paire vaut 1/4 pour chaque configuration. La probabilité de parité paire vaut $(1+ε)/2$ et distingue les lois jointes.

[Preuves de factorisation et de parité](TST/CollectiveInteraction.lean)

## Lot 23

**16.1 · Information de localisation et raideur moyenne.** Pour une densité strictement positive de logarithme $g$ de classe $C^2$, le score de translation est l’opposé de la dérivée spatiale de $g$. Les intégrales nulles des dérivées totales expriment les conditions de bord. Lean en déduit que le score est centré et que son second moment est la Hessienne moyenne de $-g$, dans toute paire de directions. Avec une covariance définie positive $Σ=LL^T$, la différence entre l’information dans la direction $v$ et $‖L^{-1}v‖^2$ est l’espérance du carré du score résiduel. Cette différence est positive ou nulle. L’égalité dans toutes les directions équivaut à la densité gaussienne de moyenne $μ$ et de covariance $Σ$, avec sa constante fixée par normalisation. [Preuves de Fisher](TST/LocationFisher.lean)

## Lot 24a

**Théorème 16.2, preuve partielle.** Pour un potentiel de classe $C^2$ sur $ℝ^d$, la densité de Gibbs normalisée vérifie l’équation stationnaire de Fokker–Planck. La preuve calcule ses dérivées, écrit le courant sous la forme $-J∇p$ et annule sa divergence par symétrie des dérivées secondes et antisymétrie de $J$. Pour un gradient globalement lipschitzien, la dérive est lipschitzienne et de croissance au plus linéaire. Sur chaque intervalle $[0,T]$, deux solutions continues de l’équation intégrale soumises au même bruit additif restent à distance au plus $e^{Kt}$ fois leur distance initiale, où $K$ est une constante de Lipschitz de la dérive. Le lot 24b poursuit la construction du processus. [Preuves de Langevin](TST/Langevin.lean)

## Lot 24b

**Théorème 16.2, existence forte pour le bruit additif.** Pour une dérive globalement lipschitzienne et une entrée continue, l’itération de Picard construit une solution sur chaque horizon fini. La borne factorielle sur les itérés permet de prendre un horizon arbitraire. Les solutions coïncident sur leurs intervalles communs et définissent une trajectoire continue pour tout temps positif ou nul. À l’instant $t$, la solution dépend de l’entrée sur $[0,t]$ avec une constante de Lipschitz au plus $e^{Kt}$ pour la norme uniforme. Cette continuité donne la mesurabilité pour la filtration du conducteur. Pour une condition initiale mesurable au temps zéro et un conducteur adapté à trajectoires continues partant de zéro, Lean construit la solution de l’équation intégrale avec dérive $(J-R)∇H$ et bruit additif $σW_t$, sur le même espace filtré. Cela s’applique à une version continue du mouvement brownien pour $σ=√{2R}$. La preuve de l’invariance en loi de la densité de Gibbs reste ouverte. [Construction et preuves](TST/LangevinPath.lean)

## Lot 24c

**Théorème 16.2, équation de Fokker–Planck au sens faible.** La mesure de Gibbs normalisée est une probabilité de second moment fini sous les hypothèses du manuscrit. Pour tout test $f$ de classe $C^2$ à support compact, l’intégration par parties donne $∫L f \,dp=0$. La partie antisymétrique du champ s’annule après contraction avec la Hessienne de $f$. Le flot constant de mesures $ρ_t=p$ satisfait donc l’équation intégrée sur tout horizon fini.

Le même module établit que les lois marginales d’un processus vérifient cette équation sous des hypothèses explicites de second moment, de mesurabilité, d’intégrabilité et de martingale pour les observables compensées. Pour le générateur de Langevin, Lean déduit l’intégrabilité sur chaque horizon fini du support compact des tests et de la mesurabilité conjointe du processus. La condition initiale peut être aléatoire. Pour achever le théorème, il reste à vérifier ces hypothèses pour la solution brownienne du lot 24b et à identifier ses marginales au flot constant, par exemple par unicité de l’évolution faible pour la dérive $(J-R)∇H$. [Preuves de stationnarité faible](TST/GibbsStationary.lean)

## Lot 24d

**Théorème 16.2, moments de la solution brownienne.** Pour une dérive $b$ de constante de Lipschitz $K$, on écrit $X_t=F_t+u_t$, où $u_t=ξ+σW_t$ est l’entrée additive et $F_t$ l’intégrale de la dérive. La preuve par facteur intégrant donne, trajectoire par trajectoire,

$$
‖F_t‖^2 ≤ e^{(2K+1)t} ∫_0^t ‖b(u_s)‖^2\,ds.
$$

L’identité $E[(W_s^i)^2]=s$ fournit l’intégrabilité quadratique du bruit, à temps fixé et sur le produit temps-probabilité de chaque intervalle borné. Par Fubini, la solution adaptée de dérive $(J-R)∇H$ issue d’une variable de loi de Gibbs a un second moment fini à tout instant sous l’hypothèse de moment du manuscrit. La continuité des trajectoires et l’adaptation donnent aussi la mesurabilité conjointe en temps et en aléa. Ces estimations valent pour toute matrice de bruit constante. Pour l’invariance, il reste à établir la propriété de martingale des observables compensées avec le bruit de covariance $2R$, puis à identifier les marginales au flot constant de Gibbs. [Estimation et processus de Langevin](TST/LangevinMoments.lean)

## Lot 24e

**Théorème 16.2, générateur et martingales compensées.** Pour toute matrice de bruit $S$ telle que $SS^T=2R$, Lean identifie le terme de dérive d’Itô au générateur $L$ du lot 24c. La preuve vaut aussi pour un nombre de canaux de bruit différent de la dimension de l’état. Pour une observable affine $f(x)=a+ℓ(x)$, l’équation intégrale donne directement $f(X_t)-∫_0^t Lf(X_s)\,ds=a+ℓ(ξ)+ℓ(SW_t)$. Il s’agit d’une martingale pour un état initial intégrable mesurable au temps zéro et des coordonnées browniennes dont les accroissements futurs sont indépendants du passé de la filtration considérée.

Pour toute observable $C^2$ à support compact, le processus compensé est adapté et sa valeur absolue est majorée par $A+Bt$ pour des constantes dépendant du test et du générateur. Si les processus arrêtés sont des martingales et si leurs temps d’arrêt dépassent finalement tout horizon fixé presque sûrement, la convergence dominée donne la propriété de martingale sur tout l’intervalle et le lot 24c donne l’équation faible des marginales. L’application de la formule d’Itô au processus arrêté pour les tests non linéaires, puis l’identification des marginales à la loi de Gibbs, restent ouvertes. [Preuves de compensation](TST/LangevinCompensation.lean)

## Lot 24f

**Théorème 16.2, compensation des tests non linéaires.** Pour une solution de l’équation en coordonnées $dX=a\,dt+S\,dW$, avec $S$ constante, la formule d’Itô s’applique à un état initial aléatoire $ξ$ mesurable au temps zéro. Pour tout test $f$ de classe $C^2$ à support compact, on retranche à $f(X_t)-f(ξ)$ l’intégrale de la dérive du test, composée du terme de premier ordre et de la contraction de la Hessienne avec $SS^T/2$. Le résidu $M_t$ est intégrable et vérifie $E[M_t\mid\mathcal F_s]=M_s$ presque sûrement pour $0≤s≤t$. La preuve représente les résidus aux deux instants à l’aide des mêmes noyaux d’intégration stochastique. Elle s’applique aux matrices de bruit rectangulaires. [Formule d’Itô et compensation en coordonnées](TSTFinite.lean)

Pour le processus de Langevin du lot 24d issu de la loi de Gibbs, Lean établit ces identités sur la même solution que les bornes de second moment, pour une matrice de bruit carrée et des canaux browniens filtrés satisfaisant l’hypothèse d’indépendance par paires de MathFin. Pour conclure le théorème 16.2, il reste à relier dans Lean ce résidu en coordonnées au générateur du lot 24e lorsque $SS^T=2R$, à en déduire l’équation faible des marginales et à identifier son évolution à la loi constante de Gibbs. [Application à la solution de Langevin](TSTStationary.lean)

## Lot 24g

**Théorème 16.2, équation faible des marginales de Langevin.** Soit $X$ la solution du lot 24f, issue d’une variable de loi de Gibbs, avec un potentiel $H$ de classe $C^1$ à gradient globalement lipschitzien et une matrice de bruit carrée constante $S$ telle que $SS^T=2R$. Pour chaque observable euclidienne $f$ de classe $C^2$ à support compact, Lean identifie le compensateur d’Itô en coordonnées à $\int_0^t Lf(X_s)\,ds$. La propriété d’espérance conditionnelle du lot 24f montre alors que $f(X_t)-\int_0^t Lf(X_s)\,ds$ est une martingale.

Sous les hypothèses de moment et de bruit filtré du lot 24f, les lois $\rho_t$ de cette solution ont un second moment fini et vérifient, sur tout horizon fini,

$$
\int f\,d\rho_t = \int f\,d\rho_0 + \int_0^t \!\int Lf\,d\rho_s\,ds.
$$

Lorsque $J^T=-J$ et que la densité de Gibbs est normalisée, le lot 24c établit que le flot constant de Gibbs vérifie la même équation avec la même loi initiale. Il reste à démontrer que ces deux évolutions coïncident pour établir l’invariance de Gibbs. [Équation faible pour le processus construit](TSTStationary.lean)

## Lot 24h

**Théorème 16.2, comparaison de deux évolutions faibles.** Pour toute solution faible, l’espérance d’une observable continue à support compact est continue en temps. Pour un test $C^2$ à support compact du générateur de Langevin, Lean identifie aussi sa dérivée temporelle à l’espérance de $Lf$. En particulier, si la loi initiale est celle de Gibbs, cette dérivée est nulle à l’instant initial sous les hypothèses de stationnarité du lot 24c.

Pour comparer deux solutions $\rho$ et $\nu$ de même loi initiale, on choisit un test dépendant du temps $u(s,x)$ dont les tranches spatiales sont $C^2$ à support compact. Sa dérivée temporelle existe en norme uniforme et a un support spatial compact à chaque instant. Supposons que $u(T,\cdot)$ approche l’observable $f$ à une erreur uniforme $\delta$ près et que $|\partial_su+Lu|\leq\varepsilon$ sur $[0,T]$. La formule de dérivation de l’espérance donne

$$
\left|\int f\,d\rho_T-\int f\,d\nu_T\right|\leq 2\delta+2T\varepsilon.
$$

Lean prouve que les tests $C^2$ à support compact distinguent les mesures de probabilité. Si l’on construit ces approximations avec des erreurs arbitrairement petites pour chaque test terminal, les deux lois au temps $T$ coïncident. Ce critère s’applique aux marginales du lot 24g et au flot constant de Gibbs. Pour préparer la construction, Lean établit qu’une dérive de constante de Lipschitz $K$ admet, à chaque échelle $r>0$, une approximation lisse de constante de Lipschitz au plus $K$ et d’erreur uniforme au plus $Kr$. La construction des tests rétrogrades pour la dérive générale $(J-R)\nabla H$ reste ouverte. [Comparaison, critère d’unicité et régularisation](TST/LangevinDuality.lean)

## Lot 24i

**Théorème 16.2, troncature spatiale des tests rétrogrades.** Pour chaque rayon $r>0$, Lean construit une fonction lisse $\chi_r$ comprise entre zéro et un, égale à un sur la boule de rayon $r$ et nulle à partir du rayon $2r$. Ses dérivées premières et secondes sont bornées respectivement par $A/r$ et $B/r^2$, avec des constantes indépendantes de $r$. Multiplier une famille bornée $u$ de classe $C^2$ en espace et dérivable en temps en norme uniforme par $\chi_r$ donne un test compact du lot 24h. Toute donnée terminale à support compact est préservée dès que son support est contenu dans la boule intérieure.

Pour $L$ le générateur de Langevin, Lean calcule le résidu $(\partial_t+L)(\chi_r u)$. À l’intérieur de la boule ouverte de rayon $r$, il coïncide avec celui de $u$. Au-delà de $2r$, il est nul. Dans la couronne fermée, les termes supplémentaires sont $uL\chi_r$ et les produits de dérivées premières de $u$ et de $\chi_r$ pondérés par $R$. Une borne $\varepsilon$ sur le résidu initial jusqu’au rayon $2r$ et une borne $\delta$ sur la somme de ces termes dans la couronne donnent une borne globale $\varepsilon+\delta$. Pour conclure l’invariance, il reste à construire les familles rétrogrades associées à la dérive et à rendre ces deux erreurs arbitrairement petites. [Troncature et estimation du résidu](TST/LangevinCutoff.lean)

## Lot 24j

**Théorème 16.2, troncature à erreur arbitrairement petite.** Pour un potentiel à gradient globalement lipschitzien, les dérivées premières des troncatures du lot 24i compensent la croissance au plus linéaire de la dérive dans chaque couronne. Si la famille rétrograde et ses dérivées spatiales premières sont uniformément bornées sur l’horizon considéré, la contribution supplémentaire dans chaque couronne est majorée par une constante $C$ indépendante du rayon $r\geq 1$.

Lean construit la moyenne des troncatures aux rayons $a,3a,\ldots,3^{N-1}a$, avec $a$ assez grand pour contenir le support du test terminal. Chaque point appartient à au plus une des couronnes fermées $[r,2r]$ en norme. Pour un résidu initial borné par $\varepsilon$, la moyenne donne donc un test compact de même valeur terminale dont le résidu est borné par $\varepsilon+C/N$. Le nombre de rayons peut être choisi après la famille, même si ses bornes dépendent de la précision recherchée.

Il suffit désormais de construire, pour chaque test terminal $C^2$ à support compact et chaque précision, une famille rétrograde sur tout l’espace, de classe $C^2$ en espace, dérivable en temps en norme uniforme, de valeur et gradient uniformément bornés, avec le résidu demandé. La construction de ces familles pour la dérive générale reste ouverte. [Preuve et réduction au problème sur tout l’espace](TST/LangevinAnnuli.lean)

## Lot 24k

**Théorème 16.2, construction de la candidate rétrograde.** Pour une dérive $b$ de constante de Lipschitz $K$, on utilise la solution additive $X^x$ issue de $x$ et un même conducteur continu adapté. À l’horizon $T$, on pose $u(s,x)=\mathbb E[f(X^x_{T-s})]$ pour $0\leq s\leq T$. Lean démontre que $u(T,x)=f(x)$, que $|u|$ est borné par la borne de $|f|$ et que l’espérance est continue en temps à état initial fixé. Tout test terminal $C^2$ à support compact est globalement lipschitzien. Si $A$ est sa constante de Lipschitz, la constante spatiale de $u(s,\cdot)$ est au plus $A e^{K(T-s)}$.

La solution redémarrée avec les accroissements futurs du conducteur coïncide trajectoire par trajectoire avec la solution initiale. Lorsque la trajectoire des accroissements futurs est indépendante de l’état au temps $s$ et a la même loi que le conducteur initial, les opérateurs d’espérance satisfont $P_{s+t}f=P_s(P_tf)$.

À l’échelle de lissage $r$, il existe une dérive lisse de même borne de Lipschitz et d’erreur uniforme au plus $Kr$. Pour une durée $t$, l’erreur entre les deux espérances est au plus $A e^{Kt}Krt$, uniformément en $x$. À covariance fixée $SS^T=2R$, pour une tranche déjà reconnue $C^2$, une perturbation uniforme $\delta$ de la dérive modifie la valeur du générateur sur cette tranche d’au plus $A e^{KT}\delta$. Pour appliquer le lot 24j à la candidate brownienne, il reste à établir sa régularité spatiale $C^2$ pour la dérive lissée et sa dérivabilité en temps en norme uniforme avec l’équation rétrograde correspondante. [Construction et preuves sur les espérances](TST/LangevinExpectation.lean)

## Lot 24l

**Théorème 16.2, approximation spatiale du test rétrograde.** Soit $u(s,x)$ l’espérance construite au lot 24k. Pour un noyau lisse normalisé de rayon $r$, on pose $v(s)=f+φ*(u(s)-f)$. Chaque tranche de $v$ est de classe $C^2$ et $v(T)=f$. Si $A$ est une constante de Lipschitz de $f$ et $L=Ae^{KT}$, l’erreur uniforme entre $u$ et $v$ est au plus $(L+A)r$ sur tout l’horizon. La constante de Lipschitz spatiale de $v$ est au plus $L+2A$, indépendamment de $r$. Ces estimations valent pour une dérive lipschitzienne et un conducteur continu adapté.

Pour une transition de durée $t$, la différence uniforme entre $φ*(P_t f)$ et $P_t(φ*f)$ est au plus $Ae^{Kt}Krt$. Lean obtient cette borne en translatant la dérive, puis en intégrant sur les translations du noyau. L’estimation contrôle l’erreur par unité de temps quand $t$ tend vers zéro. Pour appliquer le lot 24j par cette voie, il reste à relier les transitions browniennes au générateur, à établir la régularité temporelle exigée et à borner le résidu de la famille corrigée au temps terminal. [Preuves de régularisation spatiale](TST/LangevinSpatial.lean)

## Lot 24m

**Théorème 16.2, dérivée temporelle des transitions browniennes.** Pour un état initial déterministe $x$ et un facteur de bruit vérifiant $SS^T=2R$, la trajectoire du lot 24k satisfait l’équation faible sur tout horizon fini, sous les hypothèses browniennes du lot 24g. La preuve réutilise la compensation d’Itô pour cette trajectoire et ses seconds moments avec la condition initiale constante $x$.

Pour un test $f$ de classe $C^2$ à support compact et le générateur $L$ de Langevin, Lean démontre $\partial_t P_t f=P_t(Lf)$. La dérivée existe en norme uniforme sur tout compact fixé d’états initiaux, avec dérivée unilatérale aux extrémités d’un horizon positif. La preuve établit la continuité conjointe en temps et état initial des espérances de tests continus bornés, puis intègre le taux dans l’espace des fonctions continues sur le compact. Pour la famille rétrograde $u(s)=P_{T-s}f$, la dérivée vaut donc $-P_{T-s}(Lf)$. Pour conclure par les tests du lot 24l, il reste à contrôler leur résidu, ce qui demande de relier ce taux au générateur agissant sur les tranches spatiales lissées et de traiter la correction terminale et la troncature. [Passage à la norme uniforme sur un compact](TST/LangevinTransition.lean) · [Application aux trajectoires browniennes](TSTStationary.lean)

## Lot 24n

**Théorème 16.2, invariance de Gibbs sous les hypothèses conjointes sur les accroissements.** Sur tout horizon fini $T$, Lean construit les tests rétrogrades compacts de la preuve de dualité. Pour un test terminal $f$ de constante de Lipschitz $A$, une dérive de constante $K$ et un noyau de rayon $r$, le défaut dans l’équation rétrograde de la tranche lissée à la durée $q$ est au plus $Ae^{Kq}Kr$, uniformément en l’état initial. La preuve passe à la limite des quotients de différences dans l’estimation de commutation du lot 24l. Une localisation du générateur permet ce passage pour les tranches lissées de classe $C^2$ bornées. [Borne du résidu](TST/LangevinResidual.lean)

Le test terminal lissé a un support compact et approche $f$ à une erreur au plus $Ar$. Un seul rayon permet de respecter les deux tolérances, puis la moyenne des troncatures préserve ce test terminal. La dérivée temporelle uniforme sur la boule qui contient le support de chaque troncature suffit à obtenir la dérivée de la fonction tronquée en norme uniforme sur tout l’espace. [Construction des tests rétrogrades](TST/LangevinBackward.lean)

Pour le bruit filtré des lots précédents, avec $SS^T=2R$, la dernière déclaration suppose explicitement que la trajectoire des accroissements futurs du bruit multiplié par $S$ est indépendante de la filtration passée et a la même loi que la trajectoire initiale de ce bruit. Sous ces hypothèses, la solution adaptée issue de Gibbs conserve la loi de Gibbs à tout temps positif ou nul. Le lot 24o déduit ces propriétés des coordonnées browniennes et achève la preuve. [Invariance des marginales de la solution](TSTStationary.lean)

## Lot 24o

**Théorème 16.2 — Existence et invariance dans une classe lipschitzienne (p. 61).** Pour $R$ symétrique définie positive et $J$ antisymétrique, Lean vérifie l’équation du manuscrit avec le facteur $S=\sqrt{2R}$. Pour tout état initial adapté de second moment fini, la solution forte existe sur tout l’axe des temps positifs ou nuls. Ses trajectoires sont continues, elle est unique pour un même état initial et un même bruit, et son second moment est fini à chaque temps. La preuve vaut dès que $H$ est de classe $C^1$, avec les hypothèses du manuscrit sur le gradient, la normalisation et le moment de Gibbs. [Énoncé et preuve](TSTVectorBrownian.lean)

Le brownien est représenté par une version continue issue de zéro dont les coordonnées sont des browniens standards indépendants. Lean en déduit la loi des accroissements futurs et leur indépendance du passé. Sur le produit de la mesure de Gibbs et de l’espace du bruit, l’évolution jusqu’à tout temps $t$ redonne exactement la mesure de Gibbs. Cette construction exprime directement l’invariance de la mesure par les transitions, même si l’espace de départ ne porte aucune variable initiale de loi de Gibbs. [Preuve de l’invariance des transitions](TSTVectorBrownian.lean)

## Lot 25

**Corollaire 16.3 — Convergence dans le sous-cas fortement convexe (p. 61).** Soient $J=0$, $R=rI$ avec $r>0$, et un potentiel dont la hessienne est minorée par $mI$ avec $m>0$. Si $q_t$ est la loi à l’instant $t$ de la solution du théorème 16.2 issue de $q_0$, et $p$ sa loi de Gibbs, Lean démontre pour toute loi initiale de second moment fini

$$ W_2(q_t,p) \le e^{-rmt} W_2(q_0,p). $$

La preuve fait évoluer deux états initiaux avec le même bruit. Leur distance décroît au taux $rm$ pour chaque trajectoire. En appliquant cette borne à chaque couplage initial et en prenant l’infimum de la norme quadratique de leur écart, on obtient l’inégalité entre les lois. Si $q_0$ est elle-même invariante, la borne à $t=1$ impose $W_2(q_0,p)=0$. Les deux lois ont alors les mêmes intégrales contre tous les tests lisses à support compact et sont égales. [Énoncé du corollaire](TSTConvergence.lean) · [Couplages et distance de Wasserstein](TST/Wasserstein.lean)

## Lot 26

**Proposition 16.4 — Bilan potentiel et convention de flux de moyenne (p. 62).** Pour la dynamique de Langevin du théorème 16.2, posons $\tau=\nabla H$, $D=\tau^\top R\tau$ et $a=\mathrm{tr}(R\,\mathrm{Hess}\,H)$. Lean démontre le bilan d’Itô du potentiel sur un horizon fini. Le terme de dérive est $a-D$ et le terme brownien a pour intégrande $\tau^\top\sqrt{2R}$. La preuve accepte un état initial aléatoire adapté. Elle utilise un potentiel $C^2$ et l’intégrabilité quadratique des produits entre les composantes du gradient et les coefficients de bruit. La dissipation $D$ est positive ou nulle. En dimension un, pour $R=1$ et $H(x)=x^2/2+2\cos x$, Lean vérifie que $a(0)=-1$. [Bilan d’Itô et exemple](TSTPotentialBalance.lean)

Si le potentiel initial est intégrable et si $a$ et $D$ sont intégrables en temps et en probabilité, les débits moyens sont $P_{\rm in}^E=\mathbb E[\max(a,0)]$ et $P_{\rm res}^E=\mathbb E[D]+\mathbb E[\max(-a,0)]$. Sur toute fenêtre, la variation de $\mathbb E[H]$ égale l’apport intégré moins la résolution intégrée. La loi différentielle en découle presque partout. Lorsque la résolution intégrée est strictement positive, le quotient des deux intégrales satisfait A01. Il vaut un dès que les lois aux deux extrémités de la fenêtre coïncident, en particulier à stationnarité. [Bilan moyen et ratio de fenêtre](TSTPotentialBalance.lean)

## Lot 27

**Définition 16.5 — Écart d’une loi à une référence (p. 62).** La tension distributionnelle est la divergence de Kullback–Leibler entre deux lois de probabilité. Lean établit le critère de finitude, l’annulation exactement lorsque les lois coïncident et l’invariance par bijection bimesurable. Une masse de Dirac et une référence attribuant à son atome une probabilité strictement comprise entre zéro et un illustrent l’asymétrie. La divergence de la masse de Dirac vers la référence est finie, tandis que la divergence inverse est infinie. [Définition et propriétés](TST/RelativeDissipation.lean)

**Théorème 16.6 — Dissipation relative pour une référence fixe (p. 62).** Pour la référence de Gibbs $p=Z^{-1}e^{-H}$, les densités régulières $q_t>0$ du flot de Langevin et une mobilité $R$ positive semi-définie, Lean vérifie à chaque temps intérieur où les hypothèses analytiques sont satisfaites

$$
\frac{d}{dt}D_{\mathrm{KL}}(q_t\Vert p)
=-\int q_t\,\nabla\log(q_t/p)^\top R\,\nabla\log(q_t/p)\,dx
=-\mathbb E_{q_t}\!\left[(\tau_{q_t}-\tau_p)^\top R(\tau_{q_t}-\tau_p)\right]\le 0.
$$

Ici $\tau_q=-\nabla\log q$ est le champ de tension de la loi de densité $q$. La preuve part de l’équation faible du théorème 16.2. Elle suppose une densité spatialement $C^2$, une dérivée temporelle continue en espace, la dérivation sous les intégrales des tests lisses à support compact et la finitude locale en temps de la divergence KL. Une majoration intégrable permet de dériver l’entropie sous l’intégrale. L’intégrabilité des produits intervenant dans les deux intégrations par parties élimine le flux de bord. Le courant stationnaire associé à la partie antisymétrique $J$ peut être non nul et sa contribution intégrée à la dérivée de l’entropie vaut zéro. [Passage de l’équation faible aux densités](TST/LangevinDensity.lean) · [Calcul de la dissipation](TST/RelativeDissipation.lean)

## Lot 28

**Proposition 16.7 — Composition et borne d’événement (p. 63).** Pour deux lois jointes de divergence KL finie, lorsque $Y$ prend ses valeurs dans un espace borélien standard, Lean vérifie la décomposition

$$
D_{\mathrm{KL}}(Q_{XY}\Vert P_{XY})
= D_{\mathrm{KL}}(Q_X\Vert P_X)
+ \mathbb E_{Q_X}\!\left[D_{\mathrm{KL}}(Q_{Y\mid X}\Vert P_{Y\mid X})\right].
$$

La divergence conditionnelle est finie presque partout et intégrable sous $Q_X$. La preuve traite aussi les lois données directement par une marginale et un noyau de Markov lorsque $X$ est dénombrable ou que la tribu de $Y$ est dénombrablement engendrée.

Pour tout événement mesurable $E$, Lean démontre l’inégalité de Pinsker avec le logarithme naturel

$$
|Q(E)-P(E)|\leq \sqrt{D_{\mathrm{KL}}(Q\Vert P)/2}.
$$

La preuve applique le lemme de Hoeffding à l’indicatrice de $E$ et couvre les probabilités zéro et un. La forme $2(Q(E)-P(E))^2\leq D_{\mathrm{KL}}(Q\Vert P)$ reste valable lorsque la divergence est infinie. Pour un événement portant sur toute une trajectoire, la borne utilise les lois de trajectoires. [Énoncés et preuves](TST/RelativeComposition.lean)

## Lot 29

**Théorème 16.8 — Passage unidimensionnel avec frontière déclarée (p. 63).** Sur $[a,b]$, on considère une diffusion de dérive $-rV'$ et de variance infinitésimale $2r\varepsilon$, réfléchie en $a$ et absorbée en $b$. Pour $V\in C^2([a,b])$, $r,\varepsilon>0$ et $x\in[a,b]$, Lean démontre que le premier passage en $b$ est presque sûrement fini, intégrable et de moyenne

$$
\mathbb E_x[\tau_b]=\frac{1}{r\varepsilon}\int_x^b e^{V(y)/\varepsilon}
\left(\int_a^y e^{-V(z)/\varepsilon}\,dz\right)dy.
$$

La diffusion est donnée par son problème de martingale. Pour toute fonction test $f$ de classe $C^2$ telle que $f'(a)=0$, le processus $f(X_t)$ compensé par l’intégrale du générateur $Lf=r(\varepsilon f''-V'f')$ jusqu’à $t\wedge\tau_b$ est une martingale. Cette formulation suppose une réalisation continue adaptée qui reste en $b$ après sa première visite. Lean vérifie que la double intégrale définit une fonction $u$ satisfaisant $Lu=-1$, $u'(a)=0$ et $u(b)=0$ lorsque $a<b$. L’identité aux temps tronqués donne la finitude de l’espérance par convergence monotone. La convergence dominée annule ensuite le terme résiduel. Le cas $a=b$ donne un temps nul.

À potentiel, intervalle, point initial et $\varepsilon$ fixés, multiplier $r$ par $k>0$ divise le temps moyen par $k$. Pour un potentiel constant, la formule se réduit à $((b-a)^2-(x-a)^2)/(2r\varepsilon)$. [Énoncés et preuves](TST/FirstPassage.lean)

## Lot 30

**Proposition 16.9 — Existence d’un potentiel d’un champ (p. 64).** Soit $v$ un champ de classe $C^1$ sur un ouvert simplement connexe $U\subseteq\mathbb R^d$. Lean démontre l’équivalence

$$
\exists H,\ \nabla H=v\text{ sur }U
\quad\Longleftrightarrow\quad
\forall x\in U,\ \forall i,j,\quad \partial_j v_i(x)=\partial_i v_j(x).
$$

La nécessité découle de la symétrie des dérivées secondes. Pour la réciproque, le lemme de Poincaré donne l’additivité des intégrales sur les segments de chaque boule contenue dans $U$. On subdivise un chemin continu en morceaux contenus dans ces boules et on additionne les variations locales. Une subdivision de l’homotopie en rectangles montre que les contributions intérieures s’annulent. La simple connexité garantit donc que la somme entre deux points est indépendante du chemin. Depuis un point de base fixé, elle définit un potentiel sur tout $U$, même lorsque $U$ n’est pas convexe. [Preuve de l’invariance par homotopie](TST/PathIncrements.lean)

Deux potentiels du même champ diffèrent d’une constante sur $U$. L’existence d’un potentiel ne suffit pas pour normaliser le poids de Gibbs. Sur $\mathbb R$, le champ $v(x)=-x$ a pour potentiel $H(x)=-x^2/2$, et $e^{-H(x)}\geq 1$ partout. Lean démontre que ce poids n’est pas intégrable. [Énoncés et preuves](TST/FieldPotential.lean)

## Lot 31

**Théorème 16.10 — Objectif de score matching en convention tensionnelle (p. 64).** Pour une densité de données $p$, le champ tensionnel est $\tau=-\nabla\log p$. Si $\int \nabla\cdot(pv)\,dx=0$, Lean établit

$$
\frac12\mathbb E_p\|v-\tau\|^2
=\underbrace{\mathbb E_p\!\left[\frac12\|v\|^2-\nabla\cdot v\right]}_{J(v)}
+\underbrace{\frac12\mathbb E_p\|\tau\|^2}_{C}.
$$

La preuve utilise la loi de densité $p$ du lot 27. Elle suppose $p$ mesurable et non négative, $p$ et les composantes de $v$ différentiables presque partout au sens de Lebesgue, et les deux normes au carré et la divergence de $v$ intégrables sous la loi des données. La divergence de $pv$ doit être intégrable au sens de Lebesgue. La preuve traite aussi les zéros de $p$, où sa dérivée s’annule aux points de différentiabilité. Si le terme de bord est non nul, il faut ajouter $\int \nabla\cdot(pv)\,dx$ au membre de droite.

Pour $v=\nabla H$, Lean identifie la divergence au laplacien de mathlib et obtient $J(\nabla H)=\mathbb E_p[\|\nabla H\|^2/2-\Delta H]$. Le facteur $Z^{-1}$ de $Z^{-1}e^{-H}$ disparaît du champ tensionnel pour tout $Z>0$. Le calcul de cet objectif ne requiert donc pas la constante de normalisation du modèle.

Lorsque le terme de bord est nul, $J(v)\geq -C$, avec égalité exactement si $v=\tau$ presque partout sous la loi des données. Ce résultat porte sur l’espérance sous la loi réelle. Il ne garantit ni que la famille de modèles choisie atteigne cette borne, ni qu’un échantillon fini suffise pour retrouver le champ. [Énoncés et preuves](TST/ScoreMatching.lean)

## Lot 32

**Théorème 17.2 — Une loi jointe exacte peut ne pas identifier l’intervention (p. 65).** Soient $U,V$ deux variables normales standard indépendantes. Les deux modèles ont la même équation $X=U$. L’intervention $\operatorname{do}(X=x)$ remplace cette équation par $X=x$ et conserve l’équation de $Y$ ainsi que la loi des bruits.

| Modèle | Équation de $Y$ | Couple observé | $Y$ après intervention | Moyenne après intervention |
|---|---|---|---|---|
| $S_A$ | $Y=X+V$ | $(U,U+V)$ | $x+V$ | $x$ |
| $S_B$ | $Y=U+V$ | $(U,U+V)$ | $U+V$ | $0$ |

Lean vérifie l’égalité des lois jointes et calcule leur matrice de covariance $\begin{pmatrix}1&1\\1&2\end{pmatrix}$, qui est définie positive. Dans cette classe de deux modèles, la loi observationnelle exacte détermine la moyenne après intervention si et seulement si $x=0$.

**Conséquence pour l’estimation.** Les échantillons de $n$ couples indépendants ont la même loi dans les deux modèles pour tout $n$. Pour toute estimation mesurable $T$ fondée sur ces observations, avec $m_S(x)=\mathbb E_S[Y\mid\operatorname{do}(X=x)]$, Lean démontre aussi

$$
\exists S\in\{S_A,S_B\},\qquad
\Pr_S\!\left(\left|T-m_S(x)\right|\geq \frac{|x|}{2}\right)\geq \frac12.
$$

Pour $x\ne 0$, augmenter la taille de l’échantillon ne suffit donc pas à garantir une estimation précise dans les deux modèles. Des données d’intervention ou des hypothèses excluant l’un des modèles peuvent lever cette ambiguïté. [Énoncés et preuves](TST/CausalIdentification.lean)

## Lot 33

**Théorème 17.3 — Erreur d’une moyenne conditionnelle par cellule fixe (p. 66).** On observe $N$ couples indépendants de même loi $(X,Y)$, avec $a\leq Y\leq b$ presque sûrement. La cellule mesurable $B$ est fixée avant l’échantillonnage et $\Pr(X\in B)>0$. On note $s$ l’ensemble des indices pour lesquels $X_i\in B$, $n_B$ son cardinal, $\hat m_B$ la moyenne des réponses retenues et $m_B=\mathbb E[Y\mid X\in B]$.

Pour chaque sélection $s$ de probabilité positive avec $n_B>0$, et pour $0<\delta<1$, Lean démontre que, conditionnellement à cette sélection, la borne suivante vaut avec probabilité au moins $1-\delta$.

$$
|\hat m_B-m_B|\leq r_B,\qquad
r_B=(b-a)\sqrt{\frac{\log(2/\delta)}{2n_B}}.
$$

La preuve représente l’échantillon par la loi produit des couples. Elle établit que le conditionnement par toutes les indicatrices conserve l’indépendance et donne à chaque couple retenu la loi conditionnée par $X\in B$. Le lemme de Hoeffding et les deux bornes de queue donnent le rayon $r_B$, y compris lorsque $a=b$.

Si une version $m$ de la moyenne conditionnelle est $L_m$-lipschitzienne sur $B\cup\{x_*\}$ et si chaque point de $B$ est à distance au plus $h$ de $x_*$, alors $|m_B-m(x_*)|\leq L_m h$. Lean vérifie que **sur le même événement**, $|\hat m_B-m(x_*)|\leq r_B+L_m h$. La garantie porte sur la moyenne. Elle ne fournit pas d’intervalle de prédiction pour une nouvelle réponse et ne s’applique pas à une cellule vide. [Énoncés et preuves](TST/CellMean.lean)

## Lot 34

**Proposition 17.4 — Covariance retardée en modèle linéaire discret (p. 67).** Soit un processus centré de second moment fini, avec $X_{k+1}=A_d X_k+e_k$ presque sûrement. La covariance retardée $C_1$ place l’état futur en ligne et l’état présent en colonne. Lean établit d’abord l’identité à un pas

$$
\mathbb E[X_{k+1}X_k^\top]=A_d\,\mathbb E[X_kX_k^\top]+\mathbb E[e_kX_k^\top].
$$

La preuve utilise seulement la constance de $\Sigma=\mathbb E[X_kX_k^\top]$ au cours du temps pour la partie stationnaire. Si $\mathbb E[e_kX_k^\top]=0$ et $\Sigma\succ0$, Lean démontre à tout instant $C_1=A_d\Sigma$ et **$A_d=C_1\Sigma^{-1}$**. L’orthogonalité du résidu à l’état présent suffit, même si les deux variables sont dépendantes.

**Portée prédictive.** Pour deux états centrés $X,Y$ de second moment fini, posons $A=\mathbb E[YX^\top]\Sigma^{-1}$ avec $\Sigma=\mathbb E[XX^\top]\succ0$. Sans supposer de dynamique structurelle, Lean établit, pour toute matrice $B$ et pour $R(B)=\mathbb E\|Y-BX\|^2$,

$$
R(B)=R(A)+\operatorname{tr}\!\left((B-A)\Sigma(B-A)^\top\right).
$$

Le terme supplémentaire est strictement positif dès que $B\ne A$. La matrice $A$ est donc l’unique prédicteur linéaire optimal pour cette erreur. Ce critère ne permet à lui seul de conclure ni au caractère markovien du processus observé, ni à un effet causal. [Énoncés et preuves](TST/DiscreteLag.lean)

## Lot 35

**Théorème 17.6 — Identification d’un effet sous ajustement déclaré (p. 67).** Soient $Z$ le contexte avant l’action, $A$ l’action observée, $Y$ la réponse observée et $Y(a)$ la réponse potentielle sous l’action $a$. La preuve suppose la consistance ($Y=Y(a)$ lorsque $A=a$), l’échangeabilité conditionnelle ($Y(a)\perp A\mid Z$) et la positivité ($\Pr(A=a\mid Z=z)>0$ pour $P_Z$-presque tout $z$).

Lean identifie d’abord la loi conditionnelle de $Y(a)$ sachant $Z=z$ à celle de $Y$ sachant $Z=z$ et $A=a$. La positivité permet de passer d’une égalité presque sûre sous la loi de $(Z,A)$ à une égalité pour l’action fixée $a$ dans presque tous les contextes. Pour $Y(a)$ intégrable, en posant $m_a(z)=\mathbb E[Y\mid A=a,Z=z]$, on obtient

$$
\mathbb E[Y(a)]=\int m_a(z)\,dP_Z(z).
$$

Si les hypothèses valent aussi pour $b$, l’effet moyen $\mathbb E[Y(a)-Y(b)]$ est l’intégrale de $m_a-m_b$ sous la même loi marginale $P_Z$. Les deux réponses sont ainsi comparées sur la population entière.

**Lien avec le lot 32.** Deux modèles qui satisfont ces hypothèses pour la même action et reproduisent la même loi observée de $(Z,A,Y)$ donnent la même loi de $Y(a)$. Cette conclusion laisse ouverte la justification des hypothèses causales dans chaque application.

La preuve utilise les lois conditionnelles régulières de mathlib. Elle suppose que l’espace des réalisations et celui des actions sont des espaces boréliens standards, ce qui couvre les actions discrètes usuelles. L’espace des contextes est mesurable et peut être continu. [Énoncés et preuves](TST/CausalAdjustment.lean)

## Lot 36

**Proposition 21.1 — Information attendue et ambiguïté (p. 78).** Une expérience finie associe à chaque modèle $m$ une loi d’observation $p(y\mid m)$. À partir de la loi initiale $\pi$, Lean construit la loi prédictive $p(y)$ et la loi a posteriori $\pi_y$ par la règle de Bayes. Pour des logarithmes naturels, le gain d’information attendu vérifie

$$
\begin{aligned}
\mathcal I
&=\sum_{y:p(y)>0} p(y)D_{\rm KL}(\pi_y\Vert\pi)\\
&=\sum_{m,y}\pi(m)p(y\mid m)\log\frac{p(y\mid m)}{p(y)}\\
&=H(\pi)-\sum_y p(y)H(\pi_y)\geq 0.
\end{aligned}
$$

Le gain est nul exactement lorsque le modèle et l’observation sont indépendants. Cela équivaut à retrouver la loi initiale après chaque observation de probabilité positive. Les modèles de probabilité initiale nulle gardent une probabilité nulle. Pour une observation impossible, le code utilise le vecteur nul et démontre que sa contribution à la somme est nulle.

**Une observation peut augmenter l’ambiguïté.** Dans l’exemple du manuscrit, les deux modèles ont pour probabilités initiales $9/10$ et $1/10$. Ils donnent respectivement à l’observation $y=1$ les probabilités $1/9$ et $1$. Lean vérifie que $p(1)=1/5$ et que cette observation rend les deux modèles équiprobables. L’entropie augmente strictement pour cette observation. En moyenne sur toutes les observations, elle diminue strictement.

**Deux expériences successives.** Lorsque la seconde expérience dépend de la première observation et utilise la loi a posteriori correspondante, Lean démontre que le gain total est la somme du premier gain et de l’espérance des gains de la seconde expérience. [Énoncés et preuves](TST/Experiment.lean)

## Lot 37

**Théorème 21.2 — Valeur bayésienne d’une observation pure (p. 79).** Une observation pure laisse inchangés l’état physique, l’ensemble fini non vide des actions admissibles et les coûts $L(m,a)$. Le risque optimal sous la loi $p$ est $V(p)=\min_a\sum_m p(m)L(m,a)$. Avant déduction du coût de la mesure, Lean démontre

$$
0\leq \mathrm{VOI}(e)
=V(\pi)-\sum_y p(y)V(\pi_y)
\leq V(\pi)-\sum_m\pi(m)\min_a L(m,a).
$$

L’agent peut ignorer l’observation. À l’autre extrême, connaître exactement le modèle donne la borne supérieure. Si une même action est optimale pour chaque modèle de probabilité initiale positive, toute observation pure a une valeur nulle. Pour une expérience donnée, Lean établit un critère exact. La valeur est nulle si et seulement si une même action est optimale pour toutes les lois a posteriori issues d’observations possibles.

L’exemple du lot 36 illustre la différence entre information et décision. Pour deviner le modèle avec un coût de 1 par erreur, on peut toujours choisir le modèle initialement le plus probable. Après la mesure, il reste optimal, parfois à égalité. L’information attendue est strictement positive et la valeur de la mesure pour cette tâche est nulle.

**Définition 21.3 — Deux niveaux d’équivalence.** Les coûts $(0,1)$ et $(0,100)$ donnent la même action optimale. Si le premier modèle a une probabilité de $0{,}9$ et le modèle de coûts $(20,0)$ une probabilité de $0{,}1$, les risques des deux actions sont $(2,0{,}9)$. Remplacer $(0,1)$ par $(0,100)$ donne $(2,90)$ et inverse le choix. Lean vérifie ces préférences strictes.

**Proposition 21.4 — Quotient de décision terminale (p. 79).** Pour des actions admissibles communes, regrouper les modèles de coûts identiques préserve le risque de chaque action, la valeur et l’ensemble des actions optimales. Une observation qui laisse inchangées les probabilités des classes a donc une valeur nulle pour cette décision terminale. Le résultat ne couvre pas les transitions futures. Lean démontre aussi que minimiser une approximation uniforme des coûts à $\varepsilon$ près entraîne un regret d’au plus $2\varepsilon$ dans chaque modèle.

[Énoncés et preuves du lot 37](TST/Decision.lean)

## Lot 38

**Théorème 21.5 — Récurrence finie avec observations (p. 80).** Une politique causale choisit une action avant de recevoir la prochaine observation. La suite de ses actions peut dépendre de toutes les observations reçues. Lean évalue son coût moyen en sommant sur les états latents, les transitions et les observations. Il vérifie séparément les contraintes de sûreté sur tous les chemins possibles, y compris les états intermédiaires couverts par le contrat de chaque action.

La croyance $b$ est une loi de probabilité sur un ensemble fini. Lean démontre que le support de la croyance mise à jour $b^{a,y}$ contient exactement les états accessibles depuis le support de $b$ par une transition et une observation de probabilités positives. Cette correspondance suppose que les noyaux décrivent toutes les possibilités physiques aux instants d’observation. Si un chemin physiquement possible a une probabilité nulle dans le modèle, la garantie ne le couvre pas.

Le coût terminal vaut $g(b)$ sur les croyances autorisées et $+\infty$ ailleurs. Le minimum vide vaut $+\infty$. Pour des coûts réels, la récurrence est

$$
J_{n+1}(b)=\min_{a\in A_{\mathrm{sûr}}(b)}
\left\{\sum_z b(z)c(z,a)+\sum_{y:p(y\mid b,a)>0} p(y\mid b,a)J_n(b^{a,y})\right\}.
$$

Lean prouve que cette valeur est une borne inférieure du coût de toute politique admissible. Quand elle est finie, choisir une action minimisante à chaque branche accessible donne une politique admissible qui l’atteint. La valeur est infinie exactement quand aucune politique ne respecte toutes les contraintes sur l’horizon fixé. Une seule branche de probabilité positive sans continuation admissible suffit à écarter une action.

**Exemple 21.6 — L’attente consomme la possibilité d’agir.** Le réservoir gagne une unité par pas, avec une limite de 3. Les deux actions disponibles sont attendre et mesurer parfaitement sans compenser l’arrivée d’eau. Si la croyance attribue une probabilité strictement positive au niveau 3, les deux actions sont exclues. Depuis le niveau 2 connu, un pas est possible, mais aucune politique ne reste sûre pendant deux pas.

[Énoncés et preuves du lot 38](TST/Sequential.lean)

## Lot 39

**Théorème 21.7 — Une borne uniforme élémentaire (p. 81).** Pour $K$ options fixes et $0<\delta<1$, Lean construit un événement de probabilité au moins $1-\delta$ sur lequel, simultanément pour toute option $i$ et tout $n\geq 1$,

$$
\left|\overline Y_{i,n}-\mu_i\right|\leq
(b-a)\sqrt{\frac{\log(K\pi^2 n^2/(3\delta))}{2n}}.
$$

La preuve utilise des observations indépendantes **au sein de chaque option**, bornées presque sûrement dans $[a,b]$ et de moyenne constante $\mu_i$. Elle s’applique donc aux suites i.i.d. du manuscrit. Elle autorise aussi des lois différentes de même moyenne et une dépendance entre options. Pour chaque couple $(i,n)$, la [borne de Hoeffding](TST/CellMean.lean) donne une probabilité d’échec d’au plus $6\delta/(K\pi^2 n^2)$. En sommant sur tous les préfixes et toutes les options, on obtient $\delta$.

Le même événement couvre les nombres d’observations choisis au fil de l’expérience et à tout instant d’arrêt fini. Le calcul porte toujours sur les $n$ premières observations de la suite fixée pour l’option. On peut intersecter les intervalles avec $[a,b]$. Une option jamais observée conserve cet intervalle entier.

**Corollaire 21.8 — Élimination sans perdre un minimum (p. 81).** À chaque tour, on peut retirer une option $i$ si sa borne inférieure $L_i$ dépasse strictement la plus petite borne supérieure parmi les options actives. Lean montre alors qu’une option active a une moyenne strictement inférieure à $\mu_i$. Sur l’événement précédent, toutes les options initialement optimales restent présentes à chaque tour, y compris en cas d’égalité des moyennes.

[Énoncés et preuves du lot 39](TST/Adaptive.lean)

## Lot 40

**Proposition 21.9 — Conservation de la vérité et décisions communes (p. 81).** Après chaque observation, on garde les modèles dont les réponses possibles, erreurs déclarées comprises, incluent la réponse observée. Lean vérifie que les ensembles successifs décroissent et qu’un modèle initial reste présent exactement tant qu’il est compatible avec toutes les observations reçues. Si le vrai modèle satisfait ces conditions, l’ensemble reste non vide et toute action sûre pour tous les modèles restants est sûre pour lui. L’existence d’une telle action reste à vérifier pour la tâche considérée.

Une mise à jour vide signifie que chaque modèle initial a été contredit au moins une fois. À l’inverse, un ensemble non vide ne garantit pas à lui seul que le vrai modèle figure encore parmi les candidats.

**Proposition 21.10 — Information pure et coût minimax (p. 82).** Pour les mêmes actions et les mêmes coûts avant et après observation, Lean démontre

$$
\max_{y:\mathcal M^+(e,y)\ne\varnothing} V_{\max}(\mathcal M^+(e,y))
\leq V_{\max}(\mathcal M),\qquad
V_{\max}(\mathcal M)=\min_a\max_{m\in\mathcal M} L(m,a).
$$

Le maximum est atteint même si les réponses possibles sont en nombre infini, car elles ne produisent qu’un nombre fini de sous-ensembles de modèles. Pour un ensemble fini non vide d’actions, Lean établit l’existence des minima. La preuve générale s’applique aussi à un ensemble quelconque d’actions lorsque ces minima existent.

**Quand le gain est-il strict ?** Pour des actions communes en nombre fini non nul, chaque réponse possible doit permettre de choisir une action dont le coût est strictement inférieur à la valeur minimax initiale dans tous les modèles encore compatibles. Cette condition est nécessaire et suffisante. Une seule réponse compatible avec tous les modèles suffit donc à annuler le gain dans le pire cas.

Dans l’exemple binaire du lot 36, la réponse $0$ identifie le modèle mais la réponse $1$ laisse les deux modèles possibles. Pour la tâche de classification du lot 37, Lean vérifie conjointement que l’information attendue est strictement positive et que les gains bayésien et minimax sont tous deux nuls.

[Énoncés et preuves du lot 40](TST/RobustDecision.lean)

## Lot 41

**Coût de transport pondéré (p. 83).** Pour deux lois sur $\mathbb R^d$, le module reprend les [couplages du chapitre 16](TST/Wasserstein.lean) et définit

$$
W_{2,G}^2(q,p)=\inf_{\gamma\in\Gamma(q,p)}
\int (x-y)^\top G(x-y)\,d\gamma(x,y).
$$

Le coût est fini pour des lois de probabilité de second moment fini. Lean retrouve exactement la distance de Wasserstein du chapitre 16 pour $G=I$. Il vérifie aussi que le coût de transport d’une loi vers elle-même est nul et que $W_2(\delta_x,\delta_y)=\lVert x-y\rVert$.

**Proposition 22.1 — Borne sur tout déplacement de particules.** Pour $T\geq 0$, des positions initiale et finale mesurables et des trajectoires presque sûrement absolument continues, Lean démontre

$$
W_{2,G}^2(q_0,q_T)\leq
T\,\mathbb E\!\int_0^T \dot X_t^\top G\dot X_t\,dt.
$$

La preuve intègre d’abord une inégalité quadratique le long de chaque trajectoire absolument continue. La loi jointe des positions aux deux extrémités fournit ensuite un couplage des lois initiale et finale. La borne reste valable pour une matrice symétrique positive semi-définie. Dans ce cas, un déplacement non nul peut avoir un coût nul. La preuve donne une borne et ne garantit pas que les commandes physiques permettent de l’atteindre.

**Proposition 22.2 — Changement linéaire de coordonnées.** Pour toute matrice inversible $B$, Lean vérifie que $G_y=B^{-\top}GB^{-1}$ reste définie positive lorsque $G$ l’est et que

$$
W_{2,G_y}(B_\#q,B_\#p)=W_{2,G}(q,p).
$$

L’application de $B$ puis de son inverse aux couplages donne les deux inégalités sans supposer que l’infimum est atteint.

[Énoncés et preuves du lot 41](TST/Transport.lean)

## Lot 42

**Proposition 22.3 — Dissipation dès que le minimum existe (p. 84).** Pour un pas constant $h>0$, le schéma de Jordan–Kinderlehrer–Otto (JKO) choisit une loi $q_{k+1}$ qui minimise la somme de la divergence KL à la référence $p$ et du coût de déplacement depuis $q_k$ divisé par $2h$. La loi courante est une candidate admissible dont le coût de déplacement est nul. En la prenant comme terme de comparaison à chaque pas, Lean démontre

$$
D_{\mathrm{KL}}(q_n\Vert p)+
\sum_{k=0}^{n-1}\frac{W_{2,G}^2(q_{k+1},q_k)}{2h}
\leq D_{\mathrm{KL}}(q_0\Vert p).
$$

Si la divergence initiale est finie, elle borne donc la dépense cumulée de transport. Cette inégalité ne fixe aucune vitesse de convergence. [Dissipation et somme sur les pas](TST/JKO.lean)

**Théorème 22.4 — Existence et unicité sur un support fini fixé (p. 84).** On fixe des points distincts, une matrice $G$ symétrique définie positive et une loi de référence qui donne une masse strictement positive à chaque point. Toute loi courante sur ce support admet une unique loi minimisante au pas suivant, même si certaines de ses masses sont nulles.

- [Problème sur le simplexe](TST/FiniteJKO.lean). La compacité des matrices de couplage et la continuité de la fonction objectif donnent l’existence. Le mélange de couplages prouve la convexité du coût optimal. La stricte convexité de la divergence KL entraîne l’unicité de la loi, sans assurer celle du couplage.
- [Équivalence avec les mesures](TST/AtomicJKO.lean). Lean représente tout couplage des lois à support fini par une matrice et vérifie les deux marginales. Il démontre que les sommes finies donnent exactement la divergence KL et le coût pondéré du lot 41. Le théorème `unique_atomic_step` établit ainsi l’unicité pour la fonction objectif de la proposition 22.3 restreinte à ces lois.

## Lot 43

**Proposition 22.5 — Variation de KL par le courant (p. 84).** Soit $p$ une densité de référence fixe. Si $q_t$ satisfait l’équation de continuité $\partial_t q_t + \nabla\cdot(q_t v_t)=0$, la variation de KL vaut

$$
\frac{d}{dt}D_{\mathrm{KL}}(q_t\Vert p)
=\int q_t\,\nabla\log(q_t/p)^\top v_t\,dx.
$$

La structure `RegularAt` précise les hypothèses locales sur les densités de probabilité strictement positives. La divergence reste finie au voisinage de l’instant considéré, une borne intégrable permet de dériver sous l’intégrale et les conditions d’intégration par parties éliminent les termes de bord. Le [lemme de dérivation](TST/RelativeDissipation.lean) sert aussi à la preuve du chapitre 16.

À densité $q$ fixée, on ajoute au terme de variation le coût $\frac12\int q\,v^\top R^{-1}v\,dx$ pour une mobilité constante $R$ symétrique définie positive. Si l’information de Fisher relative $I_R$ est finie, le champ $v_*=-R\nabla\log(q/p)$ a un coût fini. Pour tout champ mesurable $v$ de coût fini, Lean calcule l’écart exact entre les valeurs de l’objectif pénalisé $A$,

$$
A(v)-A(v_*)=\frac12\int q\,(v-v_*)^\top R^{-1}(v-v_*)\,dx.
$$

Cet écart s’annule exactement quand $v=v_*$ presque partout pour la loi de densité $q$. Le minimum vaut $-I_R/2$ et la dérivée de KL le long du champ optimal vaut $-I_R$. Pour $p=Z^{-1}e^{-H}$, le courant optimal coïncide avec celui du chapitre 16 pour $J=0$. Cette preuve locale laisse ouverte la convergence générale du schéma JKO. [Variation, minimisation et dissipation](TST/CurrentVariation.lean)

## Lot 44

**Théorème 22.6 — Pas JKO exact vers une référence gaussienne (p. 85).** En dimension un, avec $G=1$, on part de $q_k=\mathcal N(m_k,s_k^2)$ et on fixe $p=\mathcal N(0,\sigma^2)$, avec $s_k,\sigma,h>0$. Parmi toutes les lois de probabilité de second moment fini, l’unique minimiseur de l’objectif JKO du lot 42 est $q_{k+1}=\mathcal N(m_{k+1},s_{k+1}^2)$, où

$$
m_{k+1}=\frac{m_k}{1+h/\sigma^2},
\qquad
s_{k+1}=\frac{s_k+\sqrt{s_k^2+4h(1+h/\sigma^2)}}{2(1+h/\sigma^2)}.
$$

La [preuve Lean](TST/GaussianJKO.lean) donne une borne quantitative. Si $A_h$ désigne l’objectif JKO à ce pas, alors pour toute loi admissible $q$,

$$
A_h(q_{k+1})+D_{\mathrm{KL}}(q\Vert q_{k+1})\le A_h(q).
$$

Pour établir cette borne, `step_gap` utilise le changement de référence dans la KL et le transport affine $y\mapsto m_{k+1}+s_{k+1}(y-m_k)/s_k$. Une comparaison point par point s’intègre sous tout couplage de $q$ et $q_k$, puis passe à l’infimum. L’objectif du candidat est fini. L’égalité des valeurs impose donc une KL nulle, ce qui donne l’unicité dans `exact_step`. Les lois de KL infinie restent dans le domaine avec un objectif infini.

Le théorème `implicit_euler` vérifie les deux récurrences du manuscrit pour la moyenne et l’écart-type. La convergence uniforme des interpolations relève du corollaire 22.7.

## Lot 45

**Corollaire 22.7 — Convergence sur tout horizon fixé (p. 86).** Dans le cadre gaussien unidimensionnel du lot 44, on fixe $m_0\in\mathbb R$, $s_0>0$ et $\sigma>0$. À chaque pas de durée $h>0$, `iterates_minimize` identifie la loi obtenue à l’unique minimiseur JKO. On interpole linéairement les moyennes et les écarts-types successifs pour obtenir $m_h$ et $s_h$. Quand $h$ tend vers zéro par valeurs positives, ces deux fonctions convergent uniformément sur tout intervalle $[0,T]$ vers

$$
m(t)=m_0 e^{-t/\sigma^2},
\qquad
s(t)=\sqrt{\sigma^2+(s_0^2-\sigma^2)e^{-2t/\sigma^2}}.
$$

La [preuve Lean](TST/GaussianJKOLimit.lean) donne des bornes indépendantes de $T$. Pour tout $t\ge 0$, y compris entre deux pas,

$$
|m_h(t)-m(t)|\le h\frac{|m_0|}{\sigma^2},
\qquad
|s_h(t)-s(t)|\le h\left|\frac{1}{s_0}-\frac{s_0}{\sigma^2}\right|.
$$

Le lemme `euler_error` utilise la décroissance des champs de vitesse en fonction de leur argument et le théorème des accroissements finis. L’écart-type exact et son interpolation restent entre $s_0$ et $\sigma$. L’erreur sur la variance $|s_h(t)^2-s(t)^2|$ est donc majorée par $2\max(s_0,\sigma)$ fois la borne sur l’écart-type. Le théorème `uniform_limit` établit ces trois convergences uniformes sur $[0,+\infty[$ et `fixed_horizon` en déduit le corollaire du manuscrit.

## Lot 46

**Théorème 23.1 — Identités et métrique locale (p. 87).** On considère un alphabet fini et des probabilités $p_\theta(i)$ strictement positives, de somme un et de classe $C^3$ sur un ouvert de $\mathbb R^d$. Le score $s_\theta(i)=\nabla_\theta\log p_\theta(i)$ décrit ici la variation par rapport aux paramètres de la loi.

Dans la [preuve Lean](TST/ParametricFisher.lean), deux dérivations de la normalisation donnent

$$
\mathbb E_\theta[s_\theta]=0,\qquad
G(\theta)=\mathbb E_\theta[s_\theta s_\theta^\top]
=-\mathbb E_\theta[\nabla^2_\theta\log p_\theta]\succeq 0.
$$

La matrice de Fisher peut être singulière. Le théorème `kernel` caractérise exactement les directions $v$ de son noyau. Elles vérifient $D_\theta p_\theta(i)v=0$ pour chaque issue $i$. Une telle variation est donc invisible au premier ordre.

Le théorème `kl_expansion` relie cette matrice à la divergence KL sur l’alphabet fini. Pour $v\to 0$,

$$
D_{\mathrm{KL}}(p_\theta\Vert p_{\theta+v})
=\tfrac12 v^\top G(\theta)v + O(\|v\|^3).
$$

Le lemme `cubic_remainder` déduit la borne du reste de la régularité $C^3$ en appliquant le [lemme de Taylor sur un segment](TST/Generator.lean). À paramètre fixé, la même constante convient à toutes les directions pour des déplacements suffisamment petits.

## Lot 47

**Théorème 23.2 — Descente et changement de paramètres (p. 88).** Pour la famille de lois du lot 46, on note $G$ sa matrice de Fisher et $g=\nabla L$ le gradient de l’objectif. Sur tout intervalle où $G$ est définie positive et où une trajectoire vérifie $\dot\theta=-G^{-1}g$, l’objectif est décroissant au sens large. Sa dérivée vérifie

$$
\frac{d}{dt}L(\theta(t))=-g^\top G^{-1}g\le 0.
$$

La dérivée s’annule exactement lorsque $g=0$. Pour un changement local de paramètres $\theta=\phi(\eta)$ de jacobienne inversible $B$, Lean vérifie $s_\eta=B^\top s_\theta$ et $G_\eta=B^\top G_\theta B$. Le théorème `flow_comp` montre qu’une trajectoire exprimée en $\eta$ satisfait après composition avec $\phi$ la même équation de descente en $\theta$. La preuve suppose une trajectoire donnée et laisse ouvertes son existence globale et sa convergence vers un minimum.

**Proposition 23.3 — Condition de descente pour un pas explicite (p. 88).** On fixe $d=G^{-1}g$ au départ du pas. Si le segment de $\theta$ à $\theta-hd$ est dans le domaine et si le gradient y est $\beta$-lipschitzien, alors

$$
L(\theta-hd)-L(\theta)\le -h\,g^\top G^{-1}g+\frac{\beta h^2}{2}\|d\|^2.
$$

Si $G\succeq m\mathrm{Id}$ avec $m>0$, $g\ne 0$ et $\beta>0$, tout pas $0<h<2m/\beta$ garantit une baisse stricte. Cette condition suffit à garantir la descente dans les coordonnées choisies. L’invariance du champ continu ne garantit pas que deux pas d’Euler coïncident après un changement non linéaire de paramètres. [Preuves Lean du lot 47](TST/NaturalGradient.lean)

## Lot 48

**Proposition 23.4 — Deux métriques sur les mêmes régimes (p. 88).** Pour la famille $\mathcal N(\mu,\sigma^2)$ avec $\sigma=e^\rho$, considérons une variation de vitesse $u$ pour la moyenne et $v$ pour le logarithme de l’écart-type. Les carrés des vitesses dans les deux métriques valent

$$
g_{\mathrm{Fisher}}(u,v)=\frac{u^2}{\sigma^2}+2v^2,
\qquad
g_{W_2}(u,v)=u^2+\sigma^2v^2.
$$

La [preuve Lean](TST/GaussianMetrics.lean) calcule la matrice de Fisher à partir des dérivées de la log-densité et des moments de la normale standard jusqu’à l’ordre quatre. Pour Wasserstein, `wasserstein_sq` établit le coût exact entre deux gaussiennes de la droite. Tout couplage coûte au moins $(\mu_1-\mu_2)^2+(\sigma_1-\sigma_2)^2$ et l’emploi d’une même normale standard atteint cette borne. Le théorème `wasserstein_speed` en déduit la vitesse métrique le long de toute courbe différentiable de paramètres.

Pour une variation de la moyenne seule, le rapport des deux carrés de vitesse $g_{W_2}/g_{\mathrm{Fisher}}$ vaut $\sigma^2$. Pour une variation du logarithme de l’écart-type seul, ce rapport vaut $\sigma^2/2$. Le théorème `not_proportional` exclut donc un facteur commun à toutes les directions, même en un point fixé.

**Exemple 23.5 — Redondance et objectif qui ne descend pas au quotient (p. 89).** Pour $\mathcal N(a+b,1)$, les quatre coefficients de Fisher valent un. Son noyau est la droite engendrée par $(1,-1)$. Le déplacement $(a,b)\mapsto(a+t,b-t)$ conserve exactement la loi. Le théorème `factor_iff` établit qu’un objectif dépend seulement de la loi si et seulement s’il s’écrit comme une fonction de $a+b$. C’est le cas de $(a+b)^2/2$. En revanche, la valeur de $a$ change le long de cette droite. Cet exemple est formalisé hors du décompte des 195 résultats.

## Lot 49

**Théorème 23.6 — Contraction de Fisher par un canal fixe (p. 89).** On reprend la famille de lois sur alphabet fini du lot 46. Le canal $T(y\mid i)$ est indépendant du paramètre. Pour chaque sortie possible, le score observé est la moyenne des scores complets pondérée par les probabilités a posteriori de l’[expérience finie](TST/Experiment.lean). La [preuve Lean](TST/FisherChannel.lean) en déduit

$$
s^Y_\theta(y)=\mathbb E_\theta[s^X_\theta(X)\mid Y=y],
\qquad
G_X-G_Y=\mathbb E_\theta[\operatorname{Cov}_\theta(s^X_\theta(X)\mid Y)]\succeq 0.
$$

Le théorème `equality_iff` caractérise la conservation de toute la matrice de Fisher à paramètre fixé. Elle a lieu exactement quand une fonction de la sortie redonne le score complet sur chaque couple entrée-sortie de probabilité strictement positive. Les sorties impossibles ont un poids nul. Si la sortie est indépendante de l’entrée, sa matrice de Fisher est nulle.

**Exemple du § 24.6 — L’information peut survivre à une agrégation.** Pour deux essais de Bernoulli indépendants de paramètre commun $0<\theta<1$, le score du couple dépend seulement du nombre de succès $Y=X_1+X_2$,

$$
s_\theta(X_1,X_2)=\frac{Y-2\theta}{\theta(1-\theta)},
\qquad
G_Y=G_X=\frac{2}{\theta(1-\theta)}.
$$

Les issues $(0,1)$ et $(1,0)$ ont toutes deux une probabilité positive. Elles donnent la même somme, mais seule la première satisfait la garde $X_1=0$. Les preuves `sum_preserves` et `guard_lost` montrent ainsi qu’une agrégation peut conserver toute l’information de Fisher sur le paramètre et perdre l’information nécessaire à une décision. Cet exemple est hors du décompte des 195 résultats.

## Lot 50

Les cinq exemples des §§ 24.1 à 24.5 complètent le [§ 24.6](#lot-49). Les paramètres sont synthétiques. Lean vérifie les égalités sur les réels et encadre les valeurs arrondies par des rationnels. Ces exemples restent hors du décompte des 195 résultats numérotés.

**[Mémoire et tolérance](TST/MemoryExample.lean) (§ 24.1).** La borne uniforme $4e^{-2h}$ respecte la tolérance $0{,}05$ exactement quand $h\geq(\log 80)/2$. À $h=1$ et $t=3$, la borne de queue vaut environ $0{,}53143$ et la borne uniforme $0{,}54134$. Le calcul d’erreur d’état part d’une hypothèse distincte de résidu $0{,}02$. Avec une contraction de taux 2 et une erreur initiale de $0{,}1$, l’erreur à $t=1$ est majorée par $0{,}01+0{,}09e^{-2}\simeq 0{,}02218$. Le modèle scalaire atteint cette borne. Une marge de $0{,}03$ garantit la garde 1-lipschitzienne. Une marge de $0{,}01$ laisse la question ouverte.

**[Sûreté et récupération](TST/FiniteExamples.lean) (§ 24.2).** Dès le deuxième pas, le noyau sûr se stabilise à $\{0,1,2,5\}$ et l’ensemble de récupération vers 0 à $\{0,1,2\}$. Aucun plan d’horizon fini ne garantit le retour de 5 à 0. Un second exemple montre que deux états cachés peuvent chacun admettre une commande sûre sans en avoir une en commun.

**[Information et décision](TST/FiniteExamples.lean) (§ 24.3).** Révéler l’un des deux bits indépendants et uniformes apporte $\log 2$ nats. Pour prédire $Z$, révéler $N$ laisse le coût optimal à $1/2$, tandis que révéler $Z$ le ramène à zéro. Le gain net vaut $0{,}4$ après paiement de la mesure. L’équivalence par $Z$ cesse de convenir si la tâche devient la prédiction de $N$.

**[Élimination séquentielle](TST/AdaptiveExample.lean) (§ 24.4).** Sous les hypothèses de la borne uniforme, il existe un événement de probabilité au moins $0{,}95$ sur lequel deux coûts moyens observés de $0{,}2$ et $0{,}5$ à 1 000 observations chacun impliquent le même ordre des moyennes vraies. Le rayon vaut alors environ $0{,}0967$. À 10 observations, le rayon de $0{,}6887$ laisse même les moyennes inversées compatibles avec les intervalles.

**[Transport gaussien](TST/TransportExample.lean) (§ 24.5).** Pour $\sigma=1$, une moyenne et un écart-type initiaux de 2 et un pas $h=1/2$, l’unique minimiseur JKO a pour moyenne $4/3$ et pour écart-type $(2+\sqrt 7)/3\simeq 1{,}54858$. La diminution stricte de KL couvre le coût quadratique de transport. L’interpolation par une même normale standard réalise la distance de Wasserstein à vitesse constante. La moyenne discrète $4/3$ dépasse la moyenne continue $2e^{-1/2}$.

## Lot 51

**[Proposition 25.2 — Équivalence et raffinement](TST/ContractSignature.lean).** La signature déterministe associe à chaque excitation admissible les trajectoires des canaux observés. Les réalisations peuvent avoir des espaces d’état différents. À initialisation et horizon fixés, l’égalité de ces signatures définit une équivalence. Appliquer la même projection aux deux signatures conserve leur égalité. Cela couvre la restriction des entrées, des temps et des canaux.

Deux réalisations admissibles peuvent donner des réponses différentes. Même si elles coïncident sur un canal, un parent qui lit un autre canal peut les distinguer. Lean donne un exemple à deux bits et démontre une condition suffisante de substitution lorsque la réponse de chaque parent se déduit de la signature choisie.

**[Proposition 25.3 — Composition des erreurs](TST/ContractSignature.lean).** Le supremum des distances entre trajectoires est pris sur les excitations, séparément pour chaque canal. L’inégalité triangulaire donne un budget composé $\varepsilon_j+\eta_j$, même pour des distances éventuellement infinies. Avec une distance symétrique, deux réalisations à distance au plus $\varepsilon_j$ d’une même référence sont à distance au plus $2\varepsilon_j$ l’une de l’autre. Les réponses constantes $0,\varepsilon,2\varepsilon$ atteignent cette borne et réfutent la transitivité pour tout seuil réel $\varepsilon>0$. À seuil nul, on retrouve l’égalité exacte si chaque distance sépare les trajectoires.

**[Proposition 25.4 — Transport des comptes et des indicateurs](TST/ContractAccounts.lean).** Pour chaque canal, Lean représente les volumes cumulés par deux fonctions croissantes à valeurs réelles. Les volumes sur $(a,b]$ sont les différences des relevés aux deux bornes. À frontière, unités et conventions communes, le bilan complet détermine toute la trajectoire du stock à partir du stock initial et des deux cumuls. Il préserve ainsi les valeurs finies d’$\alpha$ et ses statuts inactif et infini. La conservation des capacités positives constantes de chaque stock entraîne celle de $\chi$ et de $\nu$. Une garde commune calculée à partir des comptes et de ces capacités a donc la même valeur.

Les couples de volumes $(2,1)$ et $(101,100)$ donnent la même variation de stock et des ratios différents. Les couples $(2,1)$ et $(20,10)$ donnent tous deux $\alpha=2$, avec des variations de 1 et 10.

**[Complément du § 25.4 — Choix d’architecture](TST/ContractSignature.lean).** Une signature interne suffisante permet de certifier des couples de paramètres équivalents entre deux familles. Une signature complète retrouve exactement l’ensemble de ces couples. Sur un ensemble admissible compact et non vide, tout coût réel continu atteint son minimum. Si le coût est strictement croissant pour l’ordre composante par composante des critères, ce minimum donne aussi un choix de Pareto. Ce complément est hors décompte.

## Lot 52

**[Théorème 26.1 — Deux architectures, une évolution projetée](TST/CommonProjection.lean).** Les espaces d’état peuvent différer. Pour chaque excitation admissible, la règle de chaîne envoie les deux trajectoires sur des solutions de la même équation réduite. Si cette équation admet une solution unique à projection initiale fixée, les projections coïncident. Toute observation qui se factorise par cette projection et l’entrée commune donne alors la même signature. Lean utilise la différentiabilité aux états considérés. L’existence des trajectoires et l’unicité de la dynamique réduite sont des hypothèses.

Pour les exécutions hybrides à nombre fini de sauts, le modèle déclenche le premier événement actif et fixe la priorité entre gardes simultanées. Il traite aussi un événement à la borne finale avant de terminer. Les deux architectures doivent sélectionner le même événement à projection égale et leurs réinitialisations doivent commuter avec les projections. La preuve déduit l’égalité des dates de déclenchement en comparant les solutions sur l’intervalle commun. La trace conserve les sorties entre les sauts, leurs dates et les événements. Le modèle ne définit pas de prolongement après une accumulation infinie de sauts.

**[Théorème 26.2 — Quotient minimal relatif aux observations](TST/MinimalMachine.lean).** Une machine déterministe totale produit une observation à chaque état et une étiquette à chaque transition. Le raffinement part de la partition $P_0$ par observation d’état. Après $n$ étapes, deux états ont le même bloc exactement lorsque leurs traces coïncident pour tous les mots de longueur au plus $n$. Chaque raffinement strict ajoute au moins un bloc. La partition se stabilise donc après au plus $|X|-|P_0|$ raffinements stricts.

Le quotient préserve toutes les traces. Pour une machine accessible, toute autre réalisation déterministe accessible du même comportement se projette sur ce quotient. À nombre égal d’états, cette projection est un isomorphisme préservant l’état initial, les observations, les transitions et leurs étiquettes. Deux machines accessibles sont équivalentes exactement lorsque leurs quotients minimaux initialisés sont isomorphes.

Pour un alphabet fini et des sorties à égalité décidable, Lean fournit un test de l’équivalence de deux états. Sur la chaîne $0\to1\to2\to3\to3$, l’observation est constante et l’étiquette indique si l’état de départ de la transition vaut au moins 2. Une commande ne distingue pas 0 de 1, deux commandes les distinguent. Les états 2 et 3 restent indiscernables pour tout mot. Lean vérifie que les quatre états sont accessibles et que le quotient en a exactement trois.

## Lot 53

**[Théorème 26.3 — Signature de Markov finie](TST/MarkovSignature.lean).** On considère les systèmes linéaires discrets réels $x_{t+1}=Ax_t+Bu_t$, $y_t=Cx_t+Du_t$, initialisés à zéro. Pour deux réalisations d’ordres $n_A$ et $n_B$ avec les mêmes espaces d’entrée et de sortie, Lean démontre que les sorties coïncident à tout instant pour toute suite d’entrées si et seulement si

$$
D_A=D_B,\qquad C_A A_A^k B_A=C_B A_B^k B_B \quad (0\leq k<n_A+n_B).
$$

Une impulsion donne le terme direct à l’instant zéro et les paramètres de Markov aux instants suivants. Pour la réciproque, Lean applique Cayley–Hamilton à la dynamique sur l’espace produit. L’égalité de toutes les réponses impulsionnelles s’étend par récurrence aux entrées arbitraires. Le critère porte sur des égalités exactes.

**[Théorème 26.4 — Ordre minimal dans la classe linéaire](TST/HankelRealization.lean).** Lean représente la matrice de Hankel par l’application linéaire qui envoie les entrées passées, rangées de la plus récente à la plus ancienne, sur les sorties futures à entrée nulle. La preuve vérifie la formule de chaque bloc $CA^{i+j}B$. Pour un système d’ordre $n$, toute troncature carrée d’au moins $n$ lignes et $n$ colonnes de blocs donne le même rang.

La réalisation construite prend pour état la suite des sorties futures d’un état atteignable en l’absence de nouvelles entrées. L’évolution libre décale cette suite et la sortie lit sa première composante. Le rang de Hankel est la dimension de cet espace. Toute réalisation linéaire équivalente a au moins cette dimension. Deux réalisations qui atteignent ce minimum sont reliées par un changement de coordonnées linéaire inversible qui entrelace $A$, $B$ et $C$ et préserve $D$.

**Exemple vérifié.** Pour $x_{t+1}=(u_t,x_{2,t}+u_t)$ et $y_t=x_{1,t}$, la seconde coordonnée accumule les entrées. Lean prouve que le système produit les mêmes sorties qu’un retard d’un pas et que le rang de $\mathsf H_2$ vaut 1. Une garde portant sur la seconde coordonnée modifierait le contrat d’observation.

## Lot 54

**[§ 26.5 — Raideur effective](TST/EffectiveStiffness.lean).** Pour une matrice de raideur réelle symétrique définie positive, la relaxation sans contrainte additionnelle détermine un unique état interne à déplacement de frontière fixé. Lean applique le [théorème 6.8](TST/Relaxation.lean) puis vérifie que l’effort interne est nul et que l’effort à la frontière vaut $K_{\rm eff}x_b$. Deux architectures ont les mêmes réponses pour tout $x_b$ exactement lorsque leurs compléments de Schur sont égaux. Leurs espaces internes peuvent avoir des dimensions différentes.

L’élimination successive de deux blocs internes donne la même matrice de frontière que leur élimination jointe, dans les deux ordres. En rétablissant l’ordre des coordonnées, on retrouve aussi le même état interne minimisant l’énergie.

**[Exemple dynamique et bilan d’énergie](TST/DampedResponse.lean).** Pour préciser le contre-exemple du manuscrit, on place un ressort de raideur $k>0$ en parallèle avec un amortisseur visqueux de coefficient $b>0$. On néglige l’inertie. Sous un échelon de force unitaire à partir du repos, Lean établit la solution unique et le temps du premier franchissement de la fraction $1-e^{-1}$ du déplacement final.

$$
b\dot x+kx=1,\quad x(0)=0,\qquad
x(t)=\frac{1-e^{-kt/b}}{k},\qquad \tau=\frac{b}{k}.
$$

Le travail de la force unitaire vaut $x(T)$. Lean vérifie le bilan sur chaque intervalle et la limite de l’énergie dissipée.

$$
x(T)=\frac{kx(T)^2}{2}+E_{\rm diss}(T),\qquad
E_{\rm diss}(T)=\int_0^T b\dot x(t)^2\,dt=\frac{1-e^{-2kT/b}}{2k}.
$$

Pour $k=1$, passer de $b=1$ à $b=10$ conserve la loi statique et porte le temps de réponse de 1 à 10. À déplacement égal, la puissance dissipée est divisée par dix. Dans les deux cas, l’énergie dissipée tend vers $1/2$. L’identité $\tau P_{\rm diss}(0)=1/k$ dépend du modèle et de la force unitaire. Le § 26.5 est un complément hors du décompte des 195 résultats.

## Lot 55

**[Théorème 27.1 — Remplacement dans une boucle bien posée](TST/ParentSubstitution.lean).** Le parent utilise la réponse du composant à travers une interface commune. Pour chaque excitation externe, si l’entrée réalisée reste dans l’enveloppe où les opérateurs coïncident, la première trajectoire satisfait aussi les équations de la seconde boucle. L’unicité dans cette boucle donne l’égalité des trajectoires et des observations. Lean traite également le cas discret où l’entrée à chaque pas ne dépend que des sorties antérieures. Dans une boucle à solutions multiples, les ensembles de solutions admissibles coïncident, mais deux sélections peuvent différer.

**[Théorème 27.2 — Budget composé par résolvante positive](TST/ParentSubstitution.lean).** Lean compare d’abord les deux composants à entrée identique, puis applique le gain du composant de comparaison au changement d’entrée. Pour les gains non négatifs $M_{ij}=g_i l_{ij}$ et un rayon spectral $\rho(M)<1$, la [résolvante positive du chapitre 5](TST/Cascade.lean) donne, composante par composante,

$$
e\leq\varepsilon+Me\quad\Longrightarrow\quad e\leq(I-M)^{-1}\varepsilon.
$$

Les écarts sont les supremums des distances de sortie sur l’horizon considéré. Si la variation d’une garde est majorée par la somme pondérée de ces distances, une marge nominale strictement supérieure à $a^\top(I-M)^{-1}\varepsilon$ garantit une garde réelle strictement positive à chaque instant. Les trajectoires sont supposées exister. Pour un graphe sans cycle, la somme des contributions est finie. Pour tout facteur $r>1$, la boucle scalaire de gain $1-1/r$ admet exactement l’écart $r\varepsilon$ pour un apport constant $\varepsilon>0$.

**[Théorème 27.3 — Transfert des horizons gagnants](TST/WinningTransfer.lean).** Dans les jeux à états observés, le transfert choisit la commande avant la perturbation. Chaque successeur possible doit ensuite correspondre à un successeur du jeu de départ. Sous cette condition dans les deux sens et avec les mêmes étiquettes de sûreté et de cible, les états reliés ont les mêmes horizons gagnants, le même rang de récupération, même infini, et la même appartenance au noyau viable. La preuve distingue l’atteinte au plus tard à l’horizon de la présence dans la cible à l’échéance. Elle accepte des jeux de tailles différentes.

**[Complément du § 27.4 — Informations perdues par l’interface](TST/InterfaceExamples.lean).** Lean vérifie trois contre-exemples hors décompte.

- Deux bits équitables ont les mêmes marginales, que le second copie le premier ou le nie. La probabilité que les deux sorties coïncident vaut respectivement 1 et 0.
- Avec une capacité partagée de 1, chaque débit peut atteindre 1 séparément. La paire $(1,1)$ exige deux capacités indépendantes dans cet exemple.
- Sur trois créneaux de même durée, le profil régulier a pour couples (entrée, résolution) $(1,1)$ à chaque pas. Le profil en rafale donne $(2,1)$, $(1/4,1/2)$ et $(3/4,3/2)$. Les deux profils ont un volume entrant et un volume résolu de 3 chacun, un ratio global de 1 et une moyenne des trois ratios de 1. Depuis un stock nul, le premier reste à zéro. Le second dépasse la capacité de $1/2$ dès le premier pas avant de revenir à zéro.

## Lot 56

**[§ 28.1 — Capacité de coupe](TST/CutCapacity.lean).** Sur une fenêtre fixée, chaque ressource accepte un ensemble de types de travail. Pour un groupe $A$ de types, $\kappa(A)$ additionne une seule fois la capacité de chaque ressource acceptant au moins un type de $A$. Lean vérifie que $\kappa(\varnothing)=0$, que $\kappa$ croît par inclusion et qu’elle est sous-modulaire. Les volumes sont divisibles, exprimés dans une unité commune et répartissables librement sur les arêtes autorisées, sans capacité partagée cachée.

**[Théorème 28.1 — Faisabilité](TST/CutCapacity.lean).** Une demande non négative $d$ est réalisable exactement lorsque $d(A)\leq\kappa(A)$ pour chaque coupe. La preuve Lean procède directement par récurrence sur le nombre de ressources. Lorsqu’on retire une ressource, on réserve d’abord sur les autres la demande des types qu’elle ne peut pas traiter. On augmente ensuite les volumes affectés jusqu’à satisfaire la demande ou saturer une coupe. L’union des coupes saturées reste saturée. La contrainte initiale sur cette union garantit que la ressource retirée peut absorber le reliquat.

**[Théorème 28.1 — Pic optimal](TST/CutPeak.lean).** Pour des capacités strictement positives et des types tous desservis, Lean établit l’égalité suivante et l’atteinte des deux extrema.

$$
\min_f\max_i\frac{\sum_j f_{ji}}{c_i}
=\max_{\varnothing\ne A\subseteq J}\frac{d(A)}{\kappa(A)}.
$$

Le routage doit satisfaire les demandes et respecter les affinités. Le minimum peut dépasser 1. La faisabilité nominale équivaut à un pic au plus égal à 1. Une coupe de capacité nulle avec demande positive donne un pic infini. La convention $0/0=0$ dans les réels étendus laisse le maximum inchangé. Lean établit aussi qu’ajouter des arêtes ne peut augmenter le pic et que l’accès universel ramène le calcul au rapport des volumes totaux.

**[Théorème 28.2 — Signature complète](TST/CutCapacity.lean).** Pour chaque coupe $A$, affecter chaque ressource voisine à un seul type de $A$ construit une demande réalisable atteignant $\kappa(A)$. Deux architectures sur les mêmes types ont donc exactement les mêmes demandes réalisables si et seulement si leurs capacités de coupe coïncident. Le [pic optimal](TST/CutPeak.lean) est alors identique pour toute demande, même si les architectures ont des nombres différents de ressources.

**Exemple vérifié.** Deux types demandent chacun $3/4$ à la même ressource de capacité 1. Un troisième demande $1/2$ à une autre ressource de capacité 3. Chaque type pris seul respecte sa borne et la charge globale vaut $2/4=50\,\%$. La coupe des deux premiers types impose pourtant un pic optimal de $3/2=150\,\%$. La capacité inutilisée de l’autre ressource leur est inaccessible.

## Lot 57

**[Théorème 28.3 — Représentant minimal](TST/CutProfiles.lean).** Le profil $B$ d’une ressource est l’ensemble des types de travail qu’elle accepte. On écarte les ressources sans port utile et on additionne les capacités de celles qui ont le même profil. Lean reconstruit ces sommes $w(B)$ à partir des seules capacités de coupe par inversion sur les sous-ensembles.

$$
w(B)=\sum_{A\subseteq B}(-1)^{|B|-|A|}
\bigl(\kappa(J)-\kappa(J\setminus A)\bigr).
$$

Une ressource par profil de poids positif suffit à conserver les demandes réalisables et le pic optimal de toute demande. Chaque architecture équivalente doit fournir au moins une ressource par profil positif. Si elle atteint cette borne, Lean construit une bijection qui préserve les profils et les capacités. Avec $m$ types, le minimum peut atteindre $2^m-1$. Il suffit de donner une unité de capacité à chacun des profils non vides.

**[Corollaire 28.4 — Composition parallèle indépendante](TST/CutProfiles.lean).** Une demande est réalisable sur les deux groupes réunis exactement quand elle se décompose en une somme de deux demandes réalisables, une par groupe. Les capacités de coupe s’additionnent, de même que les poids de chaque profil. Regrouper les ressources dans chaque groupe avant la composition donne donc les mêmes poids que les regrouper après. Lean vérifie aussi l’associativité sur les poids et la possibilité de remplacer un groupe par un autre ayant les mêmes demandes réalisables.

Par exemple, deux ressources indépendantes de capacités 2 et 3 qui acceptent exactement les mêmes types donnent un seul profil de poids 5. Cette équivalence suppose des volumes divisibles et librement répartissables. Elle ne garantit aucune équivalence des latences ou de la tolérance aux pannes.

## Lot 58

**[Théorème 28.5 — Temps minimal de récupération](TST/CutRecovery.lean).** Les volumes sont divisibles, les débits de service disponibles $\mu$ et les arrivées $\lambda$ sont constants. On suppose que le stock initial $q$ respecte ses bornes et que chaque coupe non vide dispose d’une marge de service strictement positive. Si le routage peut changer sans délai ni coût, le premier instant auquel tous les stocks peuvent être nuls vaut

$$
T_*(q)=\max_{\varnothing\ne A\subseteq J}
\frac{q(A)}{\kappa_\mu(A)-\lambda(A)}.
$$

Lean intègre les contraintes de coupe pour tout service admissible localement intégrable, même variable dans le temps. Atteindre zéro à l’instant $T$ exige de traiter $q(A)+T\lambda(A)$ sur chaque coupe. Le théorème 28.1 fournit un routage fixe de débit $\lambda+q/T$ pour toute échéance positive $T\geq T_*$. Les stocks suivent alors $q(t)=(1-t/T)q$ jusqu’à $T$. Un second routage traite les arrivées seules et maintient les stocks à zéro. Si le stock initial est nul, ce second routage suffit dès le départ.

**Lien avec le bilan.** À arrivées et stocks initiaux identiques, la signature des débits détermine le temps minimal et les comptes de vidage. Lean relie le volume résolu à l’intégrale du service et vérifie $\alpha_j=T\lambda_j/(q_j+T\lambda_j)$ quand le dénominateur est positif. Si ce volume est nul, le canal est inactif.

**Contre-exemple vérifié.** Pour un stock initial de 2 et une ressource unique, les couples de débits $(\lambda,\mu)=(2,4)$ et $(1,2)$ donnent respectivement $T_*=1$ et $T_*=2$. Les deux fenêtres de vidage comptent 2 unités entrantes et 4 résolues. Le même $\alpha=1/2$ est donc compatible avec deux durées différentes.

## Lot 59

**[Proposition 29.1 — Gain et changement de coordonnées](TST/LayerGain.lean).** Lean représente la métrique positive par une normalisation inversible $A$ donnant $P=A^\top A$. Le gain de $W$ pour les normalisations d’entrée $A$ et de sortie $B$ vaut $\lVert BWA^{-1}\rVert$. Deux normalisations qui induisent la même métrique donnent le même gain. Lors d’un changement de coordonnées $x'=Tx$, la normalisation devient $AT^{-1}$ et la métrique devient $T^{-\top}PT^{-1}$. Transformer ainsi les deux métriques préserve le gain. Si l’on garde la norme usuelle, l’identité scalaire peut se décomposer en deux facteurs de gains $a$ et $1/a$ pour tout $a>0$.

**[Théorème 29.2 — Contraintes de largeur et de gain](TST/LayerGain.lean).** La chaîne accepte une dimension différente à chaque couche. Pour $M=W_L\cdots W_1$ et $L\geq2$, Lean vérifie

$$
\operatorname{rang}(M)\leq\min_{1\leq k<L}d_k,
\qquad
\lVert M\rVert\leq\prod_{i=1}^{L}\lVert W_i\rVert.
$$

Si chaque gain local est majoré par $g>1$ et que $\lVert M\rVert>1$, il faut au moins $\lceil\log(\lVert M\rVert)/\log(g)\rceil$ couches. Dans un graphe avec des branches, la borne de rang suppose que la transformation entière passe par la coupe considérée.

**Extension différentiable.** La règle de chaîne applique ces bornes au Jacobien, avec chaque dérivée évaluée sur l’activation correspondante. Sur un ensemble convexe d’entrées, une majoration uniforme du produit des normes des Jacobiennes donne une borne lipschitzienne pour la sortie.

**Exemple vérifié à 50 couches.** Dans une chaîne linéaire scalaire à unités fixes, les 25 premières couches divisent chacune par deux, puis les 25 suivantes multiplient chacune par deux. La sortie est exactement l’entrée. Sa dérivée par rapport à l’entrée vaut 1, tandis que sa dérivée par rapport à l’activation après la couche 25 vaut $2^{25}=33\,554\,432$. Le gain global seul ne permet donc pas de borner les sensibilités intermédiaires. Cet exemple porte sur les activations, sans modéliser l’apprentissage des poids.

## Lot 60

**[Théorème 29.3 — Réalisation sous contraintes de largeur et de gain](TST/LayerFactorization.lean).** On travaille dans des espaces euclidiens réels de dimension finie, avec des métriques fixes. Les couches sont linéaires et leurs coefficients sont libres. Si $g_i>0$ est le gain maximal de la couche $i$ et $G=\prod_i g_i$, Lean vérifie l’équivalence

$$
\exists (W_i),\quad W_L\cdots W_1=M,\quad \forall i,\ \lVert W_i\rVert\le g_i
\quad\Longleftrightarrow\quad
\operatorname{rang}(M)\le\min_{0\le i\le L}d_i
\quad\text{et}\quad \lVert M\rVert\le G.
$$

La nécessité découle du lot 59. Pour la réciproque, Lean procède par récurrence sur la profondeur. On plonge l’image de $M$ par une isométrie $J$ dans l’avant-dernière couche. La dernière couche utilise l’adjoint de $J$ multiplié par $g_L$. La transformation restante divise le gain par $g_L$ et ne dépasse pas le rang initial. L’identité $J^\top J=I$ garantit que la composition restitue $M$. Cette construction évite la décomposition en valeurs singulières du manuscrit. Elle suppose que les facteurs ne sont soumis à aucune contrainte supplémentaire de structure ou de partage des poids.

**[Corollaire 29.4 — Pic minimal à profondeur fixée](TST/LayerFactorization.lean).** Lorsque chaque largeur intermédiaire atteint au moins le rang de $M$, le minimum de $\max_i\lVert W_i\rVert$ vaut $\lVert M\rVert^{1/L}$. Lean établit aussi le cas de capacités différentes.

$$
\min_{W_L\cdots W_1=M}\max_i\frac{\lVert W_i\rVert}{g_i}
=\left(\frac{\lVert M\rVert}{G}\right)^{1/L}.
$$

Toute factorisation optimale atteint la même fraction de capacité sur chaque couche. Si un facteur utilisait une fraction plus petite, le produit des normes serait insuffisant pour réaliser $M$. Les matrices peuvent cependant différer. Pour $M=0$, prendre toutes les couches nulles donne un pic nul. Pour une transformation non nulle, le pic minimal en norme tend vers 1 quand la profondeur augmente. Il décroît strictement si $\lVert M\rVert>1$ et croît strictement si $0<\lVert M\rVert<1$.

## Lot 61

**[Théorème 29.5 — Distance optimale à une architecture linéaire contrainte](TST/LayerApproximation.lean).** On conserve les hypothèses du lot 60. La largeur minimale $r$ inclut les dimensions d’entrée et de sortie. Le produit $G=\prod_i g_i$ des gains autorisés borne le gain global. Pour une transformation cible $M$, Lean établit le minimum atteint en norme opérateur

$$
\min_{\lVert W_i\rVert\le g_i}\lVert M-W_L\cdots W_1\rVert
=\max\{\sigma_{r+1},\max(\sigma_1-G,0)\}.
$$

Les valeurs singulières sont rangées par ordre décroissant et complétées par des zéros. Mathlib commence à l’indice 0. Dans la preuve, `σ M 0` désigne donc $\sigma_1$ et `σ M r` désigne $\sigma_{r+1}$.

Si $\sigma_{r+1}>0$, une erreur strictement inférieure obligerait la chaîne à être injective sur les $r+1$ premières directions singulières droites. Sa largeur l’interdit. L’inégalité triangulaire donne la seconde borne. Pour atteindre les deux simultanément, on garde au plus $r$ directions, on plafonne chaque valeur conservée à $G$, puis on applique le théorème 29.3 pour réaliser cette approximation avec les couches prescrites. Les directions de valeur singulière nulle restent nulles.

Une erreur au plus égale à $\varepsilon$ est réalisable exactement lorsque $\sigma_{r+1}\le\varepsilon$ et $\sigma_1\le G+\varepsilon$. Sur la boule fermée de rayon $R\ge0$, la meilleure erreur maximale de sortie vaut $R$ fois la distance ci-dessus. Lean vérifie à la fois l’existence d’une chaîne optimale et celle d’une entrée qui atteint le maximum.

## Lot 62

**[Proposition 29.6 — Erreur sur la tension ramenée](TST/LayerTension.lean).** Pour un potentiel terminal différentiable $H$, la tension ramenée à l’entrée est représentée par $\nabla(H\circ f)(x)=J_f(x)^\top\nabla H(f(x))$ en coordonnées orthonormées. Si deux fonctions coïncident sur un ouvert, leurs Jacobiennes et leurs tensions d’entrée y coïncident pour le même potentiel.

Pour deux applications linéaires $M,N$ vérifiant $\lVert M-N\rVert\le\varepsilon$, on suppose que le gradient de $H$ est $L_H$-lipschitzien sur un ensemble contenant les deux sorties. Lean vérifie

$$
\lVert\nabla(H\circ M)(x)-\nabla(H\circ N)(x)\rVert
\le \varepsilon\lVert\nabla H(Mx)\rVert
+\lVert N\rVert L_H\varepsilon\lVert x\rVert.
$$

Le premier terme mesure l’effet du changement d’opérateur sur le gradient terminal. Le second tient compte du déplacement de la sortie. Pour $H(y)=y+y^2/2$, $Mx=2x$, $Nx=x$ et $x=1$, Lean vérifie que l’erreur vaut 4, exactement la somme des deux termes 3 et 1 pour $\varepsilon=L_H=1$.

**Lien avec le lot 61.** Si le gradient est globalement lipschitzien, une même chaîne atteignant l’erreur minimale en norme opérateur satisfait la borne ci-dessus pour toute entrée. On peut y remplacer $\varepsilon$ par le minimum du théorème 29.5 et majorer $\lVert N\rVert$ par le produit des gains autorisés. La preuve ne conclut pas que cette chaîne minimise aussi l’erreur de tension.

**Deux limites vérifiées.** Pour $f_n(x)=\sin(nx)/n$ avec $n>0$, l’écart uniforme à la fonction nulle est au plus $1/n$ et l’écart maximal des dérivées vaut 1. Avec le même potentiel quadratique, les deux sorties valent zéro en $x=0$, mais leurs tensions d’entrée valent 1 et 0. Pour les fonctions non linéaires, Lean donne une borne qui fait intervenir séparément l’écart des Jacobiennes et celui des sorties.

Dans la chaîne scalaire à 50 couches du lot 59, les deux blocs se composent exactement en l’identité. À unités fixes et en $x=1$, le potentiel $H(y)=y+y^2/2$ donne une tension de 2 à l’entrée et de $2\times 2^{25}=67\,108\,864$ à la couche 25. Ce calcul concerne la dérivée par rapport à l’activation intermédiaire.

## Lot 63

Le chapitre 30 présente quatre exemples synthétiques. Ces vérifications complètent les 169 résultats numérotés déjà couverts. Les trois programmes de recherche du § 30.6 restent ouverts.

**[§ 30.1 — Deux topologies, une signature](TST/CapacityExamples.lean).** Les trois ressources de capacités 3, 4 et 2 sont scindées en six ressources, de capacités respectives $(1,2)$, $(1{,}5,2{,}5)$ et $(1,1)$. Les deux architectures ont les mêmes poids par profil, les mêmes capacités de coupe $(5,6,9)$ et les mêmes demandes réalisables. Lean vérifie les deux routages de la demande $(4,5)$ et leur pic optimal de 1.

**[§ 30.2 — Surcharge collective](TST/CapacityExamples.lean).** Pour la demande $(3,3,0)$, chaque type utilise au plus 60 % de sa capacité accessible et la charge totale atteint 60 %. Les deux premiers types se partagent pourtant une seule ressource de capacité 5. Leur demande de 6 impose un pic optimal de 120 %. Avec deux ressources entièrement flexibles de même capacité, ce pic tombe à 60 %.

Le second exemple conserve même les capacités individuelles $(2,2,2)$ et la capacité totale 3. La coupe des deux premiers types vaut 3 dans le réseau de ressources par paires et 2,5 dans le réseau de ressources spécialisées avec une ressource flexible. Lean construit un routage de $(1{,}4,1{,}4,0)$ dans le premier réseau et prouve son impossibilité dans le second.

**[§ 30.3 — Même alpha, récupération différente](TST/CapacityExamples.lean).** Pour deux stocks initiaux de 3, Lean vérifie les temps minimaux et leur atteinte dans les quatre cas. Sans arrivée, les deux fenêtres de vidage donnent un rapport fini $\alpha=0$ pour chaque type.

| Arrivées par type | Deux ressources spécialisées de débit 1 chacune | Une ressource flexible de débit 1 |
|---|---:|---:|
| 0 | 3 | 6 |
| 0,2 | 3,75 | 10 |

**[§ 30.4 — Largeur, profondeur et erreur](TST/DiagonalExample.lean).** Lean déduit les valeurs singulières de la cible $M=\operatorname{diag}(256,4,1/10)$ à partir des vecteurs propres de $M^\top M$. Avec un gain limité à 2 par couche, une réalisation exacte exige une largeur interne d’au moins 3 et une profondeur d’au moins 8. Le lot 60 donne une réalisation aux deux seuils. Le lot 61 donne les trois autres minima atteints.

| Largeur interne | Profondeur | Erreur minimale en norme opérateur |
|---:|---:|---:|
| 3 | 8 | 0 |
| 2 | 8 | 0,1 |
| 2 | 7 | 128 |
| 1 | 8 | 4 |

**§ 30.5 — Portée des résultats.** Les [contrats d’observation](#lot-51) déterminent ce que préservent les [signatures déterministes](#lot-52), [linéaires](#lot-53) ou [statiques](#lot-54). La [substitution](#lot-55) requiert des interfaces et hypothèses compatibles. Les [coupes](#lot-56), [profils](#lot-57) et [temps de récupération](#lot-58) supposent un service divisible sans capacité partagée cachée. Les [gains](#lot-59), [factorisations](#lot-60) et [erreurs optimales](#lot-61) concernent les chaînes linéaires libres. Les [bornes de tension](#lot-62) exigent des hypothèses sur les dérivées. Ces exemples ne mesurent ni les performances matérielles ni l’apprentissage.

## Lot 64

Le chapitre 31 compare des réalisations à des échelles différentes. Les quatre résultats numérotés portent le total à **173 sur 195**.

**[31.1 — Covariance des trajectoires](TST/ScaleCovariance.lean).** À dimension fixée, les dilatations diagonales et l’horloge suivent la loi de composition des échelles positives. Les états, les entrées et les observations peuvent avoir des poids distincts. Pour $a>0$, l’identité

$$
F_\rho(Dx,Eu)=aD F(x,u)
$$

transporte chaque solution sur $[l/a,r/a]$ si les couples admissibles sont préservés. Par unicité, la solution transformée vaut $D x(at)$. Réciproquement, il suffit de transporter les solutions à entrée constante, à condition qu’une solution locale de durée positive existe pour chaque couple admissible. Lean compare les dérivées à droite en zéro. En boucle fermée, on vérifie aussi $\pi_\rho(Dx)=E\pi(x)$.

**[31.2 — Comptes homologues](TST/ScaleCovariance.lean).** Si les deux débits bruts sont multipliés par $ab$ au temps correspondant, le changement de variable conserve leur intégrabilité et multiplie leurs volumes par $b$. Les sauts appariés suivent le même facteur $b>0$. Le bilan et les trois statuts du ratio sont préservés après normalisation. Un même débit net ne suffit pas, comme le montrent les couples $(2,1)$ et $(101,100)$. Si le stock et la capacité sont multipliés respectivement par $b$ et $c>0$, la charge $\chi$ et l’exposition $\nu$ sont multipliées par $b/c$.

**[31.3 — Effort et raideur](TST/ScaleCovariance.lean).** Dans les espaces de Hilbert réels, si $H_\rho(Dx)=hH(x)+k$, la règle de chaîne donne

$$
\tau_\rho(Dx)=h(D^{-1})^*\tau(x),\qquad
K_\rho(Dx)=h(D^{-1})^*K(x)D^{-1}.
$$

La preuve suppose le potentiel différentiable et son gradient différentiable au point étudié. Pour une dilatation scalaire $D=dI$, les facteurs respectifs sont donc $h/d$ et $h/d^2$. La conservation d’alpha ne fixe pas ces facteurs.

**[31.4 — Gardes et temps d’atteinte](TST/ScaleCovariance.lean).** Pour une garde transportée par $D$, le premier temps d’atteinte devient $T/a$. La preuve prend un infimum dans les réels étendus positifs. Elle couvre un infimum non atteint et une cible jamais atteinte. Pour les exécutions hybrides finies du chapitre 26, le transport des domaines, de l’événement sélectionné après priorité et des réinitialisations préserve l’ordre des événements. Les observations sont transformées sur chaque segment. Les exécutions avec accumulation infinie de sauts restent hors du cadre.

**[Complément du § 31.4 — Spectre et résonance](TST/ScaleResponse.lean).** À partir des quatre opérateurs de la linéarisation transformée, Lean vérifie $\operatorname{spec}(A_\rho)=a\operatorname{spec}(A)$ et $N^{-1}G_\rho(as)E=G(s)$. Pour une même mesure du gain, un maximum hors du spectre à la fréquence $\omega$ correspond à un maximum à $a\omega$ de même amplitude normalisée, et réciproquement. La preuve ne suppose aucune résonance et ce complément reste hors du total numéroté.

## Lot 65

Les cinq résultats du chapitre 32 portent le total à **178 sur 195**. Les preuves reprennent le modèle du [chapitre 28](#lot-58) avec des ressources indépendantes, un travail divisible et un partage libre sans délai. Chaque type a accès à une ressource de capacité positive. Une coupe $A$ regroupe des types qui sollicitent un ensemble de ressources de capacité totale $k(A)$.

**[32.1 — Excitation uniforme](TST/CriticalMargin.lean).** Pour une demande non nulle, le pic optimal de charge varie proportionnellement au multiplicateur $\rho$. Les mêmes coupes maximisent la charge pour tout $\rho>0$. Le plus grand multiplicateur admissible vaut

$$
\rho_c=\min_{A:\lambda(A)>0}\frac{k(A)}{\lambda(A)}=\frac{1}{\chi_*(\lambda)}.
$$

Le minimum est atteint. Au seuil, les coupes qui le réalisent sont exactement les coupes non vides saturées. Pour une demande nulle, tout multiplicateur positif est admissible.

**[32.2 — Échéance de récupération](TST/CriticalMargin.lean).** Avec un stock initial $q$ et une échéance $T>0$, chaque coupe doit vérifier $q(A)/T+\rho\lambda(A)\le k(A)$. Le bilan intégré donne la nécessité pour tout service admissible. La réciproque construit un service qui vide les stocks sans dépasser leur valeur initiale, puis les maintient à zéro. La preuve accepte des marges nulles. Elle caractérise l’intervalle des multiplicateurs admissibles, y compris les cas où il est vide ou non borné.

**[32.3 — Divergence au seuil](TST/CriticalRecovery.lean).** Sur les coupes critiques, le plus grand rapport $q(A)/\lambda(A)$ détermine le coefficient $B$. Deux situations sont possibles.

- Si $B>0$, le temps optimal vaut **exactement** $B/(\rho_c-\rho)$ sur un voisinage à gauche du seuil. Il tend vers l’infini et aucun service admissible ne vide le stock en temps fini au seuil.
- Si $B=0$, le temps reste borné. Sa limite est le maximum des délais des coupes non critiques, avec zéro pour un maximum vide. Lean construit un service qui atteint ce minimum au seuil. Pour un stock initial nul, le temps vaut zéro.

Le calcul utilise la division réelle de Lean, qui renvoie zéro en cas de dénominateur nul. Au seuil, la formule numérique seule ne certifie donc aucune récupération. Les preuves de faisabilité et d’impossibilité reposent sur le bilan intégré.

**[32.4 — Sensibilité](TST/RecoverySensitivity.lean).** Avant le seuil, le temps optimal est continu, croissant au sens large et convexe. Une coupe strictement dominante reste active localement. Pour un stock non nul et $\rho>0$, l’élasticité sur une branche active vaut $\rho\lambda(A)/(k(A)-\rho\lambda(A))$. Aux égalités entre coupes à l’intérieur de l’intervalle, les dérivées unilatérales existent et celle de gauche est inférieure ou égale à celle de droite.

**[32.5 — Marge robuste](TST/RecoverySensitivity.lean).** Les capacités minimales et les arrivées maximales donnent une borne supérieure sur le temps de récupération si toutes les marges correspondantes sont positives. Lorsque cette combinaison est autorisée, elle atteint le pire temps. Une perte $\varepsilon$ sur une marge $m>\varepsilon>0$ multiplie le délai de la coupe par $m/(m-\varepsilon)$.

## Lot 66

Les trois résultats du chapitre 33 portent le total à **181 sur 195**. L’indépendance des ressources signifie que chaque copie dispose de sa propre capacité. L’indépendance probabiliste des sources intervient séparément dans le calcul des fluctuations.

**[33.1 — Réplication et partage libre](TST/ResourceReplication.lean).** Lean indexe les ressources par les couples formés du numéro de copie et de la ressource initiale. Chaque copie conserve les mêmes accès. Pour $n\geq 1$, chaque capacité de coupe est multipliée par $n$, l’ensemble des demandes réalisables devient $n\mathcal P$ et le pic optimal de charge pour $nd$ reste celui de $d$. La preuve construit un routage en recopiant les flux initiaux sur chaque copie.

Sous les marges strictes du [modèle de récupération](#lot-58), on minimise le délai de vidage en imposant que le stock reste ensuite à zéro. Les deux scénarios donnent les valeurs suivantes.

| Ressources | Arrivées | Stock initial total | Temps minimal |
|---|---|---|---|
| Initiales | $\lambda$ | $q$ | $T$ |
| $n$ copies | $n\lambda$ | $nq$ | $T$ |
| $n$ copies | $n\lambda$ | $q$ | $T/n$ |

Sur les trajectoires de vidage homologues, la réplication des capacités de stock conserve la charge normalisée, l’exposition et le ratio alpha sur les fenêtres correspondantes. Le choix du routage reste décisif. Lean vérifie que deux copies de capacité 1 peuvent servir une demande de 2 et qu’envoyer les deux unités à la première copie la surcharge.

**[33.2 — Agrégation de sources](TST/SourceAggregation.lean).** Pour $n$ volumes de fenêtre de même variance finie $\sigma^2$, la variance de la moyenne est

$$
\operatorname{Var}(\bar X)=\frac{\sigma^2}{n}
+\frac{2}{n^2}\sum_{i<j}\operatorname{Cov}(X_i,X_j).
$$

L’indépendance deux à deux suffit pour obtenir $\sigma^2/n$. La synchronisation presque sûre conserve $\sigma^2$. Si les moyennes sont égales, $n>1$ et $\sigma^2>0$, Lean prouve que la moyenne des sources indépendantes et une copie synchronisée ont la même espérance et des lois différentes. Dans le cas indépendant, la probabilité d’un écart d’au moins $\delta>0$ à la moyenne commune est majorée par $\sigma^2/(n\delta^2)$. Cette borne de Bienaymé–Tchebychev porte sur une fenêtre fixée et ne contrôle pas le maximum temporel d’un stock.

**[33.3 — Équivalence et regroupement](TST/ResourceReplication.lean).** Deux architectures de même signature conservent après réplication les mêmes demandes réalisables, pics et temps de récupération. Le poids de chaque profil devient $n w(B)$, quel que soit l’ordre de la réplication et du regroupement. La preuve transporte aussi l’égalité des réponses sur une même enveloppe d’entrées sous les transformations du [chapitre 31](#lot-64). Un essai commun ne suffit pas à établir l’équivalence. Deux capacités de 1 et 2 acceptent toutes deux la demande 0,5, mais seule la seconde accepte 1,5.

## Lot 67

Les quatre résultats du chapitre 34 portent le total à **185 sur 195**. Le modèle garde un graphe fini fixe. Les demandes et les capacités suivent des lois de puissance exactes à coefficients strictement positifs, avec des exposants réels propres à chaque type et à chaque ressource. Chaque type a au moins un voisin.

**[Q12 — Élasticités](TST/PowerBottlenecks.lean).** Lean relie le maximum des rapports de coupe au pic optimal du [chapitre 28](#lot-56). La dérivée du logarithme du rapport par rapport au logarithme de l’échelle est la moyenne des exposants de demande pondérée par les demandes, diminuée de la moyenne des exposants de capacité pondérée par les capacités accessibles. Une coupe est active quand elle atteint le maximum. Le pic reste continu. En cas d’égalité, les [élasticités à gauche et à droite](TST/PowerBoundary.lean) sont respectivement le minimum et le maximum des élasticités actives.

**[34.1 — Loi dominante](TST/DominantScale.lean).** Sur chaque coupe, on soustrait le plus grand exposant des capacités accessibles du plus grand exposant des demandes. Le maximum de ces différences donne $p_*$. Pour les coupes qui atteignent cet exposant, on additionne de chaque côté les coefficients des termes dominants. Le plus grand rapport de ces sommes donne $\ell_*>0$. Lean vérifie que

$$
\lim_{\rho\to\infty}\frac{\chi(\rho)}{\ell_*\rho^{p_*}}=1.
$$

| Condition | Faisabilité à toute échelle suffisamment grande |
|---|---|
| $p_*<0$ ou $p_*=0$ et $\ell_*<1$ | Oui |
| $p_*>0$ ou $p_*=0$ et $\ell_*>1$ | Non |
| $p_*=0$ et $\ell_*=1$ | Les termes suivants peuvent décider du résultat |

Les [deux exemples à la frontière](TST/PowerBoundary.lean) ont des pics qui tendent vers 1. Pour toute échelle positive, $(\rho+1)/\rho$ correspond à une demande irréalisable et $\rho/(\rho+1)$ à une demande réalisable.

**[34.2 — Zéros](TST/PowerZeros.lean) et [34.3 — Régimes de coupe](TST/PowerRegimes.lean).** Après regroupement des exposants identiques et suppression des coefficients nuls, une somme de $L\geq1$ puissances possède au plus $L-1$ zéros positifs distincts. La preuve divise directement par une puissance positive et applique le théorème de Rolle. Pour comparer deux coupes, Lean développe la différence des produits croisés. Les deux rapports sont identiques partout ou se rencontrent en un nombre fini de points. Hors de ces points candidats, l’ensemble des coupes actives reste constant sur chaque intervalle. Un croisement entre coupes inactives peut laisser le maximum inchangé.

**[34.4 — Sensibilité aux capacités](TST/PeakSensitivity.lean).** À demande fixée, la dérivée à droite du pic dans la direction $v$ est le maximum des valeurs $-d(A)v(A)/k_A^2$ sur les coupes actives. Pour une demande non négative et non nulle, elle est strictement négative exactement quand chaque coupe active reçoit un gain de capacité total strictement positif. Une seule ressource commune à plusieurs coupes peut donc suffire si elle les atteint toutes.

## Lot 68

Les six résultats du chapitre 35 portent le total à **191 sur 195**. Ils précisent quand un changement d’échelle préserve le comportement d’un réseau et comment mesurer l’écart quand une interaction change.

**[35.1 — Composition](TST/ScaleComposition.lean).** La preuve représente le réseau par un produit fini de composants, états des liens compris. L’interconnexion peut exclure certains couples état-entrée. Lorsqu’elle admet une solution pour les ports, celle-ci doit être unique. Les composants partagent le facteur temporel $a>0$, la relation de compatibilité se transporte dans les deux sens et la règle de priorité des événements reste la même. Lean en déduit la covariance globale. Sous unicité des réponses, les trajectoires et les sorties se correspondent sur chaque segment, ainsi que les traces des exécutions hybrides finies. Pour un bilan linéaire, la compatibilité des transformations de stock et de débit s’écrit $B' D_\phi=aD_h B$.

**[35.2 — Écart dynamique](TST/DynamicDefect.lean).** À entrée normalisée identique, Lean compare $z(s)=D^{-1}y(s/a)$ à la trajectoire de référence. Si le défaut du champ normalisé est borné par $\varepsilon$ et si le champ de référence est $L$-lipschitzien, l’écart est majoré par $e^{Ls}e_0+\varepsilon(e^{Ls}-1)/L$ pour $L>0$, et par $e_0+\varepsilon s$ pour $L=0$. Sous contraction de taux $\gamma>0$, la borne devient $e^{-\gamma s}e_0+\varepsilon(1-e^{-\gamma s})/\gamma$. Une borne $E$ préserve une garde de marge $m$ si $L_g E<m$. Ces estimations supposent les conditions valables le long des trajectoires sur l’intervalle étudié. Le maintien dans le domaine reste à établir pour chaque application.

**[35.3 — Distorsion entre architectures](TST/CutDistortion.lean).** Sur les mêmes types, avec des capacités de coupe positives, Lean construit une demande non négative et non nulle qui atteint le pire rapport de pics. Son pic vaut 1 dans $A$ et vaut dans $B$

$$
L(A,B)=\max_{C\ne\varnothing}\frac{\kappa_A(C)}{\kappa_B(C)}.
$$

Pour $t>0$, l’inclusion $\mathcal P_A\subseteq t\mathcal P_B$ équivaut à $L(A,B)\le t$. La distance uniforme $\delta$ entre les logarithmes des signatures encadre le pic de $B$ entre $e^{-\delta}$ et $e^\delta$ fois celui de $A$. Sur les architectures, cette pseudo-distance s’annule exactement quand les ensembles de demandes réalisables coïncident.

**[35.4 — Réserve de récupération](TST/CapacityReserve.lean).** Si chaque coupe a une réserve initiale d’au moins $\eta$ et perd au plus une fraction $\varepsilon$ de sa capacité, avec $0\le\varepsilon<\eta\le1$, les deux architectures restent strictement stables. À arrivées et stocks initiaux identiques, $T_B\le T_A/(1-\varepsilon/\eta)$. Un seul canal peut atteindre la borne. Ainsi, avec 2 % de réserve initiale, une perte de 1 % de la capacité peut doubler le temps de récupération. Quand la perte atteint la réserve, cette garantie cesse de s’appliquer.

**[35.5 — Ressource commune](TST/SharedBottleneck.lean).** Dans le modèle de partage fluide simultané, la demande et les capacités locales sont multipliées par $\rho>0$, la capacité commune $M>0$ par $\rho^b$. Pour un travail commun initial $W$, le pic minimal devient $\max\{\chi_*(d),\rho^{1-b}W/M\}$. Si le pic local reste au plus égal à 1, $W>0$ et $b<1$, la demande est réalisable exactement pour $\rho\le(M/W)^{1/(1-b)}$. Les délais d’une exécution séquentielle sont hors de ce modèle.

**[35.6 — Retard et stock du lien](TST/LinkDelay.lean).** Pour $u_\rho(t)=b\,u(at)$, avec $a>0$ et historique fourni, le transport est exact pour toute entrée si et seulement si $b=0$ ou $\tau_\rho=\tau/a$. **Précision pour la v0.9** — la nécessité de la loi sur le retard suppose $b\ne0$, car un gain nul efface toute information sur le retard. Pour un gain non nul, l’erreur normalisée est au plus $L_u|a\tau_\rho-\tau|$. Pour une entrée continue, la dérivée du stock en transit est le débit entrant moins le débit sortant. Avec le retard homologue et $b>0$, multiplier la capacité de stockage par $b/a$ conserve la charge normalisée.

## Lot 69

Les propositions 42.1 à 42.3 portent le total à **194 sur 195**. Le [lot suivant](#lot-70) reprend le théorème 8.5. Les programmes ouverts 42.4 et 42.6 sont hors du décompte.

**42.1 — Variation et dissipation d’un champ.** Pour $H[h]=\int_\Omega\psi(h,\nabla h)\,dr$, Lean calcule la dérivée de $H[h+sv]$ en $s=0$. Si le terme de bord de cette variation s’annule, la dérivée vaut $\int_\Omega \tau v\,dr$ avec $\tau=\partial_h\psi-\nabla\cdot\partial_{\nabla h}\psi$. La [preuve de la première variation](TST/FirstVariation.lean) différencie sous l’intégrale grâce à une domination intégrable locale. Pour une évolution lisse, on exige aussi que les dérivées spatiales et temporelles commutent.

La [formule de Green](TST/SpatialFlux.lean) utilise le théorème de la divergence sur le domaine. Pour les pavés de toute dimension positive, Lean le déduit de Mathlib et écrit le flux sortant comme somme des intégrales orientées sur les faces. Pour une autre géométrie, il faut fournir la formule de Gauss correspondante.

Le terme de bord du transport reste présent. Sous $\partial_t h=-\nabla\cdot j+s$ et $j=-M\nabla\tau$ avec $M$ symétrique positive au sens large, le [bilan de dissipation](TST/DistributedDissipation.lean) donne

$$
\dot H=-\int_\Omega \nabla\tau^\top M\nabla\tau\,dr
-\int_{\partial\Omega}\tau j\cdot n\,dS+\int_\Omega\tau s\,dr.
$$

Sans source et avec une puissance de bord nulle, $H$ est décroissante au sens large sur tout intervalle où ces hypothèses sont satisfaites. La preuve suppose une solution régulière et ne traite pas l’existence de solutions faibles.

**[42.2 — Disponibilité à volume fixe](TST/Availability.lean).** À partir des bilans d’énergie et d’entropie d’un système fermé, pour un nombre fini de contacts thermiques à températures positives et une température de référence constante $T_0>0$, Lean établit

$$
\frac{d}{dt}(E-T_0S+C)=\sum_k(1-T_0/T_k)\dot Q_k-\dot W-T_0\dot S_{\rm prod}.
$$

La puissance détruite $T_0\dot S_{\rm prod}$ est non négative. Elle s’annule exactement lorsque la production d’entropie est nulle. Si tous les contacts sont à $T_0$, la dérivée de la disponibilité est au plus $-\dot W$.

**[42.3 — Propagation des perturbations](TST/LayerPerturbation.lean).** La preuve utilise les activations du [chapitre 29](TST/LayerGain.lean). Chaque couche peut changer de dimension. Il suffit que son domaine lipschitzien contienne les deux activations d’entrée, nominale et perturbée. À profondeur $L$, l’écart de sortie est majoré par $\left(\prod_{\ell=0}^{L-1}g_\ell\right)\|\delta x_0\|$. Dans une même norme, une couche résiduelle $x\mapsto x+f(x)$ admet la borne $1+g$. Un grand produit de gains autorise une amplification sans garantir qu’elle se produise.

## Lot 70

**Théorème 8.5 — Correction d’Itô, p. 28.** Le bilan stochastique et le bilan moyen intégré sont démontrés. La dérivation de l’espérance exige de préciser le sens de l’égalité. Les [preuves et le contre-exemple](TSTLocalIto.lean) distinguent trois conclusions.

| Énoncé | Portée temporelle |
|---|---|
| Bilan stochastique de $H(X_t)$ | Presque sûrement, simultanément pour tout $t\in[0,T]$ |
| Bilan de $\mathbb E[H(X_t)]$ sous les hypothèses d’intégrabilité et de centrage | Tout $t\in[0,T]$ |
| Dérivée de $\mathbb E[H(X_t)]$ égale au générateur moyen | Presque tout $t\in(0,T)$, ainsi que tout instant intérieur de continuité du générateur moyen |

### Précision proposée pour la v0.9

Dans le théorème 8.5, conserver la formule stochastique et préciser la phrase sur l’espérance comme suit.

> Supposons $H(X_0)$ intégrable, $\mathcal L H(X_s,u_s)$ intégrable pour la mesure produit du temps et de la probabilité, et l’intégrale stochastique intégrable et de moyenne nulle à chaque horizon considéré. Pour $g(s)=\mathbb E[\mathcal L H(X_s,u_s)]$, on a
>
> $$\mathbb E[H(X_t)]=\mathbb E[H(X_0)]+\int_0^t g(s)\,ds.$$
>
> La dérivée du membre de gauche vaut $g(t)$ presque partout en temps et en tout instant intérieur où $g$ est continue.

**Pourquoi cette précision est nécessaire.** Prendre $X_0=0$, $F(x,u)=u$, $u(t)=\mathbf 1_{\{1\}}(t)$, un bruit nul et $H(x)=x$ sur l’horizon $[0,2]$. L’intégrale temporelle de cette dérive bornée est nulle. L’unique trajectoire est donc constante. À $t=1$, la dérivée de l’espérance vaut 0 et le générateur moyen vaut 1. Les déclarations `spike_integrability` et `pointwise_failure` vérifient les conditions d’intégrabilité, la nullité du bruit et l’échec de l’égalité ponctuelle. Le bilan intégré reste exact.

### Portée de la preuve

**Diffusion donnée.** Le modèle accepte un état initial aléatoire, des ensembles finis de coordonnées et de bruits, et une dérive intégrable le long de presque toute trajectoire. Les trajectoires d’état sont continues presque sûrement, adaptées et prévisibles. Les conducteurs browniens sont continus sur une filtration commune et chaque paire distincte satisfait les hypothèses d’indépendance de MathFin. Les coefficients évalués le long de la solution peuvent être discontinus.

**Localisation.** Une solution est donnée par son équation intégrale locale. Sur chaque horizon fini, on dispose de noyaux prévisibles de carré intégrable qui représentent les amplitudes jusqu’aux temps de coupure. Presque sûrement, ces temps couvrent finalement l’horizon. Le constructeur `ofStopped` déduit de ces données la représentation utilisée par la preuve. Si les amplitudes sont déjà de carré intégrable sur l’horizon, on peut prendre toutes les coupures égales à $T$. L’existence d’une solution et la construction de ses représentations locales à partir de coefficients bruts restent à justifier pour l’équation étudiée.

**Covariations.** Le module [TSTPredictable](TSTPredictable.lean) approche les noyaux de la filtration commune en $L^2$ par des processus continus adaptés bornés. Une estimation bilinéaire contrôle l’erreur des intégrales de produits. Les sommes de covariation pondérées convergent dans $L^1$ vers l’intégrale du produit pour le même conducteur et vers zéro pour deux conducteurs indépendants.

**Bilan.** Le module [TSTLocalIto](TSTLocalIto.lean) combine les limites sur une sous-suite commune avec le développement de Taylor. Les troncatures de $H\in C^2$ et les représentations locales des amplitudes se stabilisent le long de presque toute trajectoire. Le terme aléatoire est construit comme limite des intégrales d’Itô des gradients tronqués. Le théorème `process_ito` en fournit une version continue et `generator_eq` identifie la correction matricielle $\tfrac12\operatorname{tr}(\Sigma\Sigma^\top\nabla^2 H)$. Le théorème `centered_of_dominated` donne un critère suffisant de centrage par domination intégrable. Le théorème `expected_ito` établit les deux conclusions en espérance.

Ces modules adaptent des preuves de Granville Gu dans MathFin, notamment les rampes d’approximation et la partie déterministe de la formule d’Itô. Les fichiers sources signalent les modifications et la [licence Apache 2.0](LICENSE-MathFin) est incluse.

## Reproduire la vérification

Lean et mathlib sont épinglés en version 4.36.0. Avec Elan, le fichier `lean-toolchain` sélectionne la version du projet. Dans cette copie de travail macOS, on peut aussi utiliser la distribution installée dans le cache du dépôt en exécutant depuis sa racine la commande suivante.

```sh
export PATH="$PWD/.lake/toolchains/lean-4.36.0/bin:$PATH"
```

Depuis la racine du dépôt, ces commandes récupèrent les dépendances compilées puis vérifient les preuves en traitant les avertissements du projet comme des erreurs.

```sh
lake env lean --version
python3 scripts/mathlib-imports.py | xargs lake exe cache get
lake build TST TSTV10 --wfail
lake env lean -DwarningAsError=true scripts/AuditV10.lean
lake build TSTLocalIto
lake env lean -DwarningAsError=true scripts/AuditIto.lean
lake build TSTGaussian TSTStationary TSTVectorBrownian TSTConvergence TSTPotentialBalance
lake env lean scripts/AuditGaussian.lean
```

Pour revérifier les déclarations du projet et de ses dépendances dans un environnement vierge du noyau, exécuter `LEAN_NUM_THREADS=2 lake env leanchecker --fresh -v TST`.

Le module `TST` couvre les lots 1 à 8. Pour le lot 9a, importer `TSTIto` et remplacer `TST` par `TSTIto` dans la commande du noyau. Utiliser `TSTFinite` pour le lot 9b et `TSTLocalIto` pour le lot 70. Ce dernier importe les deux précédents. BrownianMotion contient des déclarations inachevées. L’[audit](scripts/AuditIto.lean) contrôle les dépendances transitives de la formule importée et des résultats locaux de la formule d’Itô. Seuls `propext`, `Classical.choice` et `Quot.sound` sont admis. Pour examiner les axiomes utilisés par une preuve depuis Lean, employer par exemple le fragment suivant.

```lean
import TST
#print axioms TST.Observation.deterministic_closure_iff
```
