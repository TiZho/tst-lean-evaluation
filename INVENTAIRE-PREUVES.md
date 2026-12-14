# Inventaire des démonstrations Lean de la TST v0.9

**Périmètre.** Les 44 chapitres de la formulation canonique v0.9 contiennent **195 résultats numérotés à démontrer** (95 théorèmes, 81 propositions, 14 corollaires et 5 lemmes). Le catalogue des annexes comporte **176 identifiants**. Un identifiant peut regrouper plusieurs résultats, des définitions, des exemples ou un programme ouvert. Certains résultats, notamment ceux des chapitres 3 et 4, ont un numéro d’énoncé sans identifiant de catalogue.

**Lecture.** Chaque résultat numéroté figure ci-dessous avec sa référence et sa page imprimée. Les lignes « Complément » couvrent aussi des énoncés sans numéro et quelques contre-épreuves proposées. Les définitions et les neuf axiomes de modélisation décrivent les objets et hypothèses à encoder. Les exemples appellent des témoins ou des calculs vérifiés. Les conjectures et programmes ouverts gardent leur statut scientifique. D, R, T et C reproduisent les statuts du manuscrit. Le nombre final de déclarations Lean dépendra du découpage des preuves et des lemmes réutilisés.

**Avancement.** Les lots 1 à 70 traitent les 195 résultats numérotés avec Lean 4.36.0. Les lots 1 à 69 en comptabilisaient 194. Pour [8.5](README.md#lot-70), le bilan stochastique est démontré et le bilan en espérance est vérifié sous la précision « presque partout en temps » pour sa dérivée. Le total de 195 résultats vérifiés suppose cette précision. Lean réfute la lecture ponctuelle sous la seule intégrabilité.

- Lemme 2.4 — [identité d’accumulation et cas de signe](TST/Balance.lean).
- Proposition 37.4 — [fermeture sur les fibres et contre-exemple de parité](TST/Observation.lean).
- Proposition 37.7 — [conservation par enrichissement descriptif](TST/Enrichment.lean).
- Théorème 20.1 — [caractérisation à horizon fini, point fixe maximal et politique stationnaire](TST/Viability.lean).
- Théorème 20.3 — [atteinte, maintien et rang minimal de récupération](TST/Recovery.lean).
- Théorème 20.5 — [exactitude et point fixe de la récurrence sur les états d’information](TST/Belief.lean).
- Théorème 20.6 — [transfert causal par simulation et maintien d’un invariant](TST/Simulation.lean).
- Proposition 37.5 — [sûreté et cible sous une enveloppe d’observation](TST/Envelope.lean).
- Lot 3 — les dix résultats des chapitres 38 à 40 sont reliés ci-dessous à leurs preuves et regroupés dans le [bilan du lot 3](README.md#lot-3).
- Lot 4 — les onze résultats des chapitres 2 et 3 figurent dans le [bilan du lot 4](README.md#lot-4).
- Lot 5 — les treize résultats des chapitres 4 et 5 figurent dans le [bilan du lot 5](README.md#lot-5).
- Lot 6a — les huit résultats 6.2 à 6.9 figurent dans le [bilan du lot 6](README.md#lot-6).
- Lot 6b — les huit résultats 6.10, 6.11, 19.1 et 19.3 à 19.7 figurent dans le [bilan du lot 6b](README.md#lot-6b).
- Lot 7 — les dix-neuf résultats des chapitres 7, 9, 10 et 37 figurent dans le [bilan du lot 7](README.md#lot-7).
- Lot 8 — neuf résultats vérifiés et une preuve partielle de 8.5, exclue du total, figurent dans le [bilan du lot 8](README.md#lot-8).
- Lot 9a — [cas à deux bruits de 8.5](README.md#lot-9a), sans changement du total.
- Lot 9b — [formule multidimensionnelle pour H de classe C²](README.md#lot-9b), sous hypothèses supplémentaires sur la diffusion.
- Lot 10 — les propositions 12.4, 12.13 et 12.14 et un exemple de rupture en réseau figurent dans le [bilan du lot 10](README.md#lot-10).
- Lot 11a — les théorèmes 12.3, 12.5 et 12.6 figurent dans le [bilan du lot 11a](README.md#lot-11a).
- Lot 11b — les propositions 12.7 à 12.9 figurent dans le [bilan du lot 11b](README.md#lot-11b).
- Lot 11c — les résultats 12.10 à 12.12 figurent dans le [bilan du lot 11c](README.md#lot-11c). Le théorème 12.10 est vérifié sous sa formulation en lois de transition.
- Lot 12 — le théorème 13.2 et la proposition 13.3 figurent dans le [bilan du lot 12](README.md#lot-12).
- Lot 13 — le théorème 13.4 et la proposition 13.5 figurent dans le [bilan du lot 13](README.md#lot-13).
- Lot 14 — le théorème 13.6 figure dans le [bilan du lot 14](README.md#lot-14).
- Lot 15 — le théorème 13.8 et la proposition 13.9 figurent dans le [bilan du lot 15](README.md#lot-15).
- Lot 16 — le théorème 13.10 figure dans le [bilan du lot 16](README.md#lot-16).
- Lot 17 — la proposition 13.11 figure dans le [bilan du lot 17](README.md#lot-17).
- Lot 18 — les cinq exemples du chapitre 14 figurent dans le [bilan du lot 18](README.md#lot-18).
- Lot 19 — les propositions 15.2 et 15.3 figurent dans le [bilan du lot 19](README.md#lot-19).
- Lot 20 — les propositions 15.4 et 15.5 figurent dans le [bilan du lot 20](README.md#lot-20).
- Lot 21 — le théorème 15.6 et la proposition 15.7 figurent dans le [bilan du lot 21](README.md#lot-21).
- Lot 22 — les propositions 15.8 et 15.9 figurent dans le [bilan du lot 22](README.md#lot-22).
- Lot 23 — le théorème 16.1 figure dans le [bilan du lot 23](README.md#lot-23).

### Découpage du lot 2

| Partie | Résultats numérotés | État |
|---|---|---|
| A · État observé | 20.1 (V01) et 20.3 (V02), avec les exemples 20.2 et 20.4 | Vérifiée |
| B · Information partielle et abstraction | 20.5 (V03), 20.6 (V04) et 37.5 (T03) | Vérifiée |

## Parcours vers le transfert causal (lots 1 à 3)

| Ordre | Référence | Ce qu’on doit pouvoir vérifier |
|---|---|---|
| 1 | Définition 2.3 et lemme 2.4 | Sur un canal et une fenêtre déclarés, dériver les trois cas de signe de la variation du stock pour un volume résolu strictement positif. Représenter aussi les deux cas de dénominateur nul. |
| 2 | T03, propositions 37.4–37.5 | Prouver la caractérisation par les fibres, vérifier le contre-exemple de parité, puis transférer la sûreté et la cible depuis l’enveloppe abstraite. |
| 3 | V01, V03, V04 et T06 | Définir les politiques causales sur horizon fini, l’information disponible et les prédécesseurs robustes. Réutiliser ces définitions dans les preuves de transfert. |
| 4 | T07, théorème 38.2 et corollaire 38.3 | Construire la politique transférée pour tout horizon fini, puis comparer les coûts avec le même témoin par transition et des coûts de préfixe ordonnés. |
| 5 | T08, proposition 38.5 | Composer les transformations causales et prouver le préordre de raffinement relatif à la tâche. |

Les autres chapitres sont classés dans l’ordre du manuscrit pour permettre la relecture. Les résultats de calcul stochastique, de transport optimal et d’analyse continue nécessiteront un examen des théorèmes de bibliothèque et de leurs hypothèses avant implémentation.

## Catalogue par chapitre

### 1. Fondements, classes et contrats (p. 1–3)

Déclarer la frontière, les types de stocks, la dynamique, les observations et les exigences. Les neuf axiomes de modélisation deviennent des champs ou des hypothèses des modèles concernés.

**§ 1.2 · Définition générale d’un ST**

- Définition **1.1** — Réalisation tensionnelle générale (p. 1).

**§ 1.3 · Axiomes de modélisation**

- Axiome de modélisation **1.2** — Frontière et typage (p. 2).
- Axiome de modélisation **1.3** — Bilan et compatibilité (p. 2).
- Axiome de modélisation **1.4** — Dualité conditionnelle (p. 2).
- Axiome de modélisation **1.5** — Constitution et pluralité des réponses (p. 2).
- Axiome de modélisation **1.6** — Interconnexions explicites (p. 2).
- Axiome de modélisation **1.7** — Capacités et événements (p. 2).
- Axiome de modélisation **1.8** — Composition sous contrat (p. 2).
- Axiome de modélisation **1.9** — Fonction et observation (p. 2).
- Axiome de modélisation **1.10** — Portée des garanties (p. 2).

### 2. Comptabilité et observables (p. 4–7)

Fixer un canal homogène, une même fenêtre et le registre des sauts. La positivité du dénominateur intervient dans les équivalences de signe. Traiter séparément l’inactivité et le ratio infini.

**A01 · État, stocks et potentiel** (D + R, § 2.1, p. 4)

- Définition **2.1** — Application de stocks (p. 4).
- Proposition **2.2** — Compatibilité exacte (p. 4). [Preuve Lean](TST/StockAccounting.lean).

**§ 2.2 · Alpha et son contrat de signe**

- Définition **2.3** — Ratio de bilan (p. 4).
- Lemme **2.4** — Identité d’accumulation (p. 5).

**A02 · Unités et conventions de flux** (R, § 2.3, p. 5)

- Proposition **2.5** — Invariance dimensionnelle et non-invariance au transit (p. 5). [Preuve Lean](TST/StockAccounting.lean).

**A03 · Productions, pertes et sauts** (D + R, § 2.4, p. 5)

- Définition **2.6** — Registre complet (p. 5).
- Lemme **2.7** — Annulation interne (p. 5). [Preuve Lean](TST/StockAccounting.lean).

**A04 · Exposition et évolution de la criticité** (D + R, § 2.5, p. 6)

- Définition **2.8** — Exposition à la résolution (p. 6).
- Théorème **2.9** — Pont bilan–capacité (p. 6). [Preuve Lean](TST/StockAccounting.lean).

**A05 · Résolution comptable et succès fonctionnel** (D + R, § 2.6, p. 6)

- Exemple **2.10** — File pleine (p. 6).

**A06 · Canaux vectoriels et ordre partiel** (D + R, § 2.7, p. 7)

- Proposition **2.11** — Perte par scalarisation (p. 7). [Preuve Lean](TST/StockAccounting.lean).

### 3. Noyau potentiel et résultats hérités (p. 8–10)

Préciser la régularité des champs, l’antisymétrie de J, la positivité de R et les hypothèses locales sur le potentiel. Pour la convergence, expliciter l’ensemble invariant de dissipation nulle.

**§ 3.1 · Réalisation port-hamiltonienne**

- Théorème **3.1** — Identité de stockage et passivité (p. 8). [Preuve Lean](TST/PortHamiltonian.lean).

**§ 3.2 · Stabilité et composition**

- Théorème **3.2** — Stabilité dissipative locale (p. 8). [Preuve Lean](TST/DissipativeStability.lean).
- Théorème **3.3** — Composition de ports conservatifs (p. 9). [Preuve Lean](TST/PortHamiltonian.lean).

**§ 3.3 · Raideurs, modes et linéarisation corrigée**

- Lemme **3.4** — Décomposition locale (p. 9). [Preuve Lean](TST/EnergyModes.lean).
- Proposition **3.5** — Linéarisation d’un régime alimenté (p. 9). [Preuve Lean](TST/PortHamiltonian.lean).

**§ 3.4 · Résultante vectorielle et non-normalité**

- Lemme **3.6** — Cohérence vectorielle (p. 10). [Preuve Lean](TST/EnergyModes.lean).

### 4. Taxonomie des interconnexions (p. 11–13)

Distinguer les hypothèses de stationnarité, de partage libre des flux et d’acyclicité. Une capacité de coupe borne un débit sous le contrat annoncé.

**§ 4.1 · Graphe à ports**

- Définition **4.1** — Structure d’interconnexion (p. 11).

**§ 4.3 · Capacités de chemins et coupes stationnaires**

- Proposition **4.2** — Série et parallèle idéaux (p. 12). [Preuve Lean](TST/NetworkFlows.lean).
- Théorème **4.3** — Borne de coupe stationnaire (p. 13). [Preuve Lean](TST/NetworkFlows.lean).

**§ 4.4 · DAG, boucles et redondance**

- Théorème **4.4** — Propagation finie dans un DAG (p. 13). [Preuve Lean](TST/GraphSpectrum.lean).

### 5. Graphes, diffusion et cascades (p. 14–17)

Déclarer l’incidence orientée, les poids et la conservation. La série de la résolvante positive requiert un rayon spectral inférieur à un. La sensibilité spectrale exige les hypothèses sur la valeur propre.

**B01 · Localisation spectrale par CFC** (R, § 5.1, p. 14)

- Théorème **5.1** — Décomposition du rayon spectral (p. 14). [Preuve Lean](TST/GraphSpectrum.lean).

**B02 · Circulation invisible aux stocks nodaux** (R, § 5.2, p. 14)

- Théorème **5.2** — Décomposition orthogonale des flux (p. 14). [Preuve Lean](TST/GraphDiffusion.lean).
- Corollaire **5.3** — Condition de placement de capteurs (p. 14). [Preuve Lean](TST/GraphDiffusion.lean).

**B03 · Coupe dynamique et réserve d’absorption** (R, § 5.3, p. 15)

- Théorème **5.4** — Échéance de saturation d’une région (p. 15). [Preuve Lean](TST/NetworkFlows.lean).

**B04 · Recirculation et saturation de service** (R, § 5.4, p. 15)

- Théorème **5.5** — Résolvante positive (p. 15). [Preuve Lean](TST/Cascade.lean).

**B05 · Sensibilité aux arêtes** (R, § 5.5, p. 15)

- Proposition **5.6** — Dérivée de la charge et du rayon spectral (p. 16). [Preuve Lean](TST/EdgeSensitivity.lean).

**B06 · Enveloppe robuste de cascade** (R, § 5.6, p. 16)

- Théorème **5.7** — Gains et apports incertains (p. 16). [Preuve Lean](TST/Cascade.lean).

**B07 · Diffusion de tension** (T + R, § 5.7, p. 16)

- Théorème **5.8** — Dissipation sur graphe (p. 16). [Preuve Lean](TST/GraphDiffusion.lean).
- Corollaire **5.9** — Convergence quadratique à masse fixée (p. 16). [Preuve Lean](TST/GraphDiffusion.lean).

**B08 · Ressources conjointes et réserve réellement exploitable** (D + T, § 5.8, p. 17)

- Proposition **5.10** — Redondance sous budget partagé (p. 17). [Preuve Lean](TST/NetworkFlows.lean).

### 6. Hiérarchies, réduction et états cachés (p. 18–21)

Fixer la partition et les stocks d’interaction. La projection dynamique requiert la fermeture sur les fibres. Une erreur de date exige un franchissement transversal.

**C01 · Quotient comptable exact** (R, § 6.1, p. 18)

- Définition **6.1** — Partition de stocks compatibles (p. 18). [Définition Lean](TST/Hierarchy.lean).
- Théorème **6.2** — Bilan du quotient (p. 18). [Preuve Lean](TST/Hierarchy.lean).

**C02 · Associativité et stockage d’interaction** (R + T, § 6.2, p. 18)

- Proposition **6.3** — Associativité des comptes (p. 18). [Preuve Lean](TST/Hierarchy.lean).

**C03 · Contrats de ports et viabilité composée** (D + T, § 6.3, p. 19)

- Théorème **6.4** — Composition par certificats de frontière (p. 19). [Preuve Lean](TST/BoundaryContracts.lean).

**C04 · Fermeture dynamique exacte** (R + T, § 6.4, p. 19)

- Théorème **6.5** — Critère de projection (p. 19). [Preuve Lean](TST/Projection.lean).
- Corollaire **6.6** — Cas linéaire (p. 20). [Preuve Lean](TST/Projection.lean).

**C05 · Mémoire créée par réduction** (R, § 6.5, p. 20)

- Théorème **6.7** — Élimination linéaire exacte (p. 20). [Preuve Lean](TST/Memory.lean).

**C06 · Raideur effective par relaxation** (R, § 6.6, p. 20)

- Théorème **6.8** — Complément de Schur (p. 20). [Preuve Lean](TST/Relaxation.lean).

**C07 · Sécurité cachée sous agrégation** (D + R, § 6.7, p. 21)

- Proposition **6.9** — Charge agrégée et maximum local (p. 21). [Preuve Lean](TST/Hierarchy.lean).

**C08 · Budget d’erreur et événements** (R + T, § 6.8, p. 21)

- Théorème **6.10** — Erreur de réduction sur un horizon (p. 21). [Preuve Lean](TST/ReductionError.lean).
- Proposition **6.11** — Erreur de temps sous transversalité (p. 21). [Preuve Lean](TST/ReductionError.lean).

### 7. Géométrie, modes et résonance (p. 22–25)

Fixer le régime de référence, la métrique capacitaire et les gardes. Conserver la charge initiale dans le critère du gain transitoire et la phase dans le contre-exemple.

**D01 · Potentiel relatif d’un régime alimenté** (R, § 7.1, p. 22)

- Théorème **7.1** — Passivité relative (p. 22). [Preuve Lean](TST/QuadraticGuards.lean).

**D02 · Amplification dans une métrique de capacité** (R, § 7.2, p. 22)

- Théorème **7.2** — Gain transitoire capacitaire (p. 22). [Preuve Lean](TST/QuadraticGuards.lean).

**D03 · Gardes couplées et directions critiques** (R, § 7.3, p. 23)

- Théorème **7.3** — Borne énergétique d’une garde anisotrope (p. 23). [Preuve Lean](TST/QuadraticGuards.lean).

**D04 · Insuffisance universelle des signatures scalaires** (R, § 7.4, p. 23)

- Proposition **7.4** — Contre-exemple de phase (p. 23). [Preuve Lean](TST/Participations.lean).

**D05 · Fragilité modale pondérée** (R, § 7.5, p. 23)

- Proposition **7.5** — Concentration et capacités séparables (p. 24). [Preuve Lean](TST/Participations.lean).

**D06 · Participation et entropie hiérarchiques** (R, § 7.6, p. 24)

- Proposition **7.6** — Règle de chaîne (p. 24). [Preuve Lean](TST/Participations.lean).

**D07 · Potentiel global et topologie de l’état** (T + R, § 7.7, p. 24)

- Proposition **7.7** — Forme d’effort et exactitude (p. 24). [Preuve Lean](TST/Effort.lean).

**D08 · Résolution finie et asymptotique** (R, § 7.8, p. 25)

- Théorème **7.8** — Temps de résolution par comparaison (p. 25). [Preuve Lean](TST/ResolutionTime.lean).

### 8. Statistiques des flux et des franchissements (p. 26–29)

Fixer la fenêtre, la loi des volumes et les dénominateurs. Garder les hypothèses de dépendance temporelle, d’arrêt et de régularité propres à chaque résultat.

**E01 · Moyenne, pondération et covariance d’alpha** (R, § 8.1, p. 26)

- Théorème **8.1** — Agrégation temporelle exacte (p. 26). [Preuve Lean](TST/FlowStatistics.lean).

**E02 · Incertitude du ratio** (T, § 8.2, p. 26)

- Théorème **8.2** — Méthode delta pour volumes dépendants (p. 26). [Preuve Lean](TST/RatioLimit.lean).

**E03 · Autocovariance et accumulation** (R, § 8.3, p. 27)

- Théorème **8.3** — Variance du déséquilibre cumulé (p. 27). [Preuve Lean](TST/LagVariance.lean).

**E04 · Excursions et mémoire de charge** (D + R, § 8.4, p. 27)

- Complément — Prouver que la variation de stock est la différence des excursions positive et négative. Construire deux trajectoires de même bilan final et d’excursions différentes.

**E05 · Déséquilibre borné et exposition totale** (D + R, § 8.5, p. 27)

- Proposition **8.4** — Coordonnées bornées des deux flux (p. 27). [Preuve Lean](TST/FlowStatistics.lean).

**E06 · Bilan stochastique** (T + R, § 8.6, p. 28)

- Théorème **8.5** — Correction d’Itô (p. 28). [Preuve sous hypothèses de convergence](TST/Generator.lean) et [bilan stochastique à deux bruits](TSTIto.lean). [Bilan simultané et espérance pour un nombre fini arbitraire de bruits](TSTFinite.lean). **Vérifié avec précision de portée.** [Covariations prévisibles](TSTPredictable.lean) et [formule d’Itô locale](TSTLocalIto.lean) pour un état initial aléatoire, une dérive intégrable et des amplitudes localisées. Le bilan en espérance se dérive presque partout et à chaque instant intérieur de continuité du générateur moyen. Un contre-exemple exclut la version ponctuelle générale. [Lot 70 et rédaction proposée](README.md#lot-70).

**E07 · Premier franchissement probabiliste** (T, § 8.7, p. 28)

- Théorème **8.6** — Équation de temps moyen, version conditionnelle (p. 28). [Preuve Lean](TST/Generator.lean).

**E08 · Alertes répétées et garanties temporelles** (T + C, § 8.8, p. 29)

- Théorème **8.7** — Certificat élémentaire d’alerte uniforme (p. 29). [Preuve Lean](TST/UniformAlert.lean).

### 9. Viabilité, usure et transitions (p. 30–32)

Préciser les commandes, les perturbations, les gardes et les resets. Les bornes de temps utilisent des vitesses encadrées et la stabilité commutée dépend aussi de la fréquence des sauts.

**F01 · Admissibilité et noyau de viabilité** (D + T, § 9.1, p. 30)

- Définition **9.1** — Domaine admissible (p. 30).
- Définition **9.2** — Viabilité sur horizon (p. 30).
- Théorème **9.3** — Invariance d’un champ et de ses resets (p. 30). [Preuve Lean](TST/SafeControl.lean).

**F02 · Attribution de la variation capacitaire** (R, § 9.2, p. 30)

- Proposition **9.4** — Charge et dégradation (p. 31). [Preuve Lean](TST/Degradation.lean).

**F03 · Encadrement du temps avant seuil** (R, § 9.3, p. 31)

- Théorème **9.5** — Borne bilatérale de franchissement (p. 31). [Preuve Lean](TST/ResolutionTime.lean).

**F04 · Stabilité sous commutation** (T + R, § 9.4, p. 31)

- Théorème **9.6** — Coût multiplicatif des sauts (p. 31). [Preuve Lean](TST/ResolutionTime.lean).

**F05 · Dommage cumulatif et hystérésis** (D + T, § 9.5, p. 32)

- Proposition **9.7** — Exposition et réserve, pour une loi choisie (p. 32). [Preuve Lean](TST/Degradation.lean).

**F06 · Couplages inter-couches et délais** (R + T, § 9.6, p. 32)

- Théorème **9.8** — Seuil de couplage de deux couches (p. 32). [Preuve Lean](TST/Degradation.lean).

### 10. Résolution, fonction et commande (p. 33–35)

Distinguer atteinte, maintien et contraintes de chemin. Pour prolonger un plan, expliciter le domaine terminal, la commande terminale et la dynamique discrète.

**G01 · Opérateur de résolution comme trajectoire** (D, § 10.1, p. 33)

- Définition **10.1** — Résolution admissible (p. 33).

**G02 · Cible fonctionnelle et atteinte sûre** (D + T, § 10.2, p. 33)

- Définition **10.2** — Fonction du ST (p. 33).
- Corollaire **10.3** — Atteinte sûre conditionnelle (p. 33). [Preuve Lean](TST/ResolutionTime.lean).

**G03 · Externalisation et sensibilité du récepteur** (R + C, § 10.3, p. 34)

- Proposition **10.4** — Coût marginal d’un transfert (p. 34). [Preuve Lean](TST/SafeControl.lean).

**G04 · Filtre de viabilité robuste** (T, § 10.4, p. 34)

- Théorème **10.5** — Filtre par barrières (p. 34). [Preuve Lean](TST/SafeControl.lean).

**G05 · Faisabilité récursive de la planification** (T, § 10.5, p. 35)

- Théorème **10.6** — Décalage d’un plan, version déterministe discrète (p. 35). [Preuve Lean](TST/SafeControl.lean).

**G06 · Priorité multidimensionnelle** (D + C, § 10.6, p. 35)

- Programme ouvert **10.7** — Résolution hiérarchique (p. 35).

### 11. Identification, comparaison et réfutabilité (p. 36–39)

Fixer les observations disponibles et la classe de modèles. Construire les ambiguïtés par témoins et réserver les gains prédictifs hors échantillon à l’évaluation empirique.

**H01 · Identifiabilité de la réalisation** (T + R, § 11.1, p. 36)

- Proposition **11.1** — Ambiguïté d’échelle du potentiel (p. 36). [Preuve Lean](TST/DynamicIdentification.lean).

**H02 · Limite informationnelle d’une signature** (R, § 11.2, p. 36)

- Théorème **11.2** — Traitement déterministe de l’information (p. 36). [Preuve Lean](TST/SignatureInformation.lean).

**H03 · H7 : valeur prédictive sous ressources comparables** (C, § 11.3, p. 37)

- Conjecture ouverte **11.3** — H7 révisée : anticipation hors échantillon (p. 37).

**H04 · H8 : transfert identifiable** (C, § 11.4, p. 37)

- Conjecture ouverte **11.4** — H8 révisée : transfert hors identification (p. 37).

**H05 · Équivalence isotensionnelle restreinte** (T + C, § 11.5, p. 38)

- Définition **11.5** — Équivalence dynamique exacte (p. 38).
- Proposition **11.6** — Conséquence de l’équivalence (p. 38). [Preuve Lean](TST/DynamicIdentification.lean).
- Conjecture ouverte **11.7** — Compression utile dans une classe fixée (p. 38).

**H06 · Réfutations actives et invariances** (D + C, § 11.6, p. 38)

- Complément — Instancier les invariances métamorphiques démontrables et les contre-modèles de réfutation. Les protocoles de validation restent expérimentaux.

### 12. Représentation statistique tensionnelle (p. 40–46)

Fixer la mesure de référence, le rang de la covariance et le régime. Distinguer couverture à paramètres connus, calibration échangeable et contrainte externe.

**S01 · Régime de référence et potentiel statistique** (D, § 12.1, p. 40)

- Définition **12.1** — Représentation statistique candidate (p. 40).
- Définition **12.2** — Trois rôles distincts (p. 40).

**S02 · Représentation gaussienne et dualité** (R, § 12.2, p. 41)

- Théorème **12.3** — Géométrie d’une gaussienne non dégénérée (p. 41). [Preuve Lean](TSTGaussian.lean).
- Proposition **12.4** — Invariance affine (p. 41). [Preuve Lean](TST/StatisticalGeometry.lean).

**S03 · Région nominale et dimensions** (R + T, § 12.3, p. 41)

- Théorème **12.5** — Couverture gaussienne à paramètres connus (p. 41). [Preuve Lean](TSTGaussian.lean).

**S04 · Calibration finie et surveillance répétée** (T, § 12.4, p. 42)

- Théorème **12.6** — Seuil par rangs sur une calibration échangeable (p. 42). [Preuve Lean](TST/Calibration.lean).

**S05 · Densités générales et changements de coordonnées** (R, § 12.5, p. 43)

- Proposition **12.7** — Terme jacobien d’une densité (p. 43). [Preuve Lean](TST/StatisticalChanges.lean).
- Proposition **12.8** — Normalisation par quantiles (p. 43). [Preuve Lean](TSTGaussian.lean).

**S06 · Références contextuelles et mobiles** (R, § 12.6, p. 43)

- Proposition **12.9** — Variation d’un potentiel gaussien mobile (p. 43). [Preuve Lean](TST/StatisticalChanges.lean).

**S07 · Existence de réalisations gaussiennes** (T, § 12.7, p. 44)

- Théorème **12.10** — Famille de réalisations stationnaires compatibles (p. 44). [Preuve en lois de transition](TST/GaussianFlow.lean).

**S08 · Dissipation, fluctuations et alpha de moyenne** (R, § 12.8, p. 45)

- Proposition **12.11** — Bilan déterministe et bilan stochastique (p. 45). [Preuve Lean](TSTStationary.lean).
- Corollaire **12.12** — Alpha du potentiel moyen (p. 45). [Preuve Lean](TST/GaussianDynamics.lean).

**S09 · Raccordement aux gardes fonctionnelles** (R, § 12.9, p. 45)

- Proposition **12.13** — Bornes gaussiennes de gardes déclarées (p. 45). [Preuve Lean](TST/StatisticalGeometry.lean).

**S10 · Composition gaussienne et élimination** (R, § 12.10, p. 46)

- Proposition **12.14** — Décomposition conditionnelle exacte (p. 46). [Preuve Lean](TST/StatisticalGeometry.lean).

### 13. Identification inverse et transfert des garanties (p. 47–52)

Déclarer la classe compatible, les observations, les retards, les entrées et les erreurs. La décision robuste à un pas exige une commande commune aux états compatibles.

**I01 · Ensemble des réalisations compatibles** (D + C, § 13.1, p. 47)

- Définition **13.1** — Problème inverse relatif à une classe (p. 47).

**I02 · Non-identifiabilité à partir de la distribution** (R, § 13.2, p. 48)

- Théorème **13.2** — Même loi, temps et circulation différents (p. 48). [Preuve Lean](TST/InverseObservation.lean).
- Proposition **13.3** — Indétermination des flux bruts et des capacités (p. 48). [Preuve Lean](TST/InverseObservation.lean).

**I03 · Identification temporelle d’une réalisation linéaire** (T + R, § 13.3, p. 48)

- Théorème **13.4** — Reconstruction par covariance à retards (p. 48). [Preuve Lean](TST/LagIdentification.lean).
- Proposition **13.5** — Ambiguïté de phase à pas d’observation fixé (p. 49). [Preuve Lean](TST/SampledRotation.lean).

**I04 · Actions, excitation et erreur d’identification** (T, § 13.4, p. 49)

- Théorème **13.6** — Identification d’un modèle linéaire discret complet (p. 49). [Preuve Lean](TST/DiscreteIdentification.lean).

**I05 · Information partielle et décisions communes** (R, § 13.5, p. 50)

- Définition **13.7** — Ensemble d’information (p. 50). [Définition Lean](TST/PartialInformation.lean).
- Théorème **13.8** — Limite de précision d’une sortie scalaire (p. 50). [Preuve Lean](TST/PartialInformation.lean).
- Proposition **13.9** — Action sûre commune à un pas (p. 50). [Preuve Lean](TST/PartialInformation.lean).

**I06 · Transfert sous erreur de modèle contrôlée** (T, § 13.6, p. 51)

- Théorème **13.10** — Propagation d’une enveloppe d’identification (p. 51). [Preuve Lean](TST/IdentificationEnvelope.lean).

**I07 · Transport du potentiel par le modèle d’observation** (R, § 13.7, p. 51)

- Proposition **13.11** — Potentiel relevé et directions invisibles (p. 51). [Preuve générale](TST/ObservedPotential.lean) et [cas gaussien](TSTGaussian.lean).

**I08 · Réfutabilité et programme d’identification** (D + C, § 13.8, p. 52)

- Définition **13.12** — Dossier d’identification (p. 52).
- Programme ouvert **13.13** — Reconstruction utile, hypothèse H9 (p. 52).

### 14. Exemples de reconstruction et contre-exemples (p. 53–55)

Reprendre les modèles synthétiques et leurs paramètres pour construire des témoins explicites des résultats du chapitre 13.

**§ 14.1 · Une même dispersion, deux relaxations**

- [Relaxations et potentiel moyen](TST/ReconstructionExamples.lean).

**§ 14.2 · Corrélation, direction et hiérarchie**

- [Modes de la covariance et décomposition conditionnelle](TST/ReconstructionExamples.lean).

**§ 14.3 · Seuil nominal et contrainte externe**

- [Gardes et probabilité de surveillance](TST/ReconstructionExamples.lean).

**§ 14.4 · Régime qui s’adapte ou système qui s’apaise**

- [Changement de référence](TST/ReconstructionExamples.lean).

**§ 14.5 · Aliasing et variable cachée**

- [Rotations aux pas entier et demi-entier](TST/SampledRotation.lean) et [état caché](TST/ReconstructionExamples.lean).

### 15. Couplages statistiques et réponses conditionnelles (p. 56–59)

Fixer les variables conditionnées et la partition. Vérifier la non-dégénérescence des blocs et les conditions permettant de dériver une moyenne conditionnelle.

**S11 · Couplage joint, copules et interaction de potentiel** (D + R, § 15.1, p. 56)

- Définition **15.1** — Couplage statistique ponctuel (p. 56).
- Proposition **15.2** — [Interaction géométrique](TST/StatisticalCoupling.lean) (p. 56).
- Proposition **15.3** — [Marginales identiques, couplages distincts](TST/GaussianCoupling.lean) (p. 57).

**S12 · Lois conditionnelles et sensibilité de la moyenne** (R + T, § 15.2, p. 57)

- Proposition **15.4** — [Régression gaussienne complète](TST/GaussianRegression.lean) (p. 57).
- Proposition **15.5** — [Moyenne et tension conditionnelles générales](TST/ConditionalResponse.lean) (p. 58).

**S13 · Raideurs croisées et réponse modale locale** (R, § 15.3, p. 58)

- Théorème **15.6** — [Sensibilité d’un mode conditionnel](TST/ConditionalMode.lean) (p. 58).
- Proposition **15.7** — [Graphe de précision gaussien](TST/PrecisionGraph.lean) (p. 58).

**S14 · Factorisation hiérarchique et interactions d’ordre supérieur** (R, § 15.4, p. 59)

- Proposition **15.8** — [Composition logarithmique exacte](TST/CollectiveInteraction.lean) (p. 59).
- Proposition **15.9** — [Les couples ne déterminent pas toujours le collectif](TST/CollectiveInteraction.lean) (p. 59).

### 16. Fisher, réalisations non gaussiennes et dissipation des lois (p. 60–64)

Déclarer le domaine, les conditions au bord et la régularité des densités. L’invariance, la convergence, le bilan du potentiel moyen et la dissipation de KL sont des obligations distinctes.

**S15 · Information de localisation et raideur moyenne** (R + T, § 16.1, p. 60)

- Théorème **16.1** — [Identités de Fisher dans les coordonnées observées](TST/LocationFisher.lean) (p. 60).

**S16 · Familles de réalisations non gaussiennes** (T + R, § 16.2, p. 61)

- Théorème **16.2** — Existence et invariance dans une classe lipschitzienne (p. 61). **Vérifié.** Le [lot 24o](README.md#lot-24o) déduit l’indépendance et la stationnarité des accroissements vectoriels des lois browniennes des coordonnées indépendantes, construit le facteur $\sqrt{2R}$ et réunit existence forte globale, unicité et invariance de Gibbs. [Énoncé Lean](TSTVectorBrownian.lean).
  Le [lot 24a](README.md#lot-24a) : stationnarité de Fokker–Planck et la stabilité trajectorielle. Le [lot 24b](README.md#lot-24b) construit une solution adaptée globale pour un conducteur continu. Le [lot 24c](README.md#lot-24c) prouve que le flot constant de Gibbs satisfait l’équation faible sur tout horizon. Le [lot 24d](README.md#lot-24d) établit la mesurabilité conjointe et les seconds moments de la solution brownienne issue de la loi de Gibbs. Le [lot 24e](README.md#lot-24e) identifie le générateur, démontre la propriété de martingale pour les tests affines et le passage des martingales arrêtées aux martingales globales pour les tests à support compact. Le [lot 24f](README.md#lot-24f) établit directement l’intégrabilité et l’identité d’espérance conditionnelle du résidu d’Itô pour les tests non linéaires à support compact, en coordonnées sur la solution issue de Gibbs. Le [lot 24g](README.md#lot-24g) démontre que les marginales de cette solution satisfont l’équation faible de Fokker–Planck sur tout horizon fini lorsque $SS^T=2R$. Le [lot 24h](README.md#lot-24h) démontre une borne de comparaison par tests rétrogrades approchés et la régularisation uniforme de la dérive lipschitzienne. Le [lot 24i](README.md#lot-24i) construit la troncature spatiale et borne le résidu global à partir de l’erreur dans une boule et des termes de troncature dans sa couronne. Le [lot 24j](README.md#lot-24j) rend l’erreur de troncature arbitrairement petite pour toute famille rétrograde uniformément bornée à gradient borné, en préservant exactement son test terminal compact. Le [lot 24k](README.md#lot-24k) construit la candidate globale par espérance et vérifie sa valeur terminale, ses bornes spatiales et sa stabilité au lissage de la dérive. Le [lot 24l](README.md#lot-24l) construit une approximation spatiale de classe $C^2$ à valeur terminale exacte et borne le défaut de commutation du lissage avec une transition. Le [lot 24m](README.md#lot-24m) identifie la dérivée temporelle des transitions issues de tout point avec l’espérance du générateur du test, en norme uniforme sur chaque compact. Le [lot 24n](README.md#lot-24n) construit les tests rétrogrades à résidu arbitrairement petit et démontre l’invariance de Gibbs pour la solution adaptée sous indépendance et stationnarité explicites de la trajectoire vectorielle des accroissements futurs.
- Corollaire **16.3** — Convergence dans un sous-cas fortement convexe (p. 61). **Vérifié.** Contraction en distance de Wasserstein quadratique au taux $rm$ et unicité de la loi invariante de second moment fini. [Lot 25](README.md#lot-25) · [Énoncé Lean](TSTConvergence.lean).
- Proposition **16.4** — Bilan potentiel et convention de flux de moyenne (p. 62). **Vérifié.** Bilan d’Itô du potentiel, débits moyens non négatifs et identité A01 sur toute fenêtre de résolution intégrée strictement positive. À stationnarité, le ratio vaut un. [Lot 26](README.md#lot-26) · [Énoncés Lean](TSTPotentialBalance.lean).

**S17 · Tension distributionnelle et bilan de dissipation** (D + R + T, § 16.3, p. 62)

- Définition **16.5** — Écart d’une loi à une référence (p. 62). **Formalisée.** Divergence KL, finitude, cas d’égalité, transport et asymétrie. [Définition Lean](TST/RelativeDissipation.lean).
- Théorème **16.6** — Dissipation relative pour une référence fixe (p. 62). **Vérifié.** Pour une densité régulière du flot de Langevin, la dérivée de la divergence KL à Gibbs est l’opposé de la dissipation relative de Fisher. [Lot 27](README.md#lot-27) · [Énoncé Lean](TST/LangevinDensity.lean).
- Proposition **16.7** — Composition et borne d’événement (p. 63). **Vérifié.** Décomposition de la divergence KL en divergence marginale et moyenne des divergences conditionnelles, puis borne de Pinsker pour tout événement mesurable. [Lot 28](README.md#lot-28) · [Énoncés Lean](TST/RelativeComposition.lean).

**S18 · Paysages multi-puits et premier passage** (R + T, § 16.4, p. 63)

- Théorème **16.8** — Passage unidimensionnel avec frontière déclarée (p. 63). **Vérifié.** Pour une solution du problème de martingale avec réflexion en $a$ et absorption en $b$, le premier passage en $b$ est presque sûrement fini et intégrable. Sa moyenne est donnée par la double intégrale du manuscrit. [Lot 29](README.md#lot-29) · [Énoncé Lean](TST/FirstPassage.lean).

**S19 · Champ appris, intégrabilité et score matching** (R + T, § 16.5, p. 64)

- Proposition **16.9** — Existence d’un potentiel d’un champ (p. 64). **Vérifié.** Sur un ouvert simplement connexe, un champ $C^1$ est un gradient si et seulement si ses dérivées croisées sont égales partout. Unicité à une constante près et contre-exemple à l’intégrabilité de $e^{-H}$ sur $\mathbb R$. [Lot 30](README.md#lot-30) · [Énoncés Lean](TST/FieldPotential.lean) · [Invariance par homotopie](TST/PathIncrements.lean).
- Théorème **16.10** — Objectif de score matching en convention tensionnelle (p. 64). **Vérifié.** Pour $\tau=-\nabla\log p$, l’erreur quadratique moyenne divisée par deux égale l’objectif de score matching à une constante près lorsque le terme de bord s’annule. Cas gradient avec laplacien, indépendance de la constante de normalisation et caractérisation du cas d’égalité. [Lot 31](README.md#lot-31) · [Énoncés Lean](TST/ScoreMatching.lean).

### 17. Identifier une relation, une dynamique ou un effet causal (p. 65–68)

Préciser l’information d’observation, la loi d’échantillonnage et les hypothèses causales. Les modèles produisant la même loi jointe servent de témoins de non-identification.

**I09 · Niveaux d’information et équivalence observationnelle** (D + R, § 17.1, p. 65)

- Définition **17.1** — Statut d’une relation reconstruite (p. 65).
- Théorème **17.2** — Une loi jointe exacte peut ne pas identifier l’intervention (p. 65). **Vérifié.** Les deux modèles gaussiens ont la même loi observée de covariance définie positive. Fixer $X=x$ donne pour moyenne de $Y$ respectivement $x$ et $0$. Une borne d’erreur pour tout estimateur observationnel vaut à toute taille d’échantillon. [Lot 32](README.md#lot-32) · [Énoncés Lean](TST/CausalIdentification.lean).

**I10 · Estimation locale et données appariées** (T + R, § 17.2, p. 66)

- Théorème **17.3** — Erreur d’une moyenne conditionnelle par cellule fixe (p. 66). **Vérifié.** Pour une cellule fixée et des couples i.i.d. à réponse bornée, la loi conditionnelle se factorise à indicatrices de sélection fixées. Lean établit la borne de Hoeffding pour $n_B>0$ et, sur le même événement, la borne au point cible avec le biais $L_m h$. [Lot 33](README.md#lot-33) · [Énoncés Lean](TST/CellMean.lean).

**I11 · Prédictivité temporelle et dynamique identifiée** (D + R, § 17.3, p. 67)

- Proposition **17.4** — Covariance retardée en modèle linéaire discret (p. 67). **Vérifié.** Sous orthogonalité du résidu à l’état présent et pour une covariance définie positive, $C_1=A_d\Sigma$ et $A_d=C_1\Sigma^{-1}$. Lean établit aussi l’unicité du meilleur prédicteur linéaire à un pas pour l’erreur quadratique moyenne. [Lot 34](README.md#lot-34) · [Énoncés Lean](TST/DiscreteLag.lean).
- Définition **17.5** — Apport prédictif dirigé (p. 67).

**I12 · Effets d’action, ajustement et décision** (T + C, § 17.4, p. 67)

- Théorème **17.6** — Identification d’un effet sous ajustement déclaré (p. 67). **Vérifié.** Sous consistance, échangeabilité conditionnelle et positivité, la loi observée de $(Z,A,Y)$ identifie la loi de $Y(a)$. Pour des réponses potentielles intégrables, Lean établit la formule d’ajustement et l’effet moyen entre deux actions sur la population de contexte $P_Z$. [Lot 35](README.md#lot-35) · [Énoncés Lean](TST/CausalAdjustment.lean).
- Programme ouvert **17.7** — Utilité des relations reconstruites, prolongement de H9 (p. 68).

### 18. Exemples de relations et de régimes non gaussiens (p. 69–71)

Instancier les calculs de réponse conditionnelle, de causalité et de dissipation dans les modèles synthétiques du manuscrit.

**§ 18.1 · RAM et durée : une réponse conditionnelle locale**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 18.2 · Une dépendance non linéaire sans covariance linéaire**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 18.3 · Moyenne et mode ne répondent pas à la même question**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 18.4 · Normalisation conditionnelle qui ne peut être oubliée**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 18.5 · Même géométrie, action et causalité différentes**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 18.6 · Deux puits avec gradient lipschitzien**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 18.7 · Dissipation de la loi, pas de chaque observation**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

### 19. Réduction à mémoire et transfert des erreurs (p. 72–74)

Fixer l’histoire, l’horizon, le noyau de mémoire, la norme et la marge de garde. Les bornes portant sur un ratio exigent un dénominateur contrôlé.

**M01 · Résidu d’une mémoire tronquée** (R + T, § 19.1, p. 72)

- Théorème **19.1** — Borne du résidu sur une même histoire (p. 72). [Preuve Lean](TST/MemoryError.lean).
- Exemple **19.2** — Absence de décroissance (p. 73). [Preuve Lean](TST/MemoryError.lean).

**M02 · Du résidu de mémoire à l’erreur de trajectoire** (T, § 19.2, p. 73)

- Théorème **19.3** — Comparaison sur un horizon déclaré (p. 73). [Preuve Lean](TST/HistoryError.lean).

**M03 · Contraction et budgets d’erreur persistante** (T + R, § 19.3, p. 73)

- Théorème **19.4** — Comparaison dans une métrique constante (p. 73). [Preuve Lean](TST/ContractionError.lean).
- Corollaire **19.5** — Sous-classe dissipative (p. 74). [Preuve Lean](TST/ContractionError.lean).

**M04 · Transfert vers sorties, gardes et alpha** (R, § 19.4, p. 74)

- Proposition **19.6** — Marges de sortie et de garde (p. 74). [Preuve Lean](TST/ReductionError.lean).
- Proposition **19.7** — Sensibilité du ratio de flux intégré (p. 74). [Preuve Lean](TST/ReductionError.lean).

### 20. Viabilité, récupération et information disponible (p. 75–77)

Spécifier un système fini, les commandes admissibles et les successeurs. L’existence d’une commande précède la quantification universelle sur les successeurs.

**V01 · Noyau viable dans une classe finie** (D + T, § 20.1, p. 75)

- Théorème **20.1** — Horizon fini et point fixe (p. 75).
- Exemple **20.2** — Ordre de l’information (p. 75).

**V02 · Récupération vers une cible et réserve de temps** (D + T, § 20.2, p. 76)

- Théorème **20.3** — Atteinte puis maintien (p. 76).
- Exemple **20.4** — Même intensité, réserves différentes (p. 76).

**V03 · Information partielle et prédécesseur commun** (D + T, § 20.3, p. 76)

- Théorème **20.5** — Viabilité dans l’espace d’information (p. 76).

**V04 · Abstraction et sûreté entre observations** (T, § 20.4, p. 77)

- Théorème **20.6** — Transfert par relation de simulation (p. 77).

### 21. Expériences informatives et décisions sous incertitude (p. 78–82)

Déclarer la loi ou l’ensemble d’incertitude, le coût d’observation et l’information disponible à la décision. Les bornes adaptatives exigent une couverture simultanée.

**I13 · Gain d’information d’une expérience** (D + R, § 21.1, p. 78)

- Proposition **21.1** — Information attendue et ambiguïté (p. 78). **Vérifié.** Pour une expérience finie, la divergence KL moyenne entre loi a posteriori et loi initiale est égale à l’espérance de $\log(p(y\mid m)/p(y))$ et à la réduction moyenne d’entropie. Elle est non négative et s’annule exactement en cas d’indépendance. Lean traite aussi l’exemple binaire et deux expériences adaptatives successives. [Lot 36](README.md#lot-36) · [Énoncés Lean](TST/Experiment.lean).

**I14 · Équivalence décisionnelle et valeur d’observation** (D + R, § 21.2, p. 79)

- Théorème **21.2** — Valeur bayésienne d’une observation pure (p. 79). **Vérifié.** La valeur est comprise entre zéro et le gain procuré par la connaissance exacte du modèle. Une action optimale commune aux modèles du support suffit à l’annuler. Lean donne aussi le critère exact pour une expérience fixée. [Lot 37](README.md#lot-37) · [Énoncés Lean](TST/Decision.lean).
- Définition **21.3** — Deux niveaux d’équivalence (p. 79). **Formalisée.** Équivalence faible, équivalence en coûts et contre-exemple au remplacement d’un modèle par un autre de même optimum. [Lot 37](README.md#lot-37) · [Énoncés Lean](TST/Decision.lean).
- Proposition **21.4** — Quotient de décision terminale (p. 79). **Vérifié.** La loi des classes de coûts détermine tous les risques, la valeur et les actions optimales. Un complément établit la borne de regret de $2\varepsilon$. [Lot 37](README.md#lot-37) · [Énoncés Lean](TST/Decision.lean).

**I15 · Observer, attendre ou agir sous contraintes** (D + T, § 21.3, p. 80)

- Théorème **21.5** — Récurrence finie avec observations (p. 80). **Vérifié.** Sous concordance des supports et des possibilités déclarées, la récurrence donne le coût moyen minimal des politiques causales respectant les contrats et la contrainte terminale. Le minimum est atteint quand il est fini. [Lot 38](README.md#lot-38) · [Énoncés Lean](TST/Sequential.lean).
- Exemple **21.6** — L’attente consomme la possibilité d’agir (p. 80). **Formalisé.** Dans le réservoir sans compensation, attendre ou mesurer parfaitement expose au débordement dès que le niveau 3 est possible. Au niveau 2 connu, un seul pas est viable. [Lot 38](README.md#lot-38) · [Énoncés Lean](TST/Sequential.lean).

**I16 · Couverture simultanée et élimination adaptative** (T + R, § 21.4, p. 81)

- Théorème **21.7** — Une borne uniforme élémentaire (p. 81). **Vérifié.** Un même événement de probabilité au moins $1-\delta$ couvre toutes les options et tous les préfixes, y compris les tailles choisies adaptativement à un instant d’arrêt fini. [Lot 39](README.md#lot-39) · [Énoncés Lean](TST/Adaptive.lean).
- Corollaire **21.8** — Élimination sans perdre un minimum (p. 81). **Vérifié.** Sur cet événement, la règle de séparation stricte des intervalles préserve tous les minima initiaux à chaque tour, y compris les ex æquo. [Lot 39](README.md#lot-39) · [Énoncés Lean](TST/Adaptive.lean).

**I17 · Identification ensembliste et valeur robuste** (D + R, § 21.5, p. 81)

- Proposition **21.9** — Conservation de la vérité et décisions communes (p. 81). **Vérifié.** Chaque mise à jour conserve le vrai modèle si les réponses respectent ses enveloppes déclarées. Toute action commune reste alors sûre pour lui. [Lot 40](README.md#lot-40) · [Énoncés Lean](TST/RobustDecision.lean).
- Proposition **21.10** — Information pure et coût minimax (p. 82). **Vérifié.** Pour une expérience pure, le maximum des valeurs minimax après observation ne dépasse pas la valeur initiale. Lean caractérise aussi le gain strict pour des actions communes en nombre fini non nul. [Lot 40](README.md#lot-40) · [Énoncés Lean](TST/RobustDecision.lean).

### 22. Transport des lois et résolution distributionnelle (p. 83–86)

Déclarer la mobilité et le coût de déplacement. Traiter séparément le support fini, les densités régulières et le sous-cas gaussien du pas variationnel.

**S20 · Coût de transport et mobilité déclarée** (D + R, § 22.1, p. 83)

- Proposition **22.1** — Borne sur tout déplacement de particules (p. 83). **Vérifié.** Pour les trajectoires presque sûrement absolument continues, le coût de transport quadratique pondéré entre les lois extrêmes est majoré par la durée multipliée par l’énergie moyenne du déplacement. [Lot 41](README.md#lot-41) · [Énoncés Lean](TST/Transport.lean).
- Proposition **22.2** — Changement linéaire de coordonnées (p. 83). **Vérifié.** Le transport des deux lois par une matrice inversible $B$ conserve la distance si la matrice du coût devient $B^{-\top}GB^{-1}$. [Lot 41](README.md#lot-41) · [Énoncés Lean](TST/Transport.lean).

**S21 · Pas variationnel et budget de déplacement** (T + R, § 22.2, p. 84)

- Proposition **22.3** — Dissipation dès que le minimum existe (p. 84). **Vérifié.** À pas constant, la divergence KL finale et la somme des coûts de déplacement pondérés sont ensemble bornées par la divergence initiale. [Preuve Lean](TST/JKO.lean). [Lot 42](README.md#lot-42).
- Théorème **22.4** — Existence et unicité sur un support fini fixé (p. 84). **Vérifié.** Pour une référence strictement positive et un pas positif, le minimiseur sur le simplexe existe et la loi obtenue est unique. [Simplexe](TST/FiniteJKO.lean) · [Identification avec les mesures](TST/AtomicJKO.lean). [Lot 42](README.md#lot-42).

**S22 · Géométrie de continuité et dissipation relative** (R + T, § 22.3, p. 84)

- Proposition **22.5** — Variation de KL par le courant (p. 84). **Vérifié.** Sous les hypothèses de régularité et d’intégrabilité, l’équation de continuité donne la dérivée de KL. Pour une mobilité constante symétrique définie positive et une information de Fisher finie, le champ optimal est unique $q$-presque partout. [Preuve Lean](TST/CurrentVariation.lean) · [Lot 43](README.md#lot-43).

**S23 · Résolution gaussienne explicite et limite temporelle** (R + T, § 22.4, p. 85)

- Théorème **22.6** — Pas JKO exact vers une référence gaussienne (p. 85). **Vérifié.** En dimension un, la gaussienne explicite est l’unique minimiseur parmi toutes les lois de second moment fini. L’écart d’objectif majore la divergence KL à cette gaussienne. [Preuve Lean](TST/GaussianJKO.lean) · [Lot 44](README.md#lot-44).
- Corollaire **22.7** — Convergence sur tout horizon fixé (p. 86). **Vérifié.** Pour le schéma gaussien de 22.6, les interpolations affines de la moyenne et de l’écart-type convergent uniformément. Les bornes d’erreur sur ces deux paramètres et sur la variance sont proportionnelles au pas et indépendantes de l’horizon. [Preuve Lean](TST/GaussianJKOLimit.lean) · [Lot 45](README.md#lot-45).

### 23. Géométrie des régimes et information conservée (p. 87–89)

Fixer le modèle paramétrique et le canal d’observation. Les résultats différentiels exigent régularité et intégrabilité. Vérifier les restrictions sur le pas de descente.

**S24 · Fisher paramétrique et expansion locale de KL** (T + R, § 23.1, p. 87)

- Théorème **23.1** — Identités et métrique locale (p. 87). **Vérifié.** Sur un alphabet fini, pour une famille strictement positive de classe $C^3$, le score est centré et la matrice de Fisher est l’opposé de la Hessienne moyenne du logarithme des probabilités. Lean vérifie que la matrice est positive au sens large, caractérise son noyau et démontre le développement local de KL avec reste cubique. [Preuve Lean](TST/ParametricFisher.lean) · [Lot 46](README.md#lot-46).

**S25 · Gradient naturel, invariance et discrétisation** (R + T, § 23.2, p. 88)

- Théorème **23.2** — Descente et changement de paramètres (p. 88). **Vérifié.** Pour une Fisher définie positive, le flot de gradient naturel fait décroître l’objectif au sens large. Lean vérifie la transformation du score, de la métrique et du champ sous un changement de paramètres de jacobienne inversible. [Preuve Lean](TST/NaturalGradient.lean) · [Lot 47](README.md#lot-47).
- Proposition **23.3** — Condition de descente pour un pas explicite (p. 88). **Vérifié.** Si le gradient est $\beta$-lipschitzien sur le segment, Lean borne la variation d’objectif. Pour $G\succeq m\mathrm{Id}$, $m,\beta>0$ et un gradient non nul, $0<h<2m/\beta$ garantit une baisse stricte. [Preuve Lean](TST/NaturalGradient.lean) · [Lot 47](README.md#lot-47).

**S26 · Géométries distinctes et paramètres redondants** (R, § 23.3, p. 88)

- Proposition **23.4** — Deux métriques sur les mêmes régimes (p. 88). **Vérifié.** Pour la famille gaussienne de la droite, Lean calcule les métriques de Fisher et de Wasserstein en coordonnées de moyenne et de logarithme de l’écart-type, et démontre qu’elles ne sont proportionnelles en aucun point. [Preuve Lean](TST/GaussianMetrics.lean) · [Lot 48](README.md#lot-48).
- Exemple **23.5** — Redondance et objectif qui ne descend pas au quotient (p. 89). **Formalisé.** La loi $\mathcal N(a+b,1)$ détermine $(a+b)^2/2$ mais ne détermine pas $a$. Lean caractérise le noyau de Fisher et les objectifs qui se factorisent par la loi. [Preuve Lean](TST/GaussianMetrics.lean) · [Lot 48](README.md#lot-48).

**S27 · Information perdue par observation ou agrégation** (T + R, § 23.4, p. 89)

- Théorème **23.6** — Contraction de Fisher par un canal fixe (p. 89). **Vérifié.** La perte de Fisher est la covariance conditionnelle moyenne du score complet. Elle est nulle exactement lorsque la sortie détermine ce score presque sûrement. [Preuve Lean](TST/FisherChannel.lean) · [Lot 49](README.md#lot-49).

### 24. Exemples de réduction, récupération et apprentissage (p. 90–92)

Utiliser les données exactes des exemples pour comparer les récurrences, les bornes ou les critères de décision à leur résultat calculé.

**§ 24.1 · Mémoire choisie selon une tolérance**

- **Formalisé.** Le seuil de la borne uniforme est $(\log 80)/2$. Le calcul de contraction justifie la marge de 0,03 et montre pourquoi 0,01 ne suffit pas à garantir la garde. [Preuve Lean](TST/MemoryExample.lean) · [Lot 50](README.md#lot-50).

**§ 24.2 · Noyau sûr et récupération ne coïncident pas**

- **Formalisé.** Le noyau sûr et les ensembles de récupération se stabilisent dès le deuxième pas. L’état 5 reste sûr sans plan de récupération vers 0. [Preuve Lean](TST/FiniteExamples.lean) · [Lot 50](README.md#lot-50).

**§ 24.3 · Information abondante, utilité nulle**

- **Formalisé.** Les deux observations apportent chacune $\log 2$ nats. Seule la révélation de $Z$ abaisse le coût de prédiction de $Z$. [Preuve Lean](TST/FiniteExamples.lean) · [Lot 50](README.md#lot-50).

**§ 24.4 · L’arrêt ne révèle pas un résultat non observé**

- **Formalisé.** Les rayons sont encadrés à 10 et 1 000 observations. Sur l’événement de couverture, les intervalles à 1 000 observations permettent d’éliminer la deuxième option. [Preuve Lean](TST/AdaptiveExample.lean) · [Lot 50](README.md#lot-50).

**§ 24.5 · Un pas de transport entièrement calculable**

- **Formalisé.** Lean vérifie le minimiseur JKO, la baisse stricte de KL, le couplage optimal le long de l’interpolation et la différence avec le flot continu. [Preuve Lean](TST/TransportExample.lean) · [Lot 50](README.md#lot-50).

**§ 24.6 · L’information peut survivre à une agrégation**

- **Formalisé.** La somme de deux essais de Bernoulli indépendants conserve la Fisher $2/[\theta(1-\theta)]$ du paramètre commun. La somme seule ne permet pas de vérifier la garde $X_1=0$. [Preuve Lean](TST/FisherChannel.lean) · [Lot 49](README.md#lot-49).

### 25. Équivalence relative aux primitives observées (p. 93–95)

Fixer le contrat et les primitives observées avant toute comparaison. La composition des budgets d’erreur et le choix de Pareto ont des hypothèses distinctes.

**Z01 · Observation contractuelle et quatre relations distinctes** (D + R, § 25.1, p. 93)

- Définition **25.1** — Signature comportementale (p. 93). **Formalisée** pour les trajectoires déterministes par excitation et par canal. [Définition Lean](TST/ContractSignature.lean).
- Proposition **25.2** — Équivalence et raffinement (p. 93). **Vérifié.** Toute projection fixe des signatures préserve leur égalité. [Preuve Lean](TST/ContractSignature.lean) · [Lot 51](README.md#lot-51).

**Z02 · Proximité, budgets et absence de transitivité à seuil fixe** (D + R, § 25.2, p. 94)

- Proposition **25.3** — Composition des erreurs (p. 94). **Vérifié.** Les budgets s’additionnent canal par canal. Trois réponses constantes montrent l’échec de la transitivité à seuil fixe strictement positif. [Preuve Lean](TST/ContractSignature.lean) · [Lot 51](README.md#lot-51).

**Z03 · Ce que l’interface doit conserver des primitives** (R + T, § 25.3, p. 94)

- Proposition **25.4** — Transport des comptes et des indicateurs (p. 94). **Vérifié.** Le stock initial et les volumes cumulés déterminent les stocks et les trois statuts du ratio. À capacités communes, les charges, expositions et gardes déclarées sont préservées. [Preuve Lean](TST/ContractAccounts.lean) · [Lot 51](README.md#lot-51).

**Z04 · Familles d’architectures et choix de conception** (D + R, § 25.4, p. 95)

- Complément — **Formalisé.** Signatures suffisantes et complètes, atteinte du minimum sur un compact non vide pour un coût continu, et optimalité de Pareto sous stricte monotonie du coût par rapport aux critères. [Preuve Lean](TST/ContractSignature.lean) · [Lot 51](README.md#lot-51).

### 26. Signatures suffisantes et réalisations minimales (p. 96–98)

Distinguer quotient déterministe fini, réalisation linéaire à état initial nul et réponse statique quadratique après relaxation.

**Z05 · Réalisation effective commune et projections exactes** (T, § 26.1, p. 96)

- Théorème **26.1** — Deux architectures, une évolution projetée (p. 96). **Vérifié.** L’unicité de la dynamique réduite et la factorisation des sorties donnent des signatures identiques. Pour les exécutions à nombre fini de sauts, Lean vérifie aussi l’égalité des dates et des événements sous les conditions de projection des gardes et des réinitialisations. [Preuve Lean](TST/CommonProjection.lean) · [Lot 52](README.md#lot-52).

**Z06 · Signature minimale d’un ST déterministe fini** (T, § 26.2, p. 96)

- Théorème **26.2** — Quotient minimal relatif aux observations (p. 97). **Vérifié.** Le raffinement se stabilise en au plus $|X|-|P_0|$ étapes strictes. Le quotient accessible est minimal et unique à isomorphisme près. Lean caractérise l’équivalence de deux machines par l’isomorphisme de leurs quotients initialisés. [Preuve Lean](TST/MinimalMachine.lean) · [Lot 52](README.md#lot-52).

**Z07 · Critère fini d’équivalence linéaire dynamique** (T, § 26.3, p. 97)

- Théorème **26.3** — Signature de Markov finie (p. 97). **Vérifié.** À état initial nul, l’égalité du terme direct et des $n_A+n_B$ premiers paramètres de Markov équivaut à l’égalité des sorties pour toute suite d’entrées. [Preuve Lean](TST/MarkovSignature.lean) · [Lot 53](README.md#lot-53).

**Z08 · Dimension minimale et mémoire observable** (T, § 26.4, p. 97)

- Théorème **26.4** — Ordre minimal dans la classe linéaire (p. 98). **Vérifié.** Le rang de la matrice de Hankel en blocs donne la dimension minimale. Lean construit une réalisation de cet ordre et prouve l’unicité à changement de coordonnées inversible près. [Preuve Lean](TST/HankelRealization.lean) · [Lot 53](README.md#lot-53).

**Z09 · Raideur effective : équivalence statique seulement** (R + T, § 26.5, p. 98)

- Complément — **Formalisé.** Lean caractérise l’égalité des réponses statiques par celle des compléments de Schur et vérifie l’indépendance de l’ordre des éliminations. À raideur unitaire, deux amortissements donnent des temps de réponse de 1 et 10 pour une même énergie totale dissipée sous un échelon de force unitaire. [Preuve statique](TST/EffectiveStiffness.lean) · [Exemple dynamique](TST/DampedResponse.lean) · [Lot 54](README.md#lot-54).

### 27. Substitution et garanties du système parent (p. 99–100)

Déclarer les ports, la boucle et les contraintes partagées. Le transfert des horizons robustes dépend du sens des relations sur commandes et successeurs.

**Z10 · Substitution exacte sous interface complète** (T, § 27.1, p. 99)

- Théorème **27.1** — Remplacement dans une boucle bien posée (p. 99). **Vérifié.** L’égalité des réponses sur l’enveloppe et l’unicité de la solution préservent les observations du parent. [Preuve Lean](TST/ParentSubstitution.lean) · [Lot 55](README.md#lot-55).

**Z11 · Amplification des erreurs par les interactions** (T, § 27.2, p. 99)

- Théorème **27.2** — Budget composé par résolvante positive (p. 99). **Vérifié.** Sous $\rho(M)<1$ avec gains non négatifs, Lean déduit des estimations locales la borne sur les écarts et la marge suffisante pour la garde parentale. [Preuve Lean](TST/ParentSubstitution.lean) · [Lot 55](README.md#lot-55).

**Z12 · Préserver les possibilités de résolution robuste** (T, § 27.3, p. 100)

- Théorème **27.3** — Transfert des horizons gagnants (p. 100). **Vérifié.** Les relations alternées dans les deux sens préservent les horizons, les rangs de récupération et l’appartenance au noyau viable. [Preuve Lean](TST/WinningTransfer.lean) · [Lot 55](README.md#lot-55).

**Z13 · Obstructions à une composition trop pauvre** (R, § 27.4, p. 100)

- Complément — **Formalisé.** Couplages opposés à marginales identiques, capacité partagée et dépassement transitoire malgré des ratios moyens et globaux identiques. [Preuve Lean](TST/InterfaceExamples.lean) · [Lot 55](README.md#lot-55).

### 28. Coupes, canaux et réalisations capacitaires (p. 101–104)

Les formules de coupe supposent des volumes divisibles, des ressources déclarées et un graphe d’affinités. Traiter les coupes de capacité nulle et l’infaisabilité.

**Z14 · ST à résolution fractionnable et signature de coupe** (D + R, § 28.1, p. 101)

- Complément — **Formalisé.** La capacité de coupe est nulle sur l’ensemble vide, croissante par inclusion et sous-modulaire. [Preuve Lean](TST/CutCapacity.lean) · [Lot 56](README.md#lot-56).

**Z15 · Loi exacte de surcharge minimale par les coupes** (T, § 28.2, p. 102)

- Théorème **28.1** — Faisabilité et pic de charge réalisable (p. 102). **Vérifié.** Les inégalités de coupe caractérisent la faisabilité. Le maximum des ratios donne le pic minimal atteint quand il est fini. Une coupe de capacité nulle à demande positive donne un pic infini. [Faisabilité](TST/CutCapacity.lean) · [Pic optimal](TST/CutPeak.lean) · [Lot 56](README.md#lot-56).

**Z16 · Équivalence exacte des possibilités de résolution** (T, § 28.3, p. 102)

- Théorème **28.2** — Signature complète relativement aux demandes (p. 102). **Vérifié.** Chaque capacité de coupe est le maximum de la demande réalisable sur cette coupe. L’égalité des ensembles réalisables équivaut à celle des signatures et préserve le pic optimal. [Signature](TST/CutCapacity.lean) · [Conservation du pic](TST/CutPeak.lean) · [Lot 56](README.md#lot-56).

**Z17 · Réalisation canonique des profils de canaux et composition** (T, § 28.4, p. 103)

- Théorème **28.3** — Un représentant minimal dans la classe capacitaire (p. 103). **Vérifié.** Les coupes déterminent les poids par inversion. Une ressource par profil positif suffit et toute réalisation minimale lui correspond par une bijection préservant profils et capacités. La borne de $2^m-1$ profils est atteignable. [Preuve Lean](TST/CutProfiles.lean) · [Lot 57](README.md#lot-57).
- Corollaire **28.4** — Composition parallèle indépendante (p. 103). **Vérifié.** Les capacités de coupe et les poids par profil s’additionnent. Le regroupement commute avec la composition de groupes indépendants à partage libre des volumes. [Preuve Lean](TST/CutProfiles.lean) · [Lot 57](README.md#lot-57).

**Z18 · Temps de récupération et obstruction collective** (T, § 28.5, p. 104)

- Théorème **28.5** — Récupération minimale gouvernée par les coupes (p. 104). **Vérifié.** Sous marge stricte sur chaque coupe non vide, le maximum des rapports stock sur marge est le temps minimal de vidage. Deux routages fixes suffisent pour vider puis maintenir les stocks à zéro. Un contre-exemple montre que le seul rapport α ne détermine pas ce temps. [Preuve Lean](TST/CutRecovery.lean) · [Lot 58](README.md#lot-58).

### 29. Transformation imposée et contraintes d’architecture (p. 105–107)

Fixer les métriques et les normes des opérateurs. Les résultats de factorisation et d’approximation portent sur des chaînes linéaires sous bornes de largeur et de gain.

**Z19 · Métriques déclarées et redistribution des gains** (D + R, § 29.1, p. 105)

- Proposition **29.1** — Une reparamétrisation ne crée pas un gain physique (p. 105). **Vérifié.** Le transport simultané des métriques et de la couche préserve le gain induit. Le cas scalaire montre que les gains apparents peuvent varier arbitrairement si les métriques sont ignorées. [Preuve Lean](TST/LayerGain.lean) · [Lot 59](README.md#lot-59).

**Z20 · Bornes de coupe dimensionnelle et de gain** (R + T, § 29.2, p. 105)

- Théorème **29.2** — Transformation linéaire à travers des couches (p. 105). **Vérifié.** Le rang est borné par chaque largeur, le gain par le produit des gains locaux. Lean en déduit une profondeur minimale et vérifie les bornes sur le Jacobien le long des activations. [Preuve Lean](TST/LayerGain.lean) · [Lot 59](README.md#lot-59).

**Z21 · Réalisation linéaire équilibrée sous capacités locales** (T, § 29.3, p. 106)

- Théorème **29.3** — Conditions nécessaires et suffisantes dans la chaîne libre (p. 106). **Vérifié.** Les bornes de rang et de gain suffisent à construire la chaîne par injections isométriques successives. La réalisation équilibrée atteint les normes locales annoncées. [Preuve Lean](TST/LayerFactorization.lean) · [Lot 60](README.md#lot-60).
- Corollaire **29.4** — Pic minimal à profondeur fixée (p. 106). **Vérifié.** Le minimum est atteint et vaut la racine d’ordre $L$ du gain externe. Lean traite aussi les capacités inégales, l’équilibre nécessaire des gains optimaux et la limite en profondeur pour un gain externe positif. [Preuve Lean](TST/LayerFactorization.lean) · [Lot 60](README.md#lot-60).

**Z22 · Compromis exact entre largeur, gain et erreur externe** (T, § 29.4, p. 107)

- Théorème **29.5** — Distance optimale à une architecture linéaire contrainte (p. 107). **Vérifié.** La troncature des directions singulières et le plafonnement des gains atteignent le maximum des deux bornes d’erreur. Lean vérifie le critère de tolérance et l’erreur uniforme optimale sur une boule fermée. [Preuve Lean](TST/LayerApproximation.lean) · [Lot 61](README.md#lot-61).

**Z23 · Quand les gains contrôlent une tension potentielle** (R + T, § 29.5, p. 107)

- Proposition **29.6** — Erreur sur la tension ramenée (p. 107). **Vérifié.** La preuve relie la tension au Jacobien adjoint et borne son erreur pour un gradient terminal lipschitzien. Elle couvre un cas d’égalité, le contre-exemple sinusoïdal et l’application à la chaîne optimale du théorème 29.5. [Preuve Lean](TST/LayerTension.lean) · [Lot 62](README.md#lot-62).

### 30. Exemples architecturaux et recherche structurelle (p. 108–110)

Les quatre exemples synthétiques du manuscrit sont vérifiés dans Lean. Ils complètent le décompte des résultats numérotés sans le modifier.

**§ 30.1 · Deux topologies, la même signature de résolution**

- Exemple **vérifié.** Les architectures à trois et six ressources ont la signature (5, 6, 9). Les deux routages de (4, 5) atteignent le pic minimal de 1. [Preuve Lean](TST/CapacityExamples.lean) · [Lot 63](README.md#lot-63).

**§ 30.2 · Une surtension collective invisible dans les marges isolées**

- Exemple **vérifié.** Une charge agrégée de 60 % peut imposer un pic de 120 %. Même à capacités individuelles et totale identiques, une coupe intermédiaire peut distinguer les demandes réalisables. [Preuve Lean](TST/CapacityExamples.lean) · [Lot 63](README.md#lot-63).

**§ 30.3 · Même alpha de vidage, récupération différente**

- Exemple **vérifié.** Sans arrivée, les deux architectures ont α nul et des temps minimaux de 3 et 6. Avec 0,2 unité entrante par type et par unité de temps, ces minima valent 3,75 et 10. [Preuve Lean](TST/CapacityExamples.lean) · [Lot 63](README.md#lot-63).

**§ 30.4 · Largeur, profondeur et approximation d’une même transformation**

- Exemple **vérifié.** Pour la cible $\operatorname{diag}(256,4,1/10)$ et un gain local maximal de 2, la largeur 3 et la profondeur 8 atteignent simultanément les seuils exacts. Les trois autres erreurs optimales valent 1/10, 128 et 4. [Preuve Lean](TST/DiagonalExample.lean) · [Lot 63](README.md#lot-63).

**Z24 · Ce qui est établi, ce qui pourrait devenir fondamental** (R + C, § 30.5, p. 109)

- Complément — La [synthèse du lot 63](README.md#lot-63) relie les chapitres 25 à 29 à leurs hypothèses. Les trois extensions restent des programmes ouverts.

**§ 30.6 · Programmes ciblés à partir des primitives**

- Programme ouvert **30.1** — Signatures avec états d’interaction (p. 109).
- Programme ouvert **30.2** — Contraintes locales et possibilités de résolution (p. 110).
- Programme ouvert **30.3** — Représentations non linéaires et métriques de capacité (p. 110).

### 31. Mise à l’échelle et covariance tensionnelle (p. 111–113)

Fixer la dilatation des états, des entrées et du temps. Vérifier la covariance des champs et, le cas échéant, des gardes et des resets.

**Q01 · Expérience d’échelle et observables normalisées** (D, § 31.1, p. 111)

- Complément — **Formalisé.** Les poids diagonaux et l’horloge se composent pour les échelles positives. États, entrées et observations ont leurs propres transformations. [Preuve Lean](TST/ScaleCovariance.lean) · [Lot 64](README.md#lot-64).

**Q02 · Covariance exacte avec dilatation du temps** (T, § 31.2, p. 111)

- Théorème **31.1** — Critère constitutif de covariance (p. 111). **Vérifié.** Le champ transporte les segments sous changement d’horloge. L’unicité identifie la solution. La réciproque utilise l’existence locale pour chaque couple admissible à entrée constante. [Preuve Lean](TST/ScaleCovariance.lean) · [Lot 64](README.md#lot-64).

**Q03 · Transport des stocks, d’alpha, de l’exposition et de la raideur** (R, § 31.3, p. 112)

- Proposition **31.2** — Comptes homologues (p. 112). **Vérifié.** Lean transporte les deux intégrales et les sauts appariés, conserve les trois statuts du ratio et calcule la variation des indicateurs si la capacité suit une autre échelle. [Preuve Lean](TST/ScaleCovariance.lean) · [Lot 64](README.md#lot-64).
- Proposition **31.3** — Effort et raideur sous dilatation linéaire (p. 112). **Vérifié.** Une double application de la règle de chaîne donne le gradient et sa dérivée sous une équivalence linéaire continue. [Preuve Lean](TST/ScaleCovariance.lean) · [Lot 64](README.md#lot-64).

**Q04 · Temps d’événement, spectre et résonance homologues** (R, § 31.4, p. 112)

- Proposition **31.4** — Transport des gardes et des temps (p. 112). **Vérifié.** Lean vérifie l’admissibilité, le premier temps d’atteinte éventuellement infini et la trace des exécutions hybrides finies sous les hypothèses de transport. [Preuve Lean](TST/ScaleCovariance.lean) · [Lot 64](README.md#lot-64).
- Complément — **Vérifié.** Le spectre et les fréquences maximisant le gain changent d’échelle avec l’horloge. Le transfert normalisé conserve son amplitude aux fréquences homologues. [Preuve Lean](TST/ScaleResponse.lean) · [Lot 64](README.md#lot-64).

### 32. Marges critiques et récupération à grande charge (p. 114–116)

Utiliser le modèle fractionnable à capacité fixée. Pour la divergence, déterminer si une coupe critique porte un stock strictement positif.

**Q05 · Marge critique et coupes qui saturent les premières** (R, § 32.1, p. 114)

- Théorème **32.1** — Excitation uniforme à ressources fixes (p. 114). **Vérifié.** Lean caractérise le maximum admissible par le minimum des rapports capacité/demande et l’inverse du pic. Les coupes actives sont inchangées à échelle positive. [Preuve Lean](TST/CriticalMargin.lean) · [Lot 65](README.md#lot-65).

**Q06 · Marge compatible avec une échéance de récupération** (R, § 32.2, p. 114)

- Théorème **32.2** — Échéance T̄ > 0 (p. 114). **Vérifié.** Le bilan intégré et un service à deux régimes donnent le critère exact, y compris à marge nulle. Lean détermine les échelles admissibles et traite les arrivées nulles. [Preuve Lean](TST/CriticalMargin.lean) · [Lot 65](README.md#lot-65).

**Q07 · Divergence critique : condition et coefficient exacts** (R, § 32.3, p. 115)

- Théorème **32.3** — Pôle critique et cas sans divergence (p. 115). **Vérifié.** Une coupe critique chargée impose un pôle exact à gauche et interdit toute récupération finie au seuil. Sinon, le temps limite est fini, optimal et atteint. [Preuve Lean](TST/CriticalRecovery.lean) · [Lot 65](README.md#lot-65).

**Q08 · Ralentissement, sensibilité et marge robuste** (R, § 32.4, p. 116)

- Proposition **32.4** — Régularité avant le seuil (p. 116). **Vérifié.** Lean vérifie la continuité, la monotonie, la convexité, les dérivées unilatérales et la dérivée en coordonnées logarithmiques sur une branche active. [Preuve Lean](TST/RecoverySensitivity.lean) · [Lot 65](README.md#lot-65).
- Proposition **32.5** — Certificat conservateur sous bornes (p. 116). **Vérifié.** La combinaison des capacités minimales et des arrivées maximales donne la borne optimale lorsqu’elle est admissible et que ses marges sont strictement positives. [Preuve Lean](TST/RecoverySensitivity.lean) · [Lot 65](README.md#lot-65).

### 33. Réplication et préservation des possibilités de résolution (p. 117–118)

Déclarer l’indépendance des ressources et le partage du travail pour la réplication. Pour les fluctuations, rendre explicites les covariances entre sources.

**Q09 · Scalabilité homologue par réplication indépendante** (R, § 33.1, p. 117)

- Théorème **33.1** — Réplication entière et partage libre (p. 117). **Vérifié.** Les copies multiplient les capacités de coupe et les demandes réalisables par $n$. Avec les arrivées répliquées, le temps minimal est inchangé à stock répliqué et divisé par $n$ à stock total fixe. Lean vérifie aussi le pic, les indicateurs de vidage et un cas de surcharge par mauvais routage. [Preuve Lean](TST/ResourceReplication.lean) · [Lot 66](README.md#lot-66).

**Q10 · Superposition de sources : fluctuations non homologues** (R, § 33.2, p. 118)

- Proposition **33.2** — Variance de l’agrégation (p. 118). **Vérifié.** La décomposition exacte fait intervenir toutes les covariances par paires. Lean traite les sources indépendantes ou synchronisées et la borne de Bienaymé–Tchebychev sur une fenêtre. [Preuve Lean](TST/SourceAggregation.lean) · [Lot 66](README.md#lot-66).

**Q11 · Équivalence et commutation avec la réplication** (R, § 33.3, p. 118)

- Corollaire **33.3** — Une équivalence complète ne se perd pas par homothétie (p. 118). **Vérifié.** La réplication préserve les signatures égales et commute avec le regroupement des profils. Lean vérifie aussi le transport des réponses et un exemple où un essai commun ne distingue pas deux capacités différentes. [Preuve Lean](TST/ResourceReplication.lean) · [Lot 66](README.md#lot-66).

### 34. Exposants hétérogènes et transitions de goulot (p. 119–121)

Fixer un graphe fini et des lois de puissance exactes à coefficients positifs. Traiter les égalités entre coupes actives et les dérivées unilatérales.

**Q12 · Charge minimale et élasticités par coupe** (R, § 34.1, p. 119)

- Complément — **Vérifié.** Lean calcule la différence des moyennes pondérées d’exposants et l’élasticité du pic à coupe active unique. Aux égalités, les élasticités à gauche et à droite sont les deux extrêmes parmi les coupes actives. [Preuve Lean](TST/PowerBottlenecks.lean) · [Dérivées unilatérales](TST/PowerBoundary.lean) · [Lot 67](README.md#lot-67).

**Q13 · Exposant collectif dominant et frontière asymptotique** (R, § 34.2, p. 119)

- Théorème **34.1** — Loi d’échelle dominante (p. 119). **Vérifié.** Lean calcule l’exposant collectif et le coefficient dominant, vérifie l’équivalent du pic et les régimes de faisabilité. Les [deux exemples à la frontière](TST/PowerBoundary.lean) ont la même limite et des faisabilités opposées. [Preuve Lean](TST/DominantScale.lean) · [Lot 67](README.md#lot-67).

**Q14 · Nombre fini de changements de goulot** (R, § 34.3, p. 120)

- Lemme **34.2** — Zéros d’une somme de puissances (p. 120). **Vérifié.** Le théorème de Rolle et une récurrence donnent au plus $L-1$ zéros positifs pour $L$ termes à coefficients non nuls et exposants distincts. [Preuve Lean](TST/PowerZeros.lean) · [Lot 67](README.md#lot-67).
- Théorème **34.3** — Régimes de coupe en nombre fini (p. 120). **Vérifié.** En dehors d’un ensemble fini de croisements, toutes les comparaisons entre coupes restent constantes sur chaque intervalle. Les égalités permanentes sont conservées. [Preuve Lean](TST/PowerRegimes.lean) · [Lot 67](README.md#lot-67).

**Q15 · Sensibilité aux ressources et amélioration de tous les goulots** (R, § 34.4, p. 120)

- Proposition **34.4** — Dérivée directionnelle du pic optimal (p. 121). **Vérifié.** La dérivée à droite est le maximum des dérivées des coupes actives. Pour une demande non négative et non nulle, la diminution au premier ordre équivaut à un gain de capacité strict sur chacune de ces coupes. [Preuve Lean](TST/PeakSensitivity.lean) · [Lot 67](README.md#lot-67).

### 35. Interactions et défaut de composition d’échelle (p. 122–125)

Rendre explicites l’interface de composition, les capacités partagées et les délais de lien. Pour la récupération, conserver la réserve après prise en compte du défaut.

**Q16 · Composition covariante sous interface compatible** (T, § 35.1, p. 122)

- Théorème **35.1** — Fermeture de la covariance par composition (p. 122). **Vérifié.** Produit fini à horloge commune, solution de ports unique sur le domaine compatible et traces hybrides finies sous unicité des réponses. [Preuve Lean](TST/ScaleComposition.lean) · [Lot 68](README.md#lot-68).

**Q17 · Défaut dynamique normalisé et budget de trajectoire** (R, § 35.2, p. 123)

- Proposition **35.2** — Stabilité de la covariance approchée (p. 123). **Vérifié.** Bornes de Grönwall et de contraction sur les trajectoires normalisées, avec transfert de la marge de garde. [Preuve Lean](TST/DynamicDefect.lean) · [Lot 68](README.md#lot-68).

**Q18 · Distorsion capacitaire exacte et amplification près du seuil** (R, § 35.3, p. 123)

- Théorème **35.3** — Certificat multiplicatif sharp par les signatures (p. 123). **Vérifié.** Une demande atteint la distorsion maximale. Inclusion des ensembles réalisables et distance logarithmique sur les signatures positives. [Preuve Lean](TST/CutDistortion.lean) · [Lot 68](README.md#lot-68).
- Corollaire **35.4** — Défaut de capacité versus réserve de récupération (p. 124). **Vérifié.** Stabilité et borne optimale du temps de récupération quand la perte relative reste strictement inférieure à la réserve. [Preuve Lean](TST/CapacityReserve.lean) · [Lot 68](README.md#lot-68).

**Q19 · Ressource d’interaction partagée et plafond de réplication** (R, § 35.4, p. 124)

- Proposition **35.5** — Goulot partagé après réplication (p. 124). **Vérifié.** Pic minimal et plafond exact de réplication en partage fluide simultané. [Preuve Lean](TST/SharedBottleneck.lean) · [Lot 68](README.md#lot-68).

**Q20 · Délais et stocks d’interaction : condition de similitude** (R, § 35.5, p. 125)

- Proposition **35.6** — Transport exact d’un retard (p. 125). **Vérifié.** La loi sur le retard est nécessaire pour un gain non nul. Le critère complet inclut le cas du gain nul, qui rend tout retard indiscernable. [Preuve Lean](TST/LinkDelay.lean) · [Lot 68](README.md#lot-68).

### 36. Expériences d’échelle, réfutations et programme (p. 126–128)

Instancier les coupes, les répliques et les changements de goulot dans les exemples d’échelle.

**Q21 · Exemples calculables et contre-épreuves** (R, § 36.1, p. 126)

- Cas à vérifier — Une marge de débit qui ne garantit pas une échéance.
- Cas à vérifier — Réplication et ressource commune.
- Cas à vérifier — Transition de goulot sans changement de topologie.
- Cas à vérifier — Petite perte statique, grande pénalité dynamique.
- Cas à vérifier — Temps, potentiel et interaction.

**Q22 · Bilan scientifique et extensions encore ouvertes** (R + C, § 36.2, p. 127)

- Complément — Rattacher la synthèse aux résultats des chapitres 31 à 35. Les trois extensions sont suivies comme programmes.
- Programme ouvert **36.1** — Signature dynamique avec interaction (p. 127).
- Programme ouvert **36.2** — Reconfiguration minimale sous budget (p. 128).
- Programme ouvert **36.3** — Lois identifiées et garanties transférables (p. 128).

### 37. Tensions typées et interprétation relative (p. 129–131)

Fixer l’observable et les commandes disponibles sur chaque fibre. Pour l’enveloppe abstraite, prendre les commandes communes et couvrir tous les successeurs concrets.

**T01 · Tension typée et réalisation d’une observation** (D, § 37.1, p. 129)

- Définition **37.1** — Tension typée (p. 129).

**T02 · Sémantique du système et déficit fonctionnel** (D + R, § 37.2, p. 130)

- Définition **37.2** — Interprétation relative (p. 130).
- Exemple **37.3** — Proximité sans possibilité de résolution (p. 130).

**T03 · Fermeture exacte et abstraction ensembliste** (T, § 37.3, p. 130)

- Complément — Formaliser aussi le contre-exemple de parité avec les états 2 et 4, la division entière par deux et les observations successives 1 et 0.
- Proposition **37.4** — Critère de fermeture déterministe (p. 130).
- Proposition **37.5** — Enveloppe sûre sans fermeture (p. 130).

**T04 · Transport d’un potentiel et limite de la raideur** (R, § 37.4, p. 131)

- Proposition **37.6** — Règle de chaîne de second ordre (p. 131). [Preuve Lean](TST/Effort.lean).

**T05 · Extension conservatrice et domaine des primitives** (D + R, § 37.5, p. 131)

- Proposition **37.7** — Conservation par enrichissement descriptif (p. 131).

### 38. Continuations et transferts de résolution (p. 132–134)

Fixer l’horizon, la tâche et l’information. Pour 38.2, modèles et actions finis, observation complète, transitions non vides et états initiaux reliés. Pour 38.3, un même témoin assure relation et borne de coût.

**T06 · Ensemble des continuations causales** (D, § 38.1, p. 132)

- Définition **38.1** — [Continuations de résolution](TST/Continuations.lean) (p. 132).

**T07 · Raffinement unilatéral avec comptes** (T, § 38.2, p. 133)

- Complément — [Jeu vérifié](TST/ContinuationExamples.lean) à un pas où chaque issue possède une commande adaptée, mais aucune commande choisie avant l’issue ne gagne contre toutes les issues. Ce témoin vise l’inversion des quantificateurs.
- Théorème **38.2** — [Transfert causal sur horizon](TST/Refinement.lean) (p. 133).
- Corollaire **38.3** — [Consommations additives et préfixes](TST/Refinement.lean) (p. 133).

**T08 · Préordre de transfert relatif à une tâche** (D + T, § 38.3, p. 134)

- Définition **38.4** — [Raffinement sémantique](TST/TaskOrder.lean) (p. 134).
- Proposition **38.5** — [Identité et composition](TST/TaskOrder.lean) (p. 134).

### 39. Dominance des continuations et composition (p. 135–137)

Conserver le coût du préfixe et les témoins de continuation. La monotonie en réserve et le produit indépendant ont chacun leurs propres hypothèses.

**T09 · Élagage sous dominance des coûts complets** (T, § 39.1, p. 135)

- Proposition **39.1** — [Préservation de l’infimum](TST/Dominance.lean) (p. 135).

**T10 · Dominance par réserve consommable** (T, § 39.2, p. 136)

- Théorème **39.2** — [Monotonie des résolutions](TST/Reserve.lean) (p. 136).
- Exemple **39.3** — [Même potentiel visible, continuations différentes](TST/ContinuationExamples.lean) (p. 136).

**T11 · Composition indépendante et obstructions communes** (T + R, § 39.3, p. 137)

- Complément — [Contre-exemple vérifié](TST/ContinuationExamples.lean) de deux serveurs dont la capacité commune empêche le raffinement produit.
- Théorème **39.4** — [Produit synchrone de raffinements](TST/Product.lean) (p. 137).

### 40. Modes, substitutions et services gradués (p. 138–140)

Déclarer les obligations résiduelles et le niveau de service. Sous commutation, vérifier aussi les transitions. Entre observations, inclure la sûreté du trajet si la durée est positive.

**T12 · Réalisations modales et invariance** (D + T, § 40.1, p. 138)

- Proposition **40.1** — [Invariance sous changements de réalisation](TST/Services.lean) (p. 138).

**T13 · Ordre des niveaux de service** (D + T, § 40.2, p. 138)

- Proposition **40.2** — [Monotonie du domaine de service](TST/Services.lean) (p. 139).

**T14 · Concaténation sûre d’un transfert et d’un service** (T, § 40.3, p. 139)

- Théorème **40.3** — [Transfert puis continuation](TST/Handoff.lean) (p. 139).

**T15 · Sélection viable et replanification** (T + R, § 40.4, p. 140)

- Proposition **40.4** — [Filtrage avant classement](TST/Services.lean) (p. 140).

### 41. Exemples, vérifications et frontières de la v0.9 (p. 141–142)

Extraire les calculs et contre-modèles reproductibles. Les données de portée, de latence, de freinage et d’énergie de la caméra sont des paramètres synthétiques.

**T16 · Expériences relatives à une même représentation** (R, § 41.1, p. 141)

- Cas à instancier — Catégorie et fonction.
- Cas à instancier — Image et potentiel.
- Cas à instancier — Position et accessibilité.
- Cas à instancier — Caméra 30 MP vers 5 MP : exemple synthétique.

**T17 · Protocole de vérification et contre-épreuves** (R, § 41.2, p. 142)

- Complément — Comparer les prédécesseurs gagnants à l’énumération des politiques contingentes sur les petits jeux du manuscrit. Donner des contre-modèles pour la commande commune, les témoins de coût séparés, la ressource partagée et la sûreté entre observations.

**T18 · Programme ouvert et critère de réussite** (C, § 41.3, p. 142)

- Programme ouvert **41.1** — Fidélité et coût d’une abstraction (p. 142).
- Programme ouvert **41.2** — Composition couplée et transfert approché (p. 142).
- Programme ouvert **41.3** — Décision sous budget de calcul (p. 142).

### 42. Prolongements de domaine (p. 143–145)

En domaine continu, déclarer régularité et conditions au bord. En thermodynamique, préciser les conditions d’échange. Pour les réseaux de neurones, énoncer les bornes de perturbation couche par couche.

**X01 · ST distribués et limite continue** (T, § 42.1, p. 143)

- Proposition **42.1** — Dérivée variationnelle et dissipation, cas lisse (p. 143). **Vérifié.** [Formule de Green et flux sur les faces](TST/SpatialFlux.lean), [première variation](TST/FirstVariation.lean) et [bilan avec source et transport](TST/DistributedDissipation.lean). La formule de Gauss est vérifiée sur les pavés et requise sur les autres domaines. [Lot 69](README.md#lot-69).

**X02 · Énergie, entropie et disponibilité** (D + T, § 42.2, p. 143)

- Proposition **42.2** — Disponibilité d’un système fermé à volume fixe (p. 144). **Vérifié.** [Bilan de disponibilité](TST/Availability.lean) et caractérisation du cas d’égalité pour une température de référence constante et positive. [Lot 69](README.md#lot-69).

**X03 · ANN et contrats de perturbation** (C + R conditionnel, § 42.3, p. 144)

- Proposition **42.3** — Composition de gains de couches (p. 144). **Vérifié.** [Produit des gains et borne résiduelle](TST/LayerPerturbation.lean) sur les domaines des deux trajectoires. [Lot 69](README.md#lot-69).
- Programme ouvert **42.4** — Tension informationnelle identifiable (p. 144).

**X04 · Représentabilité utile et universalité restreinte** (C, § 42.4, p. 145)

- Définition **42.5** — Représentation utile pour une tâche (p. 145).
- Programme ouvert **42.6** — Classes de représentabilité (p. 145).

### 43. Exemples canoniques et vérifications chiffrées (p. 146–149)

Reproduire les exemples canoniques avec unités, hypothèses de service et conditions initiales. Distinguer les valeurs exactes des approximations numériques.

**§ 43.1 · Ressort : travail, conversion et dissipation**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 43.2 · RLC : modes, phase et seuil**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 43.3 · File réfléchie et bilan des rejets**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 43.4 · Service hiérarchique : quatre workers, deux régions**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 43.5 · Réduction à mémoire : exemple à deux états**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

**§ 43.6 · Statistiques : même histogramme, maxima différents**

- Cas du manuscrit à instancier avec ses paramètres et ses conclusions.

### 44. Noyau opérationnel, héritage et programme (p. 150–154)

Ce chapitre rassemble les résultats antérieurs et leurs limites. Il sert à contrôler la correspondance finale entre les primitives, les preuves et les questions ouvertes.

## Contrôle du périmètre

Les 195 résultats numérotés sont accompagnés de 28 définitions, 9 axiomes de modélisation, 8 exemples numérotés, 3 conjectures et 14 programmes de recherche numérotés. Les exemples sans numéro et les compléments figurent sous la rubrique concernée. Les 176 identifiants se répartissent en A01–A06, B01–B08, C01–C08, D01–D08, E01–E08, F01–F06, G01–G06, H01–H06, X01–X04, S01–S27, I01–I17, M01–M04, V01–V04, Z01–Z24, Q01–Q22 et T01–T18.

Source de référence — *Théorie des Systèmes Tensionnels, Formulation canonique v0.9*. La pagination indiquée est celle imprimée dans le manuscrit. Empreinte SHA-256 du PDF fourni :

`245b049a46235e7ba7900ac8e10897e1e9a9b701cfada0e2206670a091ed554a`
