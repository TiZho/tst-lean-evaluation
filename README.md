# Formalisation Lean de la TST

Le projet formalise la *Théorie des Systèmes Tensionnels*, formulation canonique v0.9. Les lots 1 et 2 couvrent huit des 195 résultats numérotés de l’[inventaire](INVENTAIRE-PREUVES.md).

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

## Reproduire la vérification

Lean et mathlib sont épinglés en version 4.36.0. Avec Elan, le fichier `lean-toolchain` sélectionne la version du projet. Dans cette copie de travail macOS, on peut aussi utiliser la distribution installée dans le cache du dépôt en exécutant depuis sa racine la commande suivante.

```sh
export PATH="$PWD/.lake/toolchains/lean-4.36.0/bin:$PATH"
```

Depuis la racine du dépôt, ces commandes récupèrent les dépendances compilées puis vérifient les preuves en traitant les avertissements comme des erreurs.

```sh
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Algebra.Order.Field.Basic Mathlib.Basic.ExistsUnique Mathlib.Data.Finset.Card Mathlib.Data.Nat.Find Mathlib.Data.Fintype.Prod Mathlib.Data.Finset.Powerset Mathlib.Data.Finset.Union
lake build --wfail
```

Le module `TST` importe tous les modules du projet. Pour examiner les axiomes utilisés par une preuve depuis Lean, employer par exemple le fragment suivant.

```lean
import TST
#print axioms TST.Observation.deterministic_closure_iff
```
