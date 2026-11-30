# Formalisation Lean de la TST

Le projet formalise la *Théorie des Systèmes Tensionnels*, formulation canonique v0.9. Le lot 1 couvre trois des 195 résultats numérotés de l’[inventaire](INVENTAIRE-PREUVES.md).

| Résultat | Énoncé vérifié | Module |
|---|---|---|
| Lemme 2.4, p. 5 | Sur une fenêtre de bilan complet, si le volume résolu est positif, Δs = (α − 1) Wᵣₑₛ. Les trois signes sont caractérisés. À volume résolu nul, le rapport distingue l’inactivité de l’apport positif et le bilan direct donne Δs = Wᵢₙ. | [Balance](TST/Balance.lean) |
| Proposition 37.4, p. 130 | Sous égalité des commandes disponibles sur chaque fibre, une dynamique sur les observations réalisées existe exactement quand chaque transition sous commande commune respecte les fibres. La division entière par deux fournit le contre-exemple pour la parité. | [Observation](TST/Observation.lean) |
| Proposition 37.7, p. 131 | Chaque trajectoire admissible possède un unique relevé de tensions descriptives. Oublier le relevé restitue les trajectoires et les politiques admissibles sous le contrat d’origine. | [Enrichment](TST/Enrichment.lean) |

Le bilan reçoit deux volumes réels déjà cumulés sur le même canal et la même fenêtre. La preuve de fermeture utilise le choix classique d’un représentant de chaque observation réalisée. Pour la proposition 37.7, la faisabilité représente les contraintes d’origine sur les trajectoires. Le type d’information accessible, la relation entre politique et trajectoire, et le contrat sont communs aux deux réalisations. Seules les annotations sont ajoutées.

## Reproduire la vérification

Lean et mathlib sont épinglés en version 4.36.0. Avec Elan, le fichier `lean-toolchain` sélectionne la version du projet. Dans cette copie de travail macOS, on peut aussi utiliser la distribution installée dans le cache du dépôt en exécutant depuis sa racine la commande suivante.

```sh
export PATH="$PWD/.lake/toolchains/lean-4.36.0/bin:$PATH"
```

Depuis la racine du dépôt, ces commandes récupèrent les dépendances compilées puis vérifient les preuves en traitant les avertissements comme des erreurs.

```sh
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Algebra.Order.Field.Basic Mathlib.Basic.ExistsUnique
lake build --wfail
```

Le module `TST` importe les trois fichiers. Pour examiner les axiomes utilisés par une preuve depuis Lean, employer par exemple le fragment suivant.

```lean
import TST
#print axioms TST.Observation.deterministic_closure_iff
```
