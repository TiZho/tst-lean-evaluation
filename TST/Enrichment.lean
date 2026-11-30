module

public import Mathlib.Basic.ExistsUnique

@[expose] public section

namespace TST.Enrichment

universe r t z i e h a
variable {Run : Type r} {Time : Type t} {Z : Type z} {I : Type i} {E : I → Type e}

/-- Une trajectoire d'origine et un relevé de valeurs, éventuellement hétérogènes. -/
abbrev Record (Run : Type r) (Time : Type t) {I : Type i} (E : I → Type e) :=
  Run × (Time → (i : I) → E i)

variable (stateAt : Run → Time → Z) (φ : (i : I) → Z → E i)

/-- Le registre descriptif vérifie la réalisation d'origine et chaque annotation. -/
def Enriched (feasible : Run → Prop) (d : Record Run Time E) : Prop :=
  feasible d.1 ∧ ∀ t i, d.2 t i = φ i (stateAt d.1 t)

/-- Chaque trajectoire admissible possède exactement un enrichissement descriptif. -/
theorem unique_lift (feasible : Run → Prop) (run : Run) :
    feasible run ↔ ∃! d : Record Run Time E, d.1 = run ∧ Enriched stateAt φ feasible d := by
  constructor
  · intro valid
    refine ⟨(run, fun t i => φ i (stateAt run t)), ⟨rfl, valid, fun _ _ => rfl⟩, ?_⟩
    rintro ⟨other, values⟩ ⟨rfl, _, consistent⟩
    exact Prod.ext rfl (funext fun t => funext (consistent t))
  · rintro ⟨d, ⟨rfl, valid, _⟩, _⟩
    exact valid

/-- Ensemble des trajectoires après oubli des seules annotations. -/
def forget (enriched : Record Run Time E → Prop) (run : Run) : Prop :=
  ∃ d, d.1 = run ∧ enriched d

theorem forget_enriched (feasible : Run → Prop) :
    forget (Enriched stateAt φ feasible) = feasible := by
  funext run
  apply propext
  constructor
  · rintro ⟨d, rfl, valid, _⟩
    exact valid
  · intro valid
    exact ((unique_lift stateAt φ feasible run).mp valid).exists

/-- Proposition 37.7. Égalité des trajectoires après oubli et égalité des
politiques admissibles pour tout contrat portant sur la politique et ses
trajectoires d'origine. Info contient toute l'histoire accessible à la politique. -/
theorem descriptive_conservation {Info : Type h} {Action : Type a}
    (feasible : Run → Prop) (follows : (Info → Action) → Run → Prop)
    (contract : (Info → Action) → (Run → Prop) → Prop) :
    forget (Enriched stateAt φ feasible) = feasible ∧
    (fun π => contract π (forget (Enriched stateAt φ (fun run => feasible run ∧ follows π run)))) =
    (fun π => contract π (fun run => feasible run ∧ follows π run)) := by
  refine ⟨forget_enriched stateAt φ feasible, ?_⟩
  funext π
  rw [forget_enriched]

end TST.Enrichment
