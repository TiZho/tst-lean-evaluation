module

public import TST.Belief
public import TST.Envelope

@[expose] public section

namespace TST.PartialObservation.Examples

/-- Chaque état exige sa propre commande. Les deux états ont la même observation. -/
def hiddenBit : Viability.Game Bool Bool where
  moves x := {x}
  outcomes x _ := {x}
  moves_nonempty _ := Finset.singleton_nonempty _
  outcomes_nonempty _ _ _ := Finset.singleton_nonempty _

def both : Finset Bool := {false, true}

/-- Chaque état est viable pour tout horizon en observation parfaite. Leur
réunion ne permet même pas une première commande sous observation constante. -/
theorem incompatible_commands :
    (∀ x ∈ both, x ∈ Viability.kernel hiddenBit both) ∧
    Belief.common hiddenBit both = ∅ ∧
    ¬ ∃ p : Policy Unit Bool 1, ∀ x ∈ both,
      Wins (Belief.concrete hiddenBit) (fun _ => ()) (· ∈ both) (fun _ => True) p x := by
  have inv : both ⊆ Viability.pre hiddenBit both both := by decide
  refine ⟨fun _ hx => Viability.kernel_greatest hiddenBit both both inv hx, by decide, ?_⟩
  intro p
  have wins := (Belief.viable_iff_policy hiddenBit (fun _ => ()) both 1 both).mpr
    ⟨by decide, p⟩
  exact (by decide : both ∉ Belief.layer hiddenBit (fun _ => ()) both 1) wins

/-- Variante polynomiale de la contre-épreuve de 20.6. Les trois valeurs
rationnelles suffisent à réfuter la sûreté de tout l'intervalle. -/
theorem endpoints_miss_excursion :
    let position := fun t : Rat => 8 * t * (1 - t)
    let safe := fun x : Rat => 0 ≤ x ∧ x ≤ 1
    safe (position 0) ∧ safe (position 1) ∧ ¬ safe (position (1/2)) := by decide +kernel

end TST.PartialObservation.Examples
