module

public import TST.V10.ClosedTests
public import TST.V10.ProfileFrontier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Profiles.Example
open Finset
open scoped Classical

/-! Page 13. Ports are failure, nominal state, x and y. -/
abbrev Ports := Option (Option Bool)

def original (_ : Unit) : Ports → ℕ
  | none => 5
  | some none => 0
  | some (some false) => 1
  | some (some true) => 3

def reduced (b : Bool) : Ports → ℕ
  | none => 5
  | some none => 0
  | some (some false) => if b then 0 else 1
  | some (some true) => if b then 3 else 1

theorem open_cost : loss original reduced = 1 := by
  apply le_antisymm
  · apply (loss_le ..).mpr
    intro i
    refine ⟨true,?_⟩
    rintro (_|(_|(_|_))) <;> norm_num [original,reduced]
  by_contra! h
  obtain ⟨b,hb⟩ := (loss_le original reduced 0).mp (by omega) ()
  cases b
  · specialize hb (some (some true))
    norm_num [original,reduced] at hb
  specialize hb (some (some false))
  norm_num [original,reduced] at hb

theorem closed_cost : closedBound 5 original reduced 0 := by
  apply (restricted_iff 5 original reduced (by intro i; exact le_rfl) 0).mpr
  intro i z _
  let b := decide (3 ≤ original i z)
  apply le_trans _ (le_high
    (fun j => score 5 (reduced j) (test 5 (target (original i) (original i z)))) b)
  apply (passes 5 _ _ (by rcases z with _|(_|(_|_)) <;> norm_num [original])).mpr
  constructor
  · rcases z with _|(_|(_|_)) <;> norm_num [original,reduced]
  rintro (_|(_|_))
  all_goals rcases z with _|(_|(_|_)) <;> simp [target,b,original,reduced]

theorem separation :
    (∀ Y, value 5 original (test 5 Y) = value 5 reduced (test 5 Y)) ∧
    ∃ c, value 5 original c = 5 ∧ value 5 reduced c = 4 := by
  have back : loss reduced original = 0 := by
    apply (loss_zero ..).mpr
    intro b
    refine ⟨(),?_⟩
    rintro (_|(_|(_|_))) <;> cases b <;> norm_num [original,reduced]
  refine ⟨fun Y => le_antisymm (closed_cost Y) (transfer 5 reduced original _ 0 back.le),?_⟩
  obtain ⟨c,_,full,eq⟩ := witness 5 original reduced (by
    rintro i (_|(_|(_|_))) <;> norm_num [original])
  rw [open_cost,full] at eq
  exact ⟨c,full,by omega⟩

end TST.V10.Profiles.Example
