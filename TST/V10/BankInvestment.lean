module

public import TST.V10.BankDeadlines
public import TST.V10.BankGame
public import TST.V10.Equipment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Bank
open Finset
open scoped Classical

open Frontier Trust State
inductive Item | J | U | L | M deriving DecidableEq
open Item
def points : Item → ℝ
  | J => 2
  | U => 3
  | L => 4
  | M => 9

/-- Pre-provisioned resources can be left idle. An unaccelerated full
report already attains the largest possible number of losses. -/
def equipped (D : Finset Item) (k : ℕ) :=
  Serve blind k (ready 0 4 0 0) ∨
  (J ∈ D ∧ Serve bit k (ready (if L ∈ D then 2 else 4) 4 (if U ∈ D then 50 else 0) 0)) ∨
  (M ∈ D ∧ Serve id k (ready 1 4 0 0))

theorem first (D : Finset Item) :
    equipped D 1 ↔ M ∈ D ∨ J ∈ D ∧ (U ∈ D ∨ L ∈ D) := by
  unfold equipped
  rw [or_iff_right (blind_fails le_rfl),full_one,bit_time (by split <;> norm_num)]
  by_cases u : U ∈ D <;> by_cases l : L ∈ D <;> norm_num [u,l] <;> tauto

theorem second (D : Finset Item) : equipped D 2 ↔ M ∈ D := by
  unfold equipped
  rw [or_iff_right (blind_fails (by decide)),full_two]
  norm_num [two_bit_fails]

theorem too_many {o : Report} {r : Route → Prop} {k : ℕ} (h : 3 ≤ k) :
    ¬ Serve o k r := by
  intro win
  obtain ⟨π,a⟩ := decoder.mp win
  exact exhausted (r:=r) (o:=o) (decoder.mpr ⟨π,fun F hF => a F (hF.trans h)⟩)

theorem least_points :
    IsLeast {x | ∃ D, equipped D 1 ∧ mass points D = x} 5 ∧
    IsLeast {x | ∃ D, equipped D 2 ∧ mass points D = x} 9 := by
  have pos (i) : 0 ≤ points i := by cases i <;> norm_num [points]
  have low (D) (h : M ∈ D) : 9 ≤ mass points D := by
    simpa [mass,points] using mass_mono points pos (singleton_subset_iff.mpr h)
  constructor
  · refine ⟨⟨{J,U},(first _).mpr (by simp),by norm_num [mass,points,sum_insert]⟩,?_⟩
    rintro _ ⟨D,h,rfl⟩
    rcases (first D).mp h with m | ⟨j,u|l⟩
    · exact le_trans (by norm_num) (low D m)
    · have a := mass_mono points pos (insert_subset j (singleton_subset_iff.mpr u))
      norm_num [mass,sum_insert,points] at a
      exact a
    · have a := mass_mono points pos (insert_subset j (singleton_subset_iff.mpr l))
      norm_num [mass,sum_insert,points] at a
      exact le_trans (by norm_num) a
  · refine ⟨⟨{M},(second _).mpr (by simp),by simp [mass,points]⟩,?_⟩
    rintro _ ⟨D,h,rfl⟩
    exact low D ((second D).mp h)

theorem paired :
    interaction (fun D => equipped D 1) ∅ J U = 1 ∧
    interaction (fun D => equipped D 1) {J} U L = -1 := by
  norm_num [interaction,score,first]

def installed : State → Finset Item
  | S | P | R => {J,U}
  | G => {J,U,M}
  | E => {M}
  | Z => {J}

/-- Connect the six-state game's local safety test to actual feasible
policies in the synthetic catalogue, for every natural shock level. -/
theorem local_level (x : State) (k : ℕ) :
    equipped (installed x) k ↔ k ≤ level x := by
  by_cases h : 3 ≤ k
  · have notEnough : ¬ k ≤ level x := by cases x <;> simp [level] <;> omega
    simp [equipped,too_many h,notEnough]
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl|rfl|rfl
  · exact iff_of_true (Or.inl ((nominal blind).mpr (by norm_num))) (Nat.zero_le _)
  · rw [first]
    cases x <;> simp [installed,level]
  · rw [second]
    cases x <;> simp [installed,level]

end TST.V10.Bank
