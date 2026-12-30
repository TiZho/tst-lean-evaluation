module

public import TST.V10.Obstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Causal
open Finset
open scoped Classical

open Frontier Trust

variable {W P : Type*} [Fintype P] [Nonempty P]
  (s : Finset W) (d : W → ℝ) (bad : W → P → Prop)

/-- A plan specifies every response at each available local history. -/
def firstFailure : WithTop ℝ :=
  univ.sup' univ_nonempty fun p => price (s.filter fun w => bad w p) d

def covers (K : Finset W) := ∀ p, ∃ w ∈ K, bad w p

theorem failure_le (k : ℝ) :
    firstFailure s d bad ≤ ↑k ↔ ∀ p, ∃ w ∈ s, bad w p ∧ d w ≤ k := by
  simp only [firstFailure,sup'_le_iff,mem_univ,true_implies,price_le,mem_filter,and_assoc]

theorem survives_iff (k : ℝ) :
    (k : WithTop ℝ) < firstFailure s d bad ↔ ∃ p, ∀ w ∈ s, d w ≤ k → ¬ bad w p := by
  rw [← not_le,failure_le]
  push Not
  exact exists_congr fun _ => forall_congr' fun _ => forall_congr' fun _ => by
    rw [← not_le]
    tauto

theorem small_cover (k : ℝ) (h : firstFailure s d bad ≤ ↑k) :
    ∃ K ⊆ s, covers bad K ∧ K.card ≤ Fintype.card P ∧ height d K ≤ k := by
  choose f hf using (failure_le s d bad k).mp h
  have ne : (univ.image f).Nonempty := univ_nonempty.image f
  refine ⟨univ.image f,?_,fun p => ⟨f p,mem_image_of_mem f (mem_univ p),(hf p).2.1⟩,
    card_image_le.trans card_univ.le,?_⟩
  · intro w hw
    obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    exact (hf p).1
  rw [height,dite_eq_left ne,sup'_le_iff]
  intro w hw
  obtain ⟨p,_,rfl⟩ := mem_image.mp hw
  exact (hf p).2.2

theorem plan_duality :
    firstFailure s d bad = price (s.powerset.filter (covers bad)) (height d) := by
  apply ext_budget
  intro k
  rw [price_le]
  constructor
  · intro h
    obtain ⟨K,sub,c,_,le⟩ := small_cover s d bad k h
    exact ⟨K,mem_filter.mpr ⟨mem_powerset.mpr sub,c⟩,le⟩
  rintro ⟨K,hK,le⟩
  obtain ⟨sub,c⟩ := mem_filter.mp hK
  apply (failure_le ..).mpr
  intro p
  obtain ⟨w,hw,b⟩ := c p
  rw [height,dite_eq_left (show K.Nonempty from ⟨w,hw⟩),sup'_le_iff] at le
  exact ⟨w,mem_powerset.mp sub hw,b,le w hw⟩

end TST.V10.Causal
