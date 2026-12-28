module

public import TST.V10.Visibility
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Road
open Finset

variable {J : Type*} [Fintype J] {L : J → ℝ} {P : ℝ}

/-- Theorem 4.8, serial pipeline when the common order cannot work. -/
theorem serial_target {v a d h c ℓ R m : ℝ}
    (need : (d-ℓ)/v - v/(2*a) < h+c+m) (p : J → ℝ) :
    m ≤ reserve v a d h c ℓ R (∑ j, p j) ↔
      ∑ j, p j ≤ (d-R)/v - v/(2*a) - h - c - m := by
  rw [compensation, or_iff_right need.not_ge]
  constructor <;> intro H <;> linarith

theorem composition (nonneg : 0 ≤ L) :
    (∀ p : J → ℝ, 0 ≤ p → p ≤ L → ∑ j, p j ≤ P) ↔ ∑ j, L j ≤ P := by
  exact ⟨fun all => all L nonneg le_rfl,fun cap p _ le =>
    (sum_le_sum (fun j _ => le j)).trans cap⟩

theorem correlated {U : Set (J → ℝ)} (ne : U.Nonempty) (caps : ∀ p ∈ U, p ≤ L) :
    (∀ p ∈ U, ∑ j, p j ≤ P) ↔ sSup ((fun p : J → ℝ => ∑ j, p j) '' U) ≤ P := by
  have bounded : BddAbove ((fun p : J → ℝ => ∑ j, p j) '' U) := by
    refine ⟨∑ j, L j,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact sum_le_sum fun j _ => caps p hp j
  constructor
  · intro h
    apply csSup_le (ne.image _)
    rintro _ ⟨p,hp,rfl⟩
    exact h p hp
  · exact fun h p hp => (le_csSup bounded ⟨p,hp,rfl⟩).trans h

def pipeline (queue C : ℝ) :=
  reserve 10 5 22 (1/5) (1/10) 14 8 (queue+6/C)

theorem pipeline_iff (queue C : ℝ) :
    0 ≤ pipeline queue C ↔ queue + 6/C ≤ 1/10 := by
  rw [pipeline,compensation]
  norm_num
  constructor <;> intro h <;> linarith

theorem collective_failure_interval {C : ℝ} (pos : 0 < C) :
    ((1:ℝ)/25 ≤ 1/20 ∧ 6/C ≤ 2/25 ∧ pipeline (1/25) C < 0) ↔
      C ∈ Set.Ico (75 : ℝ) 100 := by
  rw [show pipeline (1/25) C < 0 ↔ ¬ 0 ≤ pipeline (1/25) C from not_le.symm,
    pipeline_iff, div_le_iff₀ pos,
    show 1/25+6/C ≤ 1/10 ↔ 6/C ≤ 1/10-1/25 by constructor <;> intro h <;> linarith,
      div_le_iff₀ pos,Set.mem_Ico]
  constructor
  · rintro ⟨_,l,h⟩
    constructor <;> linarith
  · rintro ⟨l,h⟩
    exact ⟨by norm_num,by linarith,by linarith⟩

theorem queue_repair :
    pipeline (1/25) 80 = -3/200 ∧ pipeline (1/40) 80 = 0 := by
  norm_num [pipeline,reserve,deadline,min_def]

theorem worst_queue {C : ℝ} (pos : 0 < C) :
    (∀ q ∈ Set.Icc (0:ℝ) (1/20), 0 ≤ pipeline q C) ↔ 120 ≤ C := by
  have bound : 6/C ≤ 1/20 ↔ 120 ≤ C := by
    rw [div_le_iff₀ pos]
    constructor <;> intro H <;> linarith
  simp only [pipeline_iff, ← bound]
  constructor
  · intro h
    linarith [h (1/20) ⟨by norm_num,le_rfl⟩]
  · intro h q hq
    linarith [hq.2]

end TST.V10.Road
