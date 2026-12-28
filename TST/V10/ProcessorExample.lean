module

public import TST.V10.SharedProcessor
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Processor
open Finset

/-- Codes 0,1,2 denote A,C,B as in Observation.bits. Other codes
cannot witness any danger. -/
def work (j : ℕ) : ℝ := if j = 0 then 4 else if j = 1 then 6 else 5
def covers (j : ℕ) (i : Bool) := j = 2 ∨ j = (if i then 0 else 1)
def budget (m : ℝ) (i : Bool) := if i then 9/10-m else 3/2-m

theorem work_pos (j : ℕ) : 0 ≤ work j := by
  unfold work
  split_ifs <;> norm_num

variable {R m : ℝ}

/-- At the boundary the far danger does not require a witness. -/
theorem one_danger (hr : 0 ≤ R) :
    Program work (fun j (_ : Unit) => covers j true) (fun _ => 4/5) R ↔ 5 ≤ R := by
  rw [serial_iff hr work_pos]
  have due_one (φ : Unit → ℕ) :
      due φ (fun _ => 4/5) (4/5) = {φ ()} := by
    ext j
    simp only [due_iff, mem_singleton, le_refl, true_and]
    exact ⟨fun ⟨i,h⟩ => h.symm,fun h => ⟨(),h.symm⟩⟩
  constructor
  · rintro ⟨φ,h,g⟩
    specialize g ()
    rw [due_one,sum_singleton] at g
    rcases h () with a | a <;> norm_num [a,work] at g <;> linarith
  · intro enough
    refine ⟨fun _ => 0,fun _ => Or.inr rfl,fun _ => ?_⟩
    rw [due_one,sum_singleton]
    norm_num [work]
    linarith

/-- All four assignments reduced to the two undominated programs.
The job witnessing both dangers is counted once. -/
theorem two_dangers (hr : 0 ≤ R) :
    Program work covers (budget m) R ↔
      5 ≤ R*(9/10-m) ∨ (4 ≤ R*(9/10-m) ∧ 9 ≤ R*(3/2-m)) := by
  rw [serial_iff hr work_pos]
  have near (φ : Bool → ℕ) :
      due φ (budget m) (budget m true) = {φ true} := by
    ext j
    rw [due_iff]
    simp [Bool.exists_bool, budget, eq_comm, show ¬ (3:ℝ)/2-m ≤ 9/10-m by linarith]
  have far (φ : Bool → ℕ) :
      due φ (budget m) (budget m false) = {φ false,φ true} := by
    ext j
    rw [due_iff]
    simp [Bool.exists_bool, budget, show (9:ℝ)/10-m ≤ 3/2-m by linarith, eq_comm]
  constructor
  · rintro ⟨φ,hit,b⟩
    have n := b true
    have f := b false
    rw [near,sum_singleton] at n
    rw [far] at f
    rcases hit true with B | A
    · left
      simpa [B,work,budget] using n
    · right
      constructor
      · simpa [A,work,budget] using n
      · rcases hit false with b | b <;>
          norm_num [b,A,budget,work,sum_insert] at f <;> linarith
  · rintro (onlyB | ⟨first,both⟩)
    · refine ⟨fun _ => 2,fun _ => Or.inl rfl,?_⟩
      rintro (_|_)
      · rw [far]
        norm_num [budget,work]
        linarith
      · rw [near]
        simpa [budget,work] using onlyB
    · refine ⟨fun i => if i then 0 else 2,?_,?_⟩
      · rintro (_|_) <;> simp [covers]
      · rintro (_|_)
        · rw [far]
          norm_num [budget,work,sum_insert]
          exact both
        · rw [near]
          simpa [budget,work] using first

def rate (m : ℝ) := min (5/(9/10-m)) (max (4/(9/10-m)) (9/(3/2-m)))

theorem program_rate (hr : 0 ≤ R) (hm : m < 9/10) :
    Program work covers (budget m) R ↔ rate m ≤ R := by
  rw [two_dangers hr, rate, min_le_iff, max_le_iff, div_le_iff₀ (sub_pos.mpr hm),
    div_le_iff₀ (sub_pos.mpr hm), div_le_iff₀ (show 0 < 3/2-m by linarith)]

/-- The actual observations delivered by the shared processor. -/
def contract (m R : ℝ) :=
  ∃ (S : Finset ℕ) (key : ℕ → ℝ ×ₗ ℕ), Function.Injective key ∧
    Observation.Policy (Observation.history S covers (fun j => load S key work j / R))
      (fun i : Bool => if i then 1 else 8/5) (7/5) (1/10) m

theorem contract_iff (hr : 0 < R) :
    contract m R ↔ ∃ (S : Finset ℕ) (key : ℕ → ℝ ×ₗ ℕ), Function.Injective key ∧
      ∀ i, budget m i < 7/5 → ∃ j ∈ S, covers j i ∧ load S key work j ≤ R * budget m i := by
  unfold contract
  apply exists_congr
  intro S
  apply exists_congr
  intro key
  rw [Observation.policy_iff_cover S covers (fun j => load S key work j / R) (7/5)
    (by norm_num) (fun _ _ => div_nonneg (sum_nonneg fun j _ => work_pos j) hr.le)]
  have eq (i : Bool) : (if i then (1:ℝ) else 8/5) - 1/10 - m = budget m i := by
    cases i <;> norm_num [budget]
  simp only [eq,div_le_iff₀' hr]

theorem boundary (hr : 0 < R) : contract (1/10) R ↔ 5 ≤ R := by
  rw [contract_iff hr, ← one_danger hr.le]
  unfold Program
  apply exists_congr
  intro S
  apply exists_congr
  intro key
  norm_num [Bool.forall_bool, budget]

theorem above (hr : 0 < R) (hm : 1/10 < m) (hi : m < 9/10) :
    contract m R ↔ rate m ≤ R := by
  rw [contract_iff hr, ← program_rate hr.le hi]
  have required (i : Bool) : budget m i < 7/5 := by cases i <;> simp [budget] <;> linarith
  simp only [Program, required, forall_const]

theorem crossover (hi : m < 9/10) :
    (5/(9/10-m) ≤ max (4/(9/10-m)) (9/(3/2-m)) ↔ m ≤ 3/20) ∧
    (max (4/(9/10-m)) (9/(3/2-m)) ≤ 5/(9/10-m) ↔ 3/20 ≤ m) := by
  have pos := sub_pos.mpr hi
  have pos' : 0 < 3/2-m := by linarith
  have small := div_lt_div_of_pos_right (show (4:ℝ) < 5 by norm_num) pos
  rw [le_max_iff, max_le_iff, or_iff_right small.not_ge, and_iff_right small.le,
    div_le_div_iff₀ pos pos', div_le_div_iff₀ pos' pos]
  constructor <;> constructor <;> intro H <;> linarith

/-- The lower endpoint belongs to the single-danger regime. -/
def threshold (m : ℝ) := if m = 1/10 then 5 else rate m

theorem attained (hm : 1/10 ≤ m) (hi : m < 9/10) :
    IsLeast {R | 0 < R ∧ contract m R} (threshold m) := by
  rcases hm.eq_or_lt with same | lt
  · subst m
    rw [threshold,ite_eq_left rfl]
    exact ⟨⟨by norm_num,(boundary (by norm_num)).mpr le_rfl⟩,
      fun _ h => (boundary h.1).mp h.2⟩
  rw [threshold,ite_eq_right lt.ne']
  have pos : 0 < rate m := lt_min (div_pos (by norm_num) (sub_pos.mpr hi))
    (lt_max_of_lt_left (div_pos (by norm_num) (sub_pos.mpr hi)))
  exact ⟨⟨pos,(above pos lt hi).mpr le_rfl⟩,fun _ h => (above h.1 lt hi).mp h.2⟩

open Filter Topology in
/-- The value at the boundary is 5, while the right limit is 25/4. -/
theorem jump :
    IsLeast {R | 0 < R ∧ contract (1/10) R} 5 ∧
    Tendsto threshold (𝓝[>] (1/10)) (𝓝 (25/4)) := by
  constructor
  · exact ⟨⟨by norm_num,(boundary (by norm_num)).mpr le_rfl⟩,
      fun _ h => (boundary h.1).mp h.2⟩
  · have cont : ContinuousAt rate (1/10) := by
      have quot (z d : ℝ) (hd : 1/10 < d) :
          ContinuousAt (fun m => z/(d-m)) (1/10) :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr hd).ne'
      exact (quot 5 (9/10) (by norm_num)).inf
        ((quot 4 (9/10) (by norm_num)).sup (quot 9 (3/2) (by norm_num)))
    have eq : rate (1/10) = 25/4 := by norm_num [rate,min_def,max_def]
    rw [← eq]
    apply (cont.continuousWithinAt (s:=Set.Ioi (1/10))).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (ite_eq_right (ne_of_gt (show 1/10 < x from hx))).symm

end TST.V10.Processor
