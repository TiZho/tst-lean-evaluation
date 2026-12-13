module

public import TST.Balance
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.InterfaceExamples
open Balance

/-- §27.4. The second bit either copies or negates the first fair bit. -/
def joint (opposite x y : Bool) : ℝ := if (if opposite then !x else x) = y then 1/2 else 0

theorem fair_marginals (opposite : Bool) :
    (∀ x y, 0 ≤ joint opposite x y) ∧ (∑ x, ∑ y, joint opposite x y) = 1 ∧
    ∀ z, (∑ y, joint opposite z y) = 1/2 ∧ (∑ x, joint opposite x z) = 1/2 := by
  refine ⟨fun x y => ?_, ?_, fun z => ?_⟩
  · cases opposite <;> cases x <;> cases y <;> norm_num [joint]
  · cases opposite <;> norm_num [joint, Fintype.sum_bool]
  · cases opposite <;> cases z <;> norm_num [joint, Fintype.sum_bool]

def agreeProbability (opposite : Bool) := ∑ x, ∑ y, if x = y then joint opposite x y else 0

theorem opposite_guards : agreeProbability false = 1 ∧ agreeProbability true = 0 := by
  norm_num [agreeProbability, joint, Fintype.sum_bool]

/-- A shared resource allows each rate individually but bounds their sum. -/
def shared (x y : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1

def independent (x y : ℝ) : Prop := x ∈ Set.Icc (0:ℝ) 1 ∧ y ∈ Set.Icc (0:ℝ) 1

theorem same_local_rates (r : ℝ) :
    ((∃ y, shared r y) ↔ r ∈ Set.Icc (0:ℝ) 1) ∧
    ((∃ x, shared x r) ↔ r ∈ Set.Icc (0:ℝ) 1) ∧
    ((∃ y, independent r y) ↔ r ∈ Set.Icc (0:ℝ) 1) ∧
    ((∃ x, independent x r) ↔ r ∈ Set.Icc (0:ℝ) 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨y, hr, hy, h⟩
    exact ⟨hr, by linarith⟩
  · exact fun h => ⟨0, h.1, le_rfl, by simpa using h.2⟩
  · rintro ⟨x, hx, hr, h⟩
    exact ⟨hr, by linarith⟩
  · exact fun h => ⟨0, le_rfl, h.1, by simpa using h.2⟩
  · rintro ⟨_, h⟩
    exact h.1
  · exact fun h => ⟨r, h, h⟩
  · rintro ⟨_, h⟩
    exact h.2
  · exact fun h => ⟨r, h, h⟩

theorem joint_capacity : independent 1 1 ∧ ¬ shared 1 1 := by
  norm_num [independent, shared]

/-- Three equal-duration slots, all with strictly positive resolution. -/
def steady (_ : Fin 3) : Window := ⟨1, 1, 0, by norm_num, by norm_num, by norm_num⟩

def burst : Fin 3 → Window :=
  ![⟨2, 1, 1, by norm_num, by norm_num, by norm_num⟩,
    ⟨1/4, 1/2, -1/4, by norm_num, by norm_num, by norm_num⟩,
    ⟨3/4, 3/2, -3/4, by norm_num, by norm_num, by norm_num⟩]

def aggregate (p : Fin 3 → Window) : Window where
  input := ∑ i, (p i).input
  resolved := ∑ i, (p i).resolved
  delta := ∑ i, (p i).delta
  input_nonneg := Finset.sum_nonneg fun i _ => (p i).input_nonneg
  resolved_nonneg := Finset.sum_nonneg fun i _ => (p i).resolved_nonneg
  balance := by simp_rw [fun i => (p i).balance, Finset.sum_sub_distrib]

def meanAlpha (p : Fin 3 → Window) :=
  (∑ i, (p i).input / (p i).resolved) / 3

def stock (p : Fin 3 → Window) (t : Fin 3) := ∑ i : Fin 3, if i ≤ t then (p i).delta else 0

theorem same_averages :
    (∀ i, 0 < (steady i).resolved ∧ 0 < (burst i).resolved) ∧
    meanAlpha steady = 1 ∧ meanAlpha burst = 1 ∧
    (aggregate steady).input = 3 ∧ (aggregate burst).input = 3 ∧
    (aggregate steady).resolved = 3 ∧ (aggregate burst).resolved = 3 ∧
    (aggregate steady).ratio = .finite 1 ∧ (aggregate burst).ratio = .finite 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [steady, burst]
  · norm_num [meanAlpha, aggregate, Window.ratio, Fin.sum_univ_succ, steady, burst]

/-- From zero initial stock the steady profile stays safe. The other
overflows at the first slot and catches up by the end of the horizon. -/
theorem burst_overflow :
    (∀ t, stock steady t ∈ Set.Icc (0:ℝ) (1/2)) ∧
    (∀ t, 0 ≤ stock burst t) ∧ 1/2 < stock burst 0 ∧
    stock burst 2 = stock steady 2 ∧ (steady 2).resolved < (burst 2).resolved := by
  refine ⟨fun t => ?_, fun t => ?_, ?_, ?_, ?_⟩
  all_goals try fin_cases t
  all_goals norm_num [stock, Fin.sum_univ_succ, steady, burst]

end TST.InterfaceExamples
