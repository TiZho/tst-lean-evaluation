module

public import TST.V10.Visibility
public import TST.V10.SafetyGame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Road
open Finset

open SafetyGame

/-- 0 = approach, 1 = danger, 2 = silent channel, 3 = success (also
the clear branch, on which the vehicle can simply refrain from ordering).
The actions are false = wait and true = order. A silent branch can
wait to the marker. In the danger state ordering now is optimal. -/
def truck (σ s b : ℝ) (silent : Bool) : Game (Fin 4) Bool (Fin 3) where
  allowed := Set.univ
  legal _ _ := True
  possible _ _ _ := True
  nonempty _ _ _ := ⟨0,trivial⟩
  safe x u _ := match x with
    | 0 => u = false
    | 1 => u = true ∧ σ ≤ b
    | 2 => u = false ∧ s ≤ b
    | 3 => True
  next x _ o := if x = 0 then
    (if o = 0 then 1 else if o = 1 ∧ silent then 2 else 3) else 3

theorem truck_kernel (σ s b : ℝ) (silent : Bool) :
    0 ∈ (truck σ s b silent).kernel ↔ σ ≤ b ∧ (silent = true → s ≤ b) := by
  let g := truck σ s b silent
  constructor
  · intro win
    obtain ⟨_,u,_,out⟩ := (show (0 : Fin 4) ∈ g.step g.kernel from g.fixed ▸ win)
    have danger : (1 : Fin 4) ∈ g.kernel := (out 0 trivial).2
    obtain ⟨_,a,_,ok⟩ := danger 1
    refine ⟨(show a = true ∧ σ ≤ b from (ok 0 trivial).1).2,?_⟩
    intro yes
    have missed : (2 : Fin 4) ∈ g.kernel := by
      have h := (out 1 trivial).2
      simpa [g,truck,yes] using h
    obtain ⟨_,a,_,ok⟩ := missed 1
    exact (show a = false ∧ s ≤ b from (ok 0 trivial).1).2
  · rintro ⟨early,limit⟩
    let W : Set (Fin 4) := {x | x = 2 → silent = true}
    apply g.greatest (W:=W) _ (show (0 : Fin 4) ∈ W by simp [W])
    intro x hx
    refine ⟨trivial,decide (x = 1),trivial,?_⟩
    intro o _
    constructor
    · have h : x = 2 → silent = true := hx
      fin_cases x <;> simp [g,truck] at * <;> grind
    · simp [W,g,truck]
      split_ifs <;> simp_all

/-- Page 12: for a timely reliable presence bit the finite game agrees
with the continuous margin criterion. -/
theorem kernel_iff_reserve {v a d h c ℓ R p : ℝ} (before : R/v+p ≤ ℓ/v) :
    0 ∈ (truck (R/v+p) (ℓ/v) (deadline v a d h-c) false).kernel ↔
      0 ≤ reserve v a d h c ℓ R p := by
  simp [truck_kernel, reserve, min_eq_right before]
  constructor <;> intro H <;> linarith

theorem truck_examples :
    0 ∉ (truck (8/10+3/10) (14/10) (deadline 10 5 22 (1/5)-1/10) false).kernel ∧
    0 ∈ (truck (8/9+3/10) (14/9) (deadline 9 5 22 (1/5)-1/10) false).kernel ∧
    0 ∉ (truck (8/9+3/10) (14/9) (deadline 9 5 22 (1/5)-1/10) true).kernel := by
  norm_num [truck_kernel,deadline]

end TST.V10.Road
