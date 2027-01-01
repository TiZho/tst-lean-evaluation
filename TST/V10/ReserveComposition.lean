module

public import TST.V10.ReserveHierarchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveTree
open Finset
open scoped Classical


variable {J : Type*} [Fintype J] [Nonempty J]

/-- The parent may divide its advance work and its own window between disjoint children.
    Each child need only expose its achievable costs for the residual common job. -/
def parent (child : J → ℝ → Set ℝ) (B C : ℝ) : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ r : ℝ, 0 ≤ r ∧ r ≤ B ∧ ∃ z : J → ℝ,
      (∀ j, z j ∈ child j r) ∧ B-r+(∑ j, z j) ≤ C+a}

theorem composition (child : J → ℝ → Set ℝ) (σ : J → ℝ)
    (law : ∀ j r, 0 ≤ r → IsLeast (child j r) (max 0 (r+σ j)))
    {w b C : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (hc : 0 ≤ C) :
    IsLeast (parent child (b+w) C) (max 0 (b+(w-C+join σ))) := by
  rw [← add_assoc,← add_sub_assoc]
  constructor
  · obtain ⟨r,h,l,p⟩ := defer_plan σ (add_nonneg hb hw) hc
    exact ⟨le_max_left _ _,r,h,l,_,fun j => (law j r h).1,p⟩
  rintro a ⟨ha,r,hr,_,z,hz,h⟩
  have le := (defer_lower σ r hr).trans (sum_le_sum fun j _ => (law j r hr).2 (hz j))
  exact max_le ha (by linarith)

theorem interchangeable (x y : ℝ) :
    (∀ b : ℝ, 0 ≤ b → max 0 (b+x) = max 0 (b+y)) ↔ x = y := by
  refine ⟨fun h => ?_,by rintro rfl; simp⟩
  let b := max 0 (max (-x) (-y))
  have l := h b (le_max_left _ _)
  have ex : -x ≤ b := le_max_of_le_right (le_max_left _ _)
  have ey : -y ≤ b := le_max_of_le_right (le_max_right _ _)
  rw [max_eq_right (by linarith : 0 ≤ b+x),max_eq_right (by linarith : 0 ≤ b+y)] at l
  linarith

/-- Prefix placement at a single-message branching point.
    D is the largest downstream path deficit before clipping. -/
theorem prefixPlacement {w D : ℝ} (hw : 0 ≤ w) :
    w - min w (max 0 (-D)) = min w (max 0 (w+D)) := by grind

theorem twoBranches (x y : ℝ) :
    join (fun i : Bool => if i then x else y) = max x (max y (x+y)) := by
  have h : slack (fun i : Bool => if i then x else y) = min (max 0 (-x)) (max 0 (-y)) := by
    refine le_antisymm (le_min (slack_le _ true) (slack_le _ false)) ?_
    apply le_inf'
    intro i _
    cases i
    · exact min_le_right _ _
    exact min_le_left _ _
  unfold join
  rw [h,Fintype.sum_bool]
  simp only [Bool.false_eq_true,ite_true,ite_false]
  grind

theorem mixed :
    max (0 : ℝ) (2-1+join (fun i : Bool => if i then 3/2 else -4)) = 5/2 := by
  rw [twoBranches]
  norm_num

end TST.V10.ReserveTree
