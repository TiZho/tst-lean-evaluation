module

public import TST.V10.ReserveBranch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveTree
open Finset
open scoped Classical


structure Node where
  w : ℝ
  c : ℝ
  work : 0 ≤ w
  cap : 0 ≤ c

inductive Tree where
  | leaf (v : Node)
  | fork (v : Node) {n : ℕ} (child : Fin (n+1) → Tree)

def balance : Tree → ℝ
  | .leaf v => v.w-v.c
  | .fork v t => v.w-v.c + join (fun j => balance (t j))

/-- A nonempty leaf selection touches the current node exactly once. -/
def cut : Tree → ℝ → Prop
  | .leaf v, d => d = v.w-v.c
  | .fork v t, d => ∃ s : Finset _, s.Nonempty ∧ ∃ g : _ → ℝ,
      (∀ j ∈ s, cut (t j) (g j)) ∧ d = v.w-v.c + ∑ j ∈ s, g j

theorem cutMax (t : Tree) : IsGreatest {d | cut t d} (balance t) := by
  induction t with
  | leaf v => exact ⟨rfl,fun _ h => le_of_eq h⟩
  | @fork v n t ih =>
    let f := fun j => balance (t j)
    obtain ⟨s,hs,eq⟩ := (bestCut f).1
    constructor
    · exact ⟨s,hs,f,fun j _ => (ih j).1,congrArg (v.w-v.c + ·) eq.symm⟩
    intro d hd
    change cut _ d at hd
    rw [cut] at hd
    obtain ⟨u,hu,g,hg,rfl⟩ := hd
    exact add_le_add le_rfl ((sum_le_sum (s := u) fun j hj => (ih j).2 (hg j hj)).trans
      ((bestCut f).2 ⟨u,hu,rfl⟩))

/-- b is common outstanding work. a is preparation available at entry.
    Both the residual and the entire vector of child budgets precede revelation. -/
def works : Tree → ℝ → ℝ → Prop
  | .leaf v, b, a => 0 ≤ a ∧ b+v.w ≤ v.c+a
  | .fork v t, b, a => 0 ≤ a ∧ ∃ r : ℝ, 0 ≤ r ∧ r ≤ b+v.w ∧ ∃ z : _ → ℝ,
      (∀ j, works (t j) r (z j)) ∧ b+v.w-r+(∑ j, z j) ≤ v.c+a

theorem feasible (t : Tree) (b a : ℝ) (hb : 0 ≤ b) :
    works t b a ↔ max 0 (b+balance t) ≤ a := by
  induction t generalizing b a with
  | leaf v =>
    rw [works,balance,max_le_iff]
    exact and_congr_right fun _ => by constructor <;> intro <;> linarith
  | @fork v n t ih =>
    let f := fun j => balance (t j)
    rw [works,balance,max_le_iff]
    change _ ↔ 0 ≤ a ∧ b+(v.w-v.c+join f) ≤ a
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨r,hr,_,z,hz,h⟩
      have le : r + join f ≤ ∑ j, z j := (defer_lower f r hr).trans
        (sum_le_sum fun j _ => (ih j r (z j) hr).mp (hz j))
      linarith
    intro h
    obtain ⟨r,hr,le,plan⟩ := defer_plan f (add_nonneg hb v.work) v.cap
    refine ⟨r,hr,le,fun j => max 0 (r+f j),fun j => (ih j r _ hr).mpr le_rfl,?_⟩
    exact plan.trans (add_le_add le_rfl (max_le (by assumption) (by linarith)))

theorem optimum (t : Tree) :
    IsLeast {a | works t 0 a} (max 0 (balance t)) ∧
    IsGreatest {d | d = 0 ∨ cut t d} (max 0 (balance t)) := by
  have eq (a : ℝ) : works t 0 a ↔ max 0 (balance t) ≤ a := by
    simpa using feasible t 0 a le_rfl
  refine ⟨⟨(eq _).mpr le_rfl,fun a => (eq a).mp⟩,?_,?_⟩
  · rcases le_total 0 (balance t) with h|h
    · rw [max_eq_right h]
      exact Or.inr (cutMax t).1
    exact Or.inl (max_eq_left h)
  rintro d (rfl|hd)
  · exact le_max_left _ _
  exact le_max_of_le_right ((cutMax t).2 hd)

theorem targeted :
    (∀ b : ℝ, max 0 (b+max (-1) (-4)) = max 0 (b+max (-4) (-1))) ∧
    max 0 (max (3-1 : ℝ) (-4)) = 2 ∧ max 0 (max (3-4 : ℝ) (-1)) = 0 := by
  norm_num

end TST.V10.ReserveTree
