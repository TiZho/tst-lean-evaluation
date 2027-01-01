module

public import TST.V10.ReserveComposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveTree
open Finset
open scoped Classical


/-- Only leaves have post-message capacity. -/
def terminal : Tree → Prop
  | .leaf _ => True
  | .fork v t => v.c = 0 ∧ ∀ j, terminal (t j)

/-- Largest raw path deficit measured from the current node. -/
def path : Tree → ℝ
  | .leaf v => v.w-v.c
  | .fork v t => v.w + univ.sup' univ_nonempty (fun j => path (t j))

/-- Charge the clipped suffix deficit to the current node, then visit its children. -/
def placed : Tree → ℝ
  | .leaf v => min v.w (max 0 (v.w-v.c))
  | .fork v t => min v.w (max 0 (path (.fork v t))) + ∑ j, placed (t j)

/-- Outstanding work at a parent must fit on every continuation. -/
def ready : Tree → ℝ → Prop
  | .leaf v, b => b+v.w-min v.w (max 0 (v.w-v.c)) ≤ v.c
  | .fork v t, b => ∀ j, ready (t j) (b+v.w-min v.w (max 0 (path (.fork v t))))

theorem readyPrefix (t : Tree) (b : ℝ) (hb : b ≤ max 0 (-path t)) : ready t b := by
  induction t generalizing b with
  | leaf v =>
    rw [path] at hb
    rw [ready]
    have := v.cap
    have := v.work
    grind
  | fork v t ih =>
    rw [path] at hb
    rw [ready,path]
    intro j
    apply ih
    have := le_sup' (fun i => path (t i)) (mem_univ j)
    have := v.work
    grind

theorem clipJoin {J : Type*} [Fintype J] [Nonempty J] (f g : J → ℝ)
    (h : ∀ j, max 0 (-f j) = max 0 (-g j)) {w : ℝ} (hw : 0 ≤ w) :
    let D := univ.sup' univ_nonempty g
    max 0 (w+join f) = min w (max 0 (w+D)) + (∑ j, max 0 (f j)) ∧
    max 0 (-(w+join f)) = max 0 (-(w+D)) := by
  intro D
  have eq : slack f = max 0 (-D) := by
    obtain ⟨i,_,e⟩ := exists_mem_eq_sup' univ_nonempty g
    refine le_antisymm ((slack_le f i).trans_eq ((h i).trans ?_)) ?_
    · unfold D
      rw [e]
    apply le_inf'
    intro j _
    rw [h]
    exact max_le_max le_rfl (neg_le_neg (le_sup' g (mem_univ j)))
  unfold join
  rw [eq]
  rcases le_or_gt 0 D with l|l
  · have nn : 0 ≤ ∑ j, max 0 (f j) := sum_nonneg fun _ _ => le_max_left _ _
    grind
  have z : ∑ j, max 0 (f j) = 0 := by
    apply sum_eq_zero
    intro j _
    have gj : g j ≤ D := le_sup' _ (mem_univ j)
    have e := h j
    grind
  rw [z]
  grind

theorem prefixPrice (t : Tree) (ht : terminal t) :
    max 0 (balance t) = placed t ∧ max 0 (-balance t) = max 0 (-path t) := by
  induction t with
  | leaf v =>
    rw [placed,balance,path]
    have := v.cap
    have := v.work
    grind
  | fork v t ih =>
    rw [terminal] at ht
    rw [placed,balance,path,ht.1,sub_zero]
    have eq := clipJoin (fun i => balance (t i)) (fun i => path (t i))
      (fun i => (ih i (ht.2 i)).2) v.work
    have p : ∑ j, placed (t j) = ∑ j, max 0 (balance (t j)) :=
      sum_congr rfl fun j _ => (ih j (ht.2 j)).1.symm
    rw [p]
    exact eq

theorem prefix_optimal (t : Tree) (ht : terminal t) :
    ready t 0 ∧ IsLeast {a | works t 0 a} (placed t) :=
  ⟨readyPrefix t 0 (le_max_left _ _),(prefixPrice t ht).1 ▸ (optimum t).1⟩

end TST.V10.ReserveTree
