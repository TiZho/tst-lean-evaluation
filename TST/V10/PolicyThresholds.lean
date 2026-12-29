module

public import TST.V10.Obstruction
public import TST.V10.ReserveRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Trust
open Finset
open scoped Classical

variable {W P Y Z : Type*} [Fintype Y] [Fintype P]
  {B : Y → Finset W} (ne : ∃ y, (B y).Nonempty)

abbrev Visible (B : Y → Finset W) := {y // (B y).Nonempty}

omit [Fintype Y] in
theorem visible_ne (h : ∃ y, (B y).Nonempty) [Fintype (Visible B)] :
    (univ : Finset (Visible B)).Nonempty := by
  obtain ⟨y,hy⟩ := h
  exact ⟨⟨y,hy⟩,mem_univ _⟩

def budget (c : W → P → WithTop ℝ) : WithTop ℝ :=
  univ.sup' (visible_ne ne) fun y => univ.inf fun p =>
    (B y.val).sup' y.property (fun w => c w p)

def latest (l : W → P → WithBot ℝ) : WithBot ℝ :=
  univ.inf' (visible_ne ne) fun y => univ.sup fun p =>
    (B y.val).inf' y.property (fun w => l w p)

variable [Nonempty P]

theorem budget_le (c : W → P → WithTop ℝ) (b : ℝ) :
    budget ne c ≤ ↑b ↔ Wins B (fun w p => c w p ≤ ↑b) := by
  simp only [budget,sup'_le_iff,Finset.inf_le_iff (WithTop.coe_lt_top b),
    mem_univ,true_implies,true_and,possible_iff,Visible,Subtype.forall]

theorem latest_iff (l : W → P → WithBot ℝ) (t : ℝ) :
    (t : WithBot ℝ) ≤ latest ne l ↔ Wins B (fun w p => ↑t ≤ l w p) := by
  simp only [latest,le_inf'_iff,Finset.le_sup_iff (WithBot.bot_lt_coe t),
    mem_univ,true_implies,true_and,possible_iff,Visible,Subtype.forall]

theorem refined_budget {B' : Z → Finset W} [Fintype Z] (ne' : ∃ z, (B' z).Nonempty)
    (refines : ∀ z, (B' z).Nonempty → ∃ y, B' z ⊆ B y)
    (c : W → P → WithTop ℝ) : budget ne' c ≤ budget ne c := by
  generalize he : budget ne c = a
  cases a with
  | top => exact le_top
  | coe b =>
    exact (budget_le ne' c b).mpr (refine_policy refines (fun _ _ => id)
      ((budget_le ne c b).mp he.le))

variable (D : Y → Finset W) (d : W → ℝ) (k : ℝ)
  (existsMsg : ∃ y, (restrict D d k y).Nonempty)

theorem partial_duality (c : W → P → WithTop ℝ) (b : ℝ) :
    budget existsMsg c ≤ ↑b ↔ (k : WithTop ℝ) < margin D d (fun w p => c w p ≤ ↑b) := by
  rw [budget_le,margin_iff]

theorem lost_guarantee (D' : Y → Finset W) (h : ∃ y, (restrict D' d k y).Nonempty)
    (c : W → P → WithTop ℝ) (b : ℝ) :
    (budget existsMsg c ≤ ↑b ∧ (b : WithTop ℝ) < budget h c) ↔
      (margin D' d (fun w p => c w p ≤ ↑b) ≤ ↑k ∧
        (k : WithTop ℝ) < margin D d (fun w p => c w p ≤ ↑b)) := by
  rw [partial_duality,← not_le (a := budget h c),partial_duality,not_lt,and_comm]

/-- Wait with a common delay, or commit immediately without any signal. -/
theorem wait_or_commit {C : Z → Finset W} [Fintype Z] (h : ∃ z, (C z).Nonempty)
    (l : W → P → WithBot ℝ) (τ u : ℝ) :
    ((u : WithBot ℝ) ≤ max (latest h l) (latest ne l + ↑(-τ))) ↔
      Wins C (fun w p => ↑u ≤ l w p) ∨ Wins B (fun w p => ↑(u+τ) ≤ l w p) := by
  rw [le_max_iff,latest_iff,← latest_iff ne]
  apply or_congr_right'
  intro _
  cases latest ne l with
  | bot => simp
  | coe a =>
    rw [← WithBot.coe_add,WithBot.coe_le_coe,WithBot.coe_le_coe]
    constructor <;> intro <;> linarith

omit [Nonempty P] [Fintype P] in
open Frontier in
/-- Specialization of the threshold to a revealed shock (note 05, theorem 5.7). -/
theorem observed_shock {E : Type*} [Fintype E] [DecidableEq E] (s : Finset P)
    (S : P → Finset E) (U : Finset E) (w : E → ℝ) (c : P → ℝ) (b : ℝ)
    (hk : 0 ≤ k) :
    Wins (fun F : shocks U w k => ({F.val} : Finset (Finset E)))
      (fun F p => p ∈ s ∧ Disjoint (S p) (U ∪ F) ∧ c p ≤ b) ↔
      (k : WithTop ℝ) < radius (cheap s c b) S U w := by
  rw [full_info,← duality s c S U w hk b,worst_le]

end TST.V10.Trust
