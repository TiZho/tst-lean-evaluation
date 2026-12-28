module

public import TST.V10.GridLoss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Grid
open Finset
open scoped Classical


/-- All four quantities are real and independently dispatchable within their caps. -/
def dispatch (F : Finset Part) (m z : ℝ) :=
  ∃ a b c d : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 6/5 ∧ 0 ≤ c ∧ c ≤ 7/5 ∧
    0 ≤ d ∧ d ≤ 8/5 ∧ (0 ∈ F → a = 0) ∧ (1 ∈ F ∨ 4 ∈ F → b = 0) ∧
    (2 ∈ F ∨ 4 ∈ F → c = 0) ∧ (3 ∈ F → d = 0) ∧
    a+b+c+d = m ∧ 10*a+11*b+12*c+50*d ≤ z

def base (m : ℝ) := 11*m - min m 1
def secure (m : ℝ) := max (11*m) (50*m - 40 * min m 1)

variable {m z : ℝ}

theorem split_nominal (lo : 0 ≤ m) (hi : m ≤ 6/5) :
    dispatch ∅ m z ↔ base m ≤ z := by
  constructor
  · rintro ⟨a,b,c,d,ha,ua,hb,ub,hc,uc,hd,ud,_,_,_,_,bal,h⟩
    unfold base
    linarith [le_min (show a ≤ m by linarith) ua]
  · intro h
    refine ⟨min m 1,m-min m 1,0,0,?_⟩
    simp
    unfold base at h
    rcases le_total m 1 with hm|hm
    · rw [min_eq_left hm] at *
      repeat' apply And.intro
      all_goals linarith
    · rw [min_eq_right hm] at *
      repeat' apply And.intro
      all_goals linarith

theorem split_secure (lo : 0 ≤ m) (hi : m ≤ 6/5) :
    (∀ F : Finset Part, F.card ≤ 1 → dispatch F m z) ↔ secure m ≤ z := by
  rw [secure,max_le_iff]
  constructor
  · intro ok
    constructor
    · obtain ⟨a,b,c,d,ha,ua,hb,ub,hc,uc,hd,ud,h0,_,_,_,bal,h⟩ := ok {0} (by simp)
      linarith [h0 (by simp)]
    · obtain ⟨a,b,c,d,ha,ua,hb,ub,hc,uc,hd,ud,_,h1,h2,_,bal,h⟩ := ok {4} (by simp)
      linarith [h1 (Or.inr (by simp)),h2 (Or.inr (by simp)),le_min (show a ≤ m by linarith) ua]
  · rintro ⟨h1,h2⟩ F hf
    by_cases h : 1 ∈ F ∨ 4 ∈ F
    · have h0 : 0 ∉ F := by
        intro a
        rcases h with b|b <;> have := card_le_one.mp hf _ a _ b <;> norm_num at this
      have h3 : 3 ∉ F := by
        intro a
        rcases h with b|b <;> have := card_le_one.mp hf _ a _ b <;> norm_num at this
      refine ⟨min m 1,0,0,m-min m 1,?_⟩
      simp [h0,h3]
      rcases le_total m 1 with hm|hm
      · rw [min_eq_left hm] at *
        repeat' apply And.intro
        all_goals linarith
      · rw [min_eq_right hm] at *
        repeat' apply And.intro
        all_goals linarith
    · refine ⟨0,m,0,0,?_⟩
      simp [h]
      repeat' apply And.intro
      all_goals linarith

theorem no_jump : Continuous base ∧ Continuous secure ∧ base 1 = 10 ∧ secure 1 = 11 := by
  have a : Continuous (fun x : ℝ => min x 1) := continuous_id.inf continuous_const
  have b : Continuous (fun x : ℝ => 11*x) := continuous_const.mul continuous_id
  exact ⟨b.sub a,b.sup ((continuous_const.mul continuous_id).sub (continuous_const.mul a)),
    by norm_num [base],by norm_num [secure,max_def]⟩

theorem split_cost {ε : ℝ} (h : 0 ≤ ε) :
    base (1+ε) = 10+11*ε ∧ secure (1+ε) = max (11+11*ε) (10+50*ε) ∧
    (11+11*ε ≤ 10+50*ε ↔ 1/39 ≤ ε) := by
  unfold base secure
  rw [min_eq_right (by linarith : 1 ≤ 1+ε)]
  exact ⟨by linarith,congrArg₂ max (by linarith) (by linarith),by constructor <;> intro <;> linarith⟩

end TST.V10.Grid
