module

public import TST.V10.LoopPreparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.V10.TwoSites

/-- A single scenario with equal stocks and one unit of preparation. -/
def unitBudget (b s : ℝ) :=
  ∃ a ∈ Set.Icc 0 b, ∃ e ∈ Set.Icc 0 b,
    raw {()} (fun _ => s) (fun _ => s) 1 1 b a e ≤ 1

def preparedRoot (b : ℝ) := (b+1/b)/2

variable {b s : ℝ}

theorem unitBudget_iff :
    unitBudget b s ↔ ∃ x ∈ Set.Icc 0 b, max (s-x^2) 0 + max (s-(b-x)^2) 0 ≤ 1 := by
  constructor
  · rintro ⟨a,ha,e,he,h⟩
    obtain ⟨x,hx,le⟩ := dominate zero_lt_one zero_lt_one ha he {()} (fun _ => s) (fun _ => s)
    exact ⟨x,hx,by simpa only [loss, Finset.sum_singleton, deficit, div_one] using le.trans h⟩
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,b-x,⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩,?_⟩
    simpa only [diagonal,loss, Finset.sum_singleton, deficit, div_one] using h

/-- The diagonal announcement covers the claimed threshold. For the upper
bound, split the interval at the two symmetric optimal announcements. -/
theorem prepared_max (hb : 1 < b) :
    IsGreatest {s | unitBudget b s} (preparedRoot b ^ 2) := by
  let y := preparedRoot b
  have pos : 0 < b := by linarith
  have inv : 1/b ≤ b := (div_le_iff₀ pos).mpr (by nlinarith)
  have hy : 0 ≤ y := by unfold y preparedRoot; linarith [one_div_pos.mpr pos]
  have hi : y ≤ b := by unfold y preparedRoot; linarith
  have eq : y^2-(b-y)^2 = 1 := by
    unfold y preparedRoot
    field_simp
    ring
  constructor
  · refine unitBudget_iff.mpr ⟨y,⟨hy,hi⟩,?_⟩
    change max (y^2-y^2) 0 + max (y^2-(b-y)^2) 0 ≤ 1
    rw [eq, sub_self, max_self, zero_add, max_eq_left zero_le_one]
  · intro s hs
    obtain ⟨x,⟨lo,up⟩,bound⟩ := unitBudget_iff.mp hs
    change s ≤ y^2
    have l := le_max_left (s-x^2) (0 : ℝ)
    have r := le_max_left (s-(b-x)^2) (0 : ℝ)
    rcases le_total y x with h | h
    · have u : (b-x)^2 ≤ (b-y)^2 := by nlinarith
      linarith only [bound,r,eq,u,le_max_right (s-x^2) (0 : ℝ)]
    rcases le_total x (b-y) with j | j
    · have u : x^2 ≤ (b-y)^2 := by nlinarith
      linarith only [bound,l,eq,u,le_max_right (s-(b-x)^2) (0 : ℝ)]
    linarith only [bound,l,r,eq,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr j)]

theorem prepared_root (hb : 1 < b) {s : ℝ} (best : IsGreatest {s | unitBudget b s} s) :
    Real.sqrt s = preparedRoot b := by
  rw [best.unique (prepared_max hb), Real.sqrt_sq]
  unfold preparedRoot
  linarith [one_div_pos.mpr (show 0 < b by linarith)]

theorem prepared_strict_convex {a c θ : ℝ} (ha : 1 < a) (hc : 1 < c) (diff : a ≠ c)
    (ht : 0 < θ) (hu : θ < 1) :
    preparedRoot (θ*a+(1-θ)*c) < θ*preparedRoot a+(1-θ)*preparedRoot c := by
  have pa : 0 < a := by linarith
  have pc : 0 < c := by linarith
  have pu := sub_pos.mpr hu
  have pm := add_pos (mul_pos ht pa) (mul_pos pu pc)
  have identity : θ*preparedRoot a+(1-θ)*preparedRoot c - preparedRoot (θ*a+(1-θ)*c) =
      θ*(1-θ)*(a-c)^2 / (2*a*c*(θ*a+(1-θ)*c)) := by
    unfold preparedRoot
    field_simp
    ring
  rw [← sub_pos, identity]
  exact div_pos (mul_pos (mul_pos ht pu) (sq_pos_of_ne_zero (sub_ne_zero.mpr diff)))
    (mul_pos (mul_pos (mul_pos (by norm_num) pa) pc) pm)

theorem midpoint_loss : (preparedRoot 2 + preparedRoot 4)/2 - preparedRoot 3 = 1/48 := by
  norm_num [preparedRoot]

end TST.V10.TwoSites
