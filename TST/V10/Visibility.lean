module

public import TST.V10.Priority
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Road
open Finset

variable {v a d x z η : ℝ}

def deadline (v a d h : ℝ) := d/v - v/(2*a) - h

/-- Equation (1) under constant deceleration after a fixed delay. -/
theorem stop_iff (hv : 0 < v) (ha : 0 < a) (r h c δ : ℝ) :
    v*(r+h+c+δ) + v^2/(2*a) ≤ d ↔ r+c+δ ≤ deadline v a d h := by
  unfold deadline
  field_simp
  constructor <;> intro H <;> linarith

/-- The sensor ray is parameterized by height y. Only the open interior
of [10,15] × [2,3] occludes it. Tangency is allowed. -/
def blocked (x d : ℝ) :=
  ∃ y ∈ Set.Ioo (2 : ℝ) 3, x+(d-x)*y/4 ∈ Set.Ioo (10 : ℝ) 15

theorem blocked_iff (hx : 0 ≤ x) (hi : x ≤ 9) (hd : 21 ≤ d) :
    blocked x d ↔ x < 30-d := by
  constructor
  · rintro ⟨y,⟨lo,_⟩,_,right⟩
    nlinarith [mul_nonneg (show 0 ≤ d-x by linarith) (sub_nonneg.mpr lo.le)]
  · intro h
    let ε := (30-d-x)/(d-x)
    have pos : 0 < d-x := by linarith
    have ep : 0 < ε := div_pos (by linarith) pos
    have small : ε < 1 := (div_lt_iff₀ pos).mpr (by linarith)
    have eq : (d-x)*ε = 30-d-x := mul_div_cancel₀ _ pos.ne'
    refine ⟨2+ε,⟨by linarith, by linarith⟩,?_,?_⟩ <;> linarith

def reserve (v a d h c ℓ R p : ℝ) :=
  deadline v a d h - min (ℓ/v) (R/v+p) - c

/-- Reduction of (2) to the nearest stop line for a common presence bit. -/
theorem nearest {f : ℝ} (hv : 0 < v) (order : d ≤ f) (a h c ℓ R p : ℝ) :
    Observation.presence (deadline v a d h) (deadline v a f h)
      (ℓ/v) c p (R/v) = reserve v a d h c ℓ R p := by
  have le : deadline v a d h ≤ deadline v a f h :=
    sub_le_sub_right (sub_le_sub_right (div_le_div_of_nonneg_right order hv.le) _) _
  unfold Observation.presence reserve
  rw [Observation.pair_eq, min_eq_left (sub_le_sub_right le _)]

/-- Theorem 4.6, equation (8). -/
theorem compensation (v a d h c ℓ R p m : ℝ) :
    m ≤ reserve v a d h c ℓ R p ↔
      h+c+m ≤ (d-ℓ)/v - v/(2*a) ∨ h+c+m+p ≤ (d-R)/v - v/(2*a) := by
  unfold reserve deadline
  rw [sub_div, sub_div, min_def]
  split <;> constructor <;> intro H <;> first | left; linarith | right; linarith | rcases H with H|H <;> linarith

def limit (a z η : ℝ) := Real.sqrt (a^2*η^2+2*a*z)-a*η

theorem speed_bound (hv : 0 < v) (ha : 0 < a) (he : 0 ≤ η) :
    η ≤ z/v - v/(2*a) ↔ v ≤ limit a z η := by
  have pos := add_pos_of_pos_of_nonneg hv (mul_nonneg ha.le he)
  unfold limit
  have root : v + a * η ≤ Real.sqrt (a^2*η^2+2*a*z) ↔
      (v+a*η)^2 ≤ a^2*η^2+2*a*z := by
    refine ⟨fun h => ?_, Real.le_sqrt_of_sq_le⟩
    have g := Real.sqrt_pos.mp (pos.trans_le h)
    exact (pow_le_pow_left₀ pos.le h 2).trans_eq (Real.sq_sqrt g.le)
  rw [le_sub_iff_add_le, le_sub_iff_add_le, root]
  field_simp
  constructor <;> intro h <;> linarith

theorem feasible_speed (hv : 0 < v) (ha : 0 < a) {h c m p : ℝ}
    (hk : 0 ≤ h+c+m) (hp : 0 ≤ p) (d ℓ R : ℝ) :
    m ≤ reserve v a d h c ℓ R p ↔
      v ≤ max (limit a (d-ℓ) (h+c+m)) (limit a (d-R) (h+c+m+p)) := by
  rw [compensation, speed_bound hv ha hk, speed_bound hv ha (add_nonneg hk hp),le_max_iff]

theorem both_visible {ε : ℝ} (he : ε ∈ Set.Icc (0:ℝ) 1) (hx : x ∈ Set.Icc (0:ℝ) 9) :
    (¬ blocked x (22-ε) ∧ ¬ blocked x 28) ↔ 8+ε ≤ x := by
  rw [blocked_iff hx.1 hx.2 (by linarith [he.2]),blocked_iff hx.1 hx.2 (by norm_num)]
  constructor
  · intro h
    linarith [h.1]
  · intro h
    constructor <;> linarith [he.1]

theorem speed_example (hv : 0 < v) :
    0 ≤ reserve v 5 22 (1/5) (1/10) 14 8 (3/10) ↔ v ≤ Real.sqrt 149 - 3 := by
  rw [compensation]
  have equivalence : v ≤ Real.sqrt 149 - 3 ↔ (v+3)^2 ≤ 149 := by
    rw [le_sub_iff_add_le]
    exact ⟨fun h => (pow_le_pow_left₀ (by linarith) h 2).trans_eq (Real.sq_sqrt (by norm_num)),
      Real.le_sqrt_of_sq_le⟩
  rw [equivalence]
  field_simp
  constructor
  · rintro (a|a) <;> nlinarith
  · intro h
    right
    linarith

theorem later_better :
    8/(10:ℝ)+3/10 < 8/9+3/10 ∧
    reserve 10 5 22 (1/5) (1/10) 14 8 (3/10) = -1/5 ∧
    reserve 9 5 22 (1/5) (1/10) 14 8 (3/10) = 1/18 := by
  norm_num [reserve, deadline, min_def]

theorem sensitivity {ε : ℝ} (h : ε ∈ Set.Icc (0:ℝ) 1) :
    let M := reserve 9 5 (22-ε) (1/5) (1/10) 14 (8+ε) (3/10)
    M = 1/18 - 2*ε/9 ∧ (0 ≤ M ↔ ε ≤ 1/4) ∧
    (0 ≤ reserve 9 5 (22-ε) (1/5) (1/10) 14 8 (3/10) ↔ ε ≤ 1/2) := by
  dsimp only [reserve, deadline]
  rw [min_eq_right (by linarith [h.2] : (8+ε)/9+3/10 ≤ 14/9),
      min_eq_right (by norm_num : (8:ℝ)/9+3/10 ≤ 14/9)]
  exact ⟨by linarith, by constructor <;> intro H <;> linarith,
    by constructor <;> intro H <;> linarith⟩

end TST.V10.Road
