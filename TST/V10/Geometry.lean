module

public import TST.V10.Rupture
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.V10.Network
open Finset

variable {I : Type*} [Fintype I] {q b d u v w : I → ℝ} {W : I → I → ℝ}
  {α β s t θ : ℝ}

omit [Fintype I] in
/-- The reciprocal law gives precisely the scalar Bregman remainder. -/
theorem reciprocal_remainder (a : ℝ) (hs : 0 < s) (ht : 0 < t) :
    a / s - a / t - (-a / t^2) * (s - t) = a / s * (1 - s / t)^2 := by
  field_simp
  ring

/-- Note 02A, theorem B for p = r = 1. Scaling is reversible at every
charge, even before proving existence of a greatest feasible charge. -/
theorem scale_iff (ha : 0 < α) (hb : 0 < β) :
    feasible q (fun i j => β * W i j) (fun i => α * b i) (α^2 / β * s) ↔
      feasible q W b s := by
  have scale (x : I → ℝ) (i : I) :
      cost q (fun i j => β * W i j) (α^2 / β * s) (fun j => α / β * x j) i =
        α * cost q W s x i := by
    unfold cost
    rw [mul_add α, mul_sum]
    congr 1
    · simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
      field_simp
    · apply sum_congr rfl
      intro j _
      field_simp
  have pos := div_pos ha hb
  constructor
  · rintro ⟨x, hx, bound⟩
    refine ⟨fun j => x j / (α / β), fun j => div_pos (hx j) pos, fun i => ?_⟩
    apply le_of_mul_le_mul_left _ ha
    rw [← scale]
    simpa only [mul_div_cancel₀ _ pos.ne'] using bound i
  · rintro ⟨x, hx, bound⟩
    exact ⟨fun j => α / β * x j, fun j => mul_pos pos (hx j), fun i =>
      (scale x i).trans_le (mul_le_mul_of_nonneg_left (bound i) ha.le)⟩

theorem charge_scale (ha : 0 < α) (hb : 0 < β)
    (best : IsGreatest {r | feasible q W b r} s) :
    IsGreatest {r | feasible q (fun i j => β * W i j) (fun i => α * b i) r}
      (α^2 / β * s) := by
  refine ⟨(scale_iff ha hb).mpr best.1, ?_⟩
  intro r hr
  have pos := div_pos (pow_pos ha 2) hb
  apply (div_le_iff₀' pos).mp
  apply best.2
  apply (scale_iff ha hb).mp
  rw [mul_div_cancel₀ _ pos.ne']
  exact hr

def mix (θ : ℝ) (b d : I → ℝ) (i : I) := θ * b i + (1 - θ) * d i

omit [Fintype I] in
theorem perspective (x y : ℝ) (hs : 0 < s) (ht : 0 < t) (hθ : 0 ≤ θ) (h1 : θ ≤ 1) :
    (θ * x + (1 - θ) * y)^2 / (θ * s + (1 - θ) * t) ≤
      θ * (x^2 / s) + (1 - θ) * (y^2 / t) := by
  have hp : 0 < θ * s + (1 - θ) * t := by
    rcases hθ.eq_or_lt with eq | pos
    · simpa [← eq] using ht
    · exact add_pos_of_pos_of_nonneg (mul_pos pos hs) (mul_nonneg (sub_nonneg.mpr h1) ht.le)
  rw [div_le_iff₀ hp]
  field_simp
  linarith only [mul_nonneg (mul_nonneg hθ (sub_nonneg.mpr h1)) (sq_nonneg (x*t-y*s))]

/-- Mixing witnesses also preserves any common coordinatewise deadline. -/
theorem mix_cost (x y : ℝ) (hq : 0 ≤ q) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (hθ : 0 ≤ θ) (h1 : θ ≤ 1) :
    cost q W ((θ*x + (1-θ)*y)^2) (mix θ u v) ≤
      mix θ (cost q W (x^2) u) (cost q W (y^2) v) := by
  intro i
  have bound := mul_le_mul_of_nonneg_left (perspective x y (hu i) (hv i) hθ h1) (hq i)
  simp only [mix, cost, mul_add, mul_sum]
  have eq : ∑ j, (W i j * (θ * u j) + W i j * ((1-θ) * v j)) =
      ∑ j, (θ * (W i j * u j) + (1-θ) * (W i j * v j)) := by
    apply sum_congr rfl
    intro j _
    ring
  rw [eq, sum_add_distrib]
  simp only [div_eq_mul_inv] at bound ⊢
  linarith only [bound]

/-- Concavity of the square root of the attained threshold. Only the two
endpoint witnesses and the upper bound at their mixture are needed. -/
theorem sqrt_concave (hq : 0 ≤ q) (hs : 0 ≤ s) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    (left : feasible q W b s) (right : feasible q W d t) {r : ℝ}
    (upper : ∀ z, feasible q W (mix θ b d) z → z ≤ r) :
    θ * Real.sqrt s + (1-θ) * Real.sqrt t ≤ Real.sqrt r := by
  obtain ⟨x, hx, lx⟩ := left
  obtain ⟨y, hy, ly⟩ := right
  apply Real.le_sqrt_of_sq_le
  apply upper
  refine ⟨mix θ x y, fun i => ?_, ?_⟩
  · unfold mix
    rcases hθ.eq_or_lt with eq | pos
    · simpa [← eq] using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos pos (hx i))
        (mul_nonneg (sub_nonneg.mpr h1) (hy i).le)
  · have le := mix_cost (W := W) (Real.sqrt s) (Real.sqrt t) hq hx hy hθ h1
    rw [Real.sq_sqrt hs, Real.sq_sqrt ht] at le
    exact le.trans fun i => add_le_add (mul_le_mul_of_nonneg_left (lx i) hθ)
      (mul_le_mul_of_nonneg_left (ly i) (sub_nonneg.mpr h1))


/-- b = s h(u), with s the square root of the charge and u the normalized time. -/
def Profile (q : I → ℝ) (W : I → I → ℝ) (b : I → ℝ) (s : ℝ) (u : I → ℝ) : Prop :=
  ∀ i, b i = s * cost q W 1 u i

variable {y : I → ℝ} {r : ℝ}

theorem profile_feasible (hu : ∀ i, 0 < u i) (hs : 0 < s) (p : Profile q W b s u) :
    feasible q W b (s^2) := by
  have f : feasible q W (cost q W 1 u) 1 := ⟨u, hu, le_rfl⟩
  have scaled := (scale_iff hs zero_lt_one).mpr f
  rw [show b = fun i => s * cost q W 1 u i from funext p]
  simpa only [one_mul, div_one, mul_one] using scaled

theorem profile_weight (p : Profile q W b s u) (w : I → ℝ) :
    weighted w b = s * weighted w (cost q W 1 u) := by
  unfold weighted
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [p i, mul_left_comm]

/-- Note 02A, equation (5). The supporting weights are normalized at y. -/
theorem support_gap (hu : ∀ i, 0 < u i) (hy : ∀ i, 0 < y i)
    (stat : Stationary w q W 1 y) (norm : weighted w (cost q W 1 y) = 1)
    (left : Profile q W b s u) :
    weighted w b - s = s * gap w q u y := by
  have eq := weighted_difference stat hu hy 1
  rw [norm, sub_self, zero_mul, zero_add, one_mul] at eq
  rw [profile_weight left, ← eq]
  ring

/-- Note 02A, theorem D, equation (6), for the reciprocal network.
Only the supporting weights of the mixture enter the identity. -/
theorem jensen_gap (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hy : ∀ i, 0 < y i)
    (stat : Stationary w q W 1 y) (norm : weighted w (cost q W 1 y) = 1)
    (left : Profile q W b s u) (right : Profile q W d t v)
    (mid : Profile q W (mix θ b d) r y) :
    r - (θ*s + (1-θ)*t) = θ*s * gap w q u y + (1-θ)*t * gap w q v y := by
  have midval := profile_weight mid w
  rw [norm, mul_one] at midval
  have linear : weighted w (mix θ b d) = θ * weighted w b + (1-θ) * weighted w d := by
    simp only [weighted, mix, mul_add, mul_sum, sum_add_distrib, mul_left_comm]
  rw [linear] at midval
  linarith only [midval, congrArg (θ * ·) (support_gap hu hy stat norm left),
    congrArg ((1-θ) * ·) (support_gap hv hy stat norm right)]

/-- Equality in concavity is equivalent to identical normalized capacities.
For the reverse implication the first endpoint must itself be optimal. -/
theorem jensen_eq_iff (hw : ∀ i, 0 < w i) (hq : ∀ i, 0 < q i)
    (hs : 0 < s) (ht : 0 < t) (hr : 0 < r) (hθ : 0 < θ) (h1 : θ < 1)
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hy : ∀ i, 0 < y i)
    (stat : Stationary w q W 1 y) (norm : weighted w (cost q W 1 y) = 1)
    (left : Profile q W b s u) (right : Profile q W d t v)
    (mid : Profile q W (mix θ b d) r y)
    (best : IsGreatest {z | feasible q W b z} (s^2)) :
    r = θ*s + (1-θ)*t ↔ ∀ i, b i / s = d i / t := by
  have a := mul_pos hθ hs
  have e := mul_pos (sub_pos.mpr h1) ht
  have eq := jensen_gap hu hv hy stat norm left right mid
  have l := mul_nonneg a.le (gap_nonneg hw hq hu y)
  have m := mul_nonneg e.le (gap_nonneg hw hq hv y)
  constructor
  · intro same
    have lu : u = y := (gap_zero_iff hw hq hu hy).mp
      ((mul_eq_zero.mp (show θ*s * gap w q u y = 0 by linarith)).resolve_left a.ne')
    have rv : v = y := (gap_zero_iff hw hq hv hy).mp
      ((mul_eq_zero.mp (show (1-θ)*t * gap w q v y = 0 by linarith)).resolve_left e.ne')
    intro i
    rw [left i, right i, lu, rv, mul_div_cancel_left₀ _ hs.ne', mul_div_cancel_left₀ _ ht.ne']
  · intro same
    let L := θ*s + (1-θ)*t
    have pos : 0 < L := add_pos a e
    have alt : Profile q W b (r/L*s) y := by
      intro i
      have mval := mid i
      unfold mix at mval
      have prop := (div_eq_div_iff hs.ne' ht.ne').mp (same i)
      apply mul_right_cancel₀ pos.ne'
      calc
        b i * L = (θ * b i + (1 - θ) * d i) * s := by
          unfold L
          linarith only [congrArg ((1-θ) * ·) prop]
        _ = _ := by rw [mval]; field_simp
    have upper : (r/L*s)^2 ≤ s^2 := best.2 (profile_feasible hy (mul_pos (div_pos hr pos) hs) alt)
    apply le_antisymm _ (by linarith)
    by_contra! gt
    have more := (one_lt_div pos).mpr gt
    have strict := lt_mul_of_one_lt_left hs more
    nlinarith

end TST.V10.Network
