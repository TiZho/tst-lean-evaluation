module

public import TST.StockAccounting
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
namespace TST.MemoryError

open Set MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Contribution d'un noyau et de son argument retardé. -/
theorem kernel_term {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (K : X →L[ℝ] E) (x : X) {C M γ s : ℝ}
    (decay : ‖K‖ ≤ C * Real.exp (-γ*s)) (hx : ‖x‖ ≤ M) :
    ‖K x‖ ≤ C * M * Real.exp (-γ*s) := by
  calc
    _ ≤ ‖K‖ * ‖x‖ := K.le_opNorm x
    _ ≤ (C * Real.exp (-γ*s)) * M :=
      mul_le_mul decay hx (norm_nonneg _) ((norm_nonneg _).trans decay)
    _ = _ := by ring

/-- 19.1. f et g sont les deux intégrandes sur la même histoire.
Le minimum rend la queue exactement nulle lorsque t ≤ h. -/
theorem residual (f g : ℝ → E) (z : E) (a b γ h t e₀ : ℝ)
    (hp : 0 < γ) (ha : 0 ≤ a + b) (hz : ‖z‖ ≤ e₀)
    (hf : ∀ s ∈ Ioc (min t h) t, ‖f s‖ ≤ a * Real.exp (-γ*s))
    (hg : ∀ s ∈ Ioc (min t h) t, ‖g s‖ ≤ b * Real.exp (-γ*s)) :
    let r := z + (∫ s in min t h..t, f s) + (∫ s in min t h..t, g s)
    let B := e₀ + (a+b)/γ * (Real.exp (-γ * min t h) - Real.exp (-γ*t))
    ‖r‖ ≤ B ∧ B ≤ e₀ + (a+b)/γ * Real.exp (-γ*h) := by
  intro r B
  have tail (w : ℝ → E) (c : ℝ)
      (hw : ∀ s ∈ Ioc (min t h) t, ‖w s‖ ≤ c * Real.exp (-γ*s)) :
      ‖∫ s in min t h..t, w s‖ ≤ c/γ * (Real.exp (-γ * min t h) - Real.exp (-γ*t)) := by
    have ci : Continuous (fun s : ℝ => c * Real.exp (-γ*s)) := by fun_prop
    have d (s : ℝ) : HasDerivAt (fun y => (-c/γ) * Real.exp (-γ*y))
        (c * Real.exp (-γ*s)) s := by
      convert (((hasDerivAt_id s).const_mul (-γ)).exp.const_mul (-c/γ)) using 1 <;>
        first | rfl | (simp only [id_eq]; field_simp)
    refine (intervalIntegral.norm_integral_le_of_norm_le (min_le_left t h)
      (Filter.Eventually.of_forall hw) (ci.intervalIntegrable _ _)).trans_eq ?_
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (ci.intervalIntegrable _ _)]
    ring
  constructor
  · unfold r B
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add hz (tail f a hf))) (tail g b hg)).trans_eq ?_)
    ring
  · unfold B
    gcongr
    rcases le_total t h with ht | ht
    · simp [min_eq_left ht, Real.exp_nonneg]
    · rw [min_eq_right ht]
      linarith [Real.exp_pos (-γ*t)]

theorem omitted (f : ℝ → E) (h t : ℝ)
    (i : IntervalIntegrable f volume 0 (min t h))
    (j : IntervalIntegrable f volume (min t h) t) :
    (∫ s in 0..t, f s) - (∫ s in 0..min t h, f s) = ∫ s in min t h..t, f s := by
  rw [← intervalIntegral.integral_add_adjacent_intervals i j, add_sub_cancel_left]

/-- 19.2. Une queue constante ne décroît pas. -/
theorem constant_tail (h t : ℝ) :
    (∫ _ in min t h..t, (1 : ℝ)) = max (t-h) 0 := by
  rcases le_total t h with ht | ht
  · simp [min_eq_left ht, max_eq_right (sub_nonpos.mpr ht)]
  · simp [min_eq_right ht, max_eq_left (sub_nonneg.mpr ht)]

/-- Complément. Le budget exponentiel porte sur la sortie locale,
après propagation du résidu. La fenêtre suffit pour ce certificat. -/
theorem loop_window (A γ η g h localErr e : ℝ) (ha : 0 < A) (hp : 0 < γ)
    (margin : 0 < η) (stable : g < 1)
    (decay : localErr ≤ A * Real.exp (-γ*h)) (loop : e ≤ localErr + g*e)
    (window : max 0 (Real.log (A / (η*(1-g))) / γ) ≤ h) : e ≤ η := by
  have slack : 0 < 1-g := sub_pos.mpr stable
  have b := (div_le_iff₀ hp).mp ((le_max_right _ _).trans window)
  have expBound := Real.exp_le_exp.mpr b
  rw [Real.exp_log (div_pos ha (mul_pos margin slack)), mul_comm h γ] at expBound
  have bound := (div_le_iff₀ (mul_pos margin slack)).mp expBound
  have small : A * Real.exp (-γ*h) ≤ η*(1-g) := by
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    simpa only [mul_comm] using bound
  apply le_of_mul_le_mul_right _ slack
  linarith

end TST.MemoryError
