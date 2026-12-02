module

public import TST.ContractionError
public import TST.PerronRadius
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
namespace TST.Degradation
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

/-- 9.4. Prendre l = (α − 1) P_res pour le bilan instantané. -/
theorem load (L C : ℝ → ℝ) (l c t : ℝ) (dl : HasDerivAt L l t)
    (dc : HasDerivAt C c t) (pos : 0 < C t) :
    HasDerivAt (fun s => L s / C s) (l / C t - L t / C t * (c / C t)) t := by
  convert dl.div dc pos.ne' using 1
  field_simp

/-- 9.7. Intégration de la loi de dommage. -/
theorem exposure (d χ : ℝ → ℝ) (k p b T : ℝ)
    (law : ∀ t ∈ uIcc 0 T, HasDerivAt d (k * (max (χ t - b) 0)^p) t)
    (int : IntervalIntegrable (fun t => (max (χ t - b) 0)^p) volume 0 T) :
    d T - d 0 = k * ∫ t in 0..T, (max (χ t - b) 0)^p := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt law (int.const_mul k),
    intervalIntegral.integral_const_mul]

theorem different_capacity (C k d u v : ℝ) (hc : 0 < C) (hk : 0 < k) (ne : u ≠ v) :
    C * Real.exp (-(d+k*u)) ≠ C * Real.exp (-(d+k*v)) := by
  intro eq
  have h := Real.exp_injective (mul_left_cancel₀ hc.ne' eq)
  exact ne (mul_left_cancel₀ hk.ne' (by linarith))

open Matrix PerronRadius

/-- 9.8. Le rayon est celui du spectre complexe, comme au chapitre 5. -/
theorem coupling (a b c d : ℝ) (ha : a < 1) (hb : b < 1)
    (pos : GraphSpectrum.Nonnegative !![a,c;d,b]) :
    rho !![a,c;d,b] < 1 ↔ c*d < (1-a)*(1-b) := by
  let M := !![a,c;d,b]
  have eig (t : ℝ) : t ∈ spectrum ℝ M ↔ (t-a)*(t-b) = c*d := by
    rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, eval_charpoly, det_fin_two]
    simp [M, sub_eq_zero]
  have actual := (eig _).mp (mem_real_spectrum M pos)
  change rho M < 1 ↔ _
  constructor
  · intro h
    have other : a+b-rho M ≤ rho M := eigen_le_rho M ((eig _).mpr (by nlinarith))
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < 1-(a+b-rho M) by linarith)]
  · intro h
    by_contra! bad
    have := mul_le_mul (sub_le_sub_right bad a) (sub_le_sub_right bad b)
      (sub_nonneg.mpr hb.le) (show 0 ≤ rho M-a by linarith)
    linarith

end TST.Degradation
