module

public import TST.NetworkFlows
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
namespace TST.ReductionError

open Set
variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- 6.10. L'entrée commune est incorporée dans le champ dépendant du temps. -/
theorem projection (π : X → Z) (D : X → X →L[ℝ] Z) (x v : ℝ → X) (z : ℝ → Z)
    (G : ℝ → Z → Z) (L ε T : ℝ)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (v t) t)
    (dp : ∀ t ∈ Icc 0 T, HasFDerivAt π (D (x t)) (x t))
    (dz : ∀ t ∈ Icc 0 T, HasDerivAt z (G t (z t)) t)
    (defect : ∀ t ∈ Ico 0 T, ‖D (x t) (v t) - G t (π (x t))‖ ≤ ε)
    (lip : ∀ t ∈ Ico 0 T, ‖G t (π (x t)) - G t (z t)‖ ≤ L * ‖π (x t) - z t‖) :
    ∀ t ∈ Icc 0 T, ‖π (x t) - z t‖ ≤ gronwallBound ‖π (x 0) - z 0‖ L ε t := by
  let e := fun t => π (x t) - z t
  let w := fun t => D (x t) (v t) - G t (z t)
  have d (t) (ht : t ∈ Icc 0 T) : HasDerivAt e (w t) t :=
    ((dp t ht).comp_hasDerivAt t (dx t ht)).sub (dz t ht)
  have bound (t) (ht : t ∈ Ico 0 T) : ‖w t‖ ≤ L * ‖e t‖ + ε := by
    have h := dist_triangle (D (x t) (v t)) (G t (π (x t))) (G t (z t))
    simp only [dist_eq_norm] at h
    exact h.trans ((add_le_add (defect t ht) (lip t ht)).trans_eq (add_comm _ _))
  intro t ht
  simpa only [sub_zero] using norm_le_gronwallBound_of_norm_deriv_right_le
    (fun s hs => (d s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d s (Ico_subset_Icc_self hs)).hasDerivWithinAt) le_rfl bound t ht

/-- 6.11. Existence locale et localisation de tous les zéros dans la zone D. -/
theorem crossing (D : Set ℝ) (conv : Convex ℝ D) (m n : ℝ → ℝ) (T δ v : ℝ)
    (pos : 0 < v) (nonneg : 0 ≤ δ) (zone : Icc (T - δ/v) (T + δ/v) ⊆ D)
    (cm : ContinuousOn m D) (dm : DifferentiableOn ℝ m (interior D))
    (speed : ∀ t ∈ interior D, deriv m t ≤ -v) (root : m T = 0)
    (cn : ContinuousOn n D) (err : ∀ t ∈ D, |m t - n t| ≤ δ) :
    (∃ t ∈ Icc (T - δ/v) (T + δ/v), n t = 0) ∧
      ∀ t ∈ D, n t = 0 → |t - T| ≤ δ/v := by
  have hp := div_nonneg nonneg pos.le
  have eq := div_mul_cancel₀ δ pos.ne'
  have lo : T - δ/v ≤ T := by linarith
  have hi : T ≤ T + δ/v := by linarith
  have mid := zone ⟨lo, hi⟩
  have left := zone ⟨le_rfl, lo.trans hi⟩
  have right := zone ⟨lo.trans hi, le_rfl⟩
  have slope := conv.image_sub_le_mul_sub_of_deriv_le cm dm speed
  constructor
  · apply intermediate_value_Icc' (lo.trans hi) (cn.mono zone)
    constructor
    · linarith [slope _ mid _ right hi, (abs_le.mp (err _ right)).1]
    · linarith [slope _ left _ mid lo, (abs_le.mp (err _ left)).2]
  · intro t ht zero
    obtain ⟨a,b⟩ := abs_le.mp (err t ht)
    apply (le_div_iff₀ pos).mpr
    rcases le_total t T with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [slope _ ht _ mid h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [slope _ mid _ ht h]

/-- 19.6. À appliquer à chaque instant du contrat. -/
theorem output {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {g : E → F} {L : NNReal} (lip : LipschitzWith L g) {x y : E} {δ : ℝ}
    (err : dist x y ≤ δ) : dist (g x) (g y) ≤ L * δ :=
  (lip.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left err L.coe_nonneg)

theorem guard_margin {E : Type*} [PseudoMetricSpace E] {g : E → ℝ} {L : NNReal}
    (lip : LipschitzWith L g) {x y : E} {δ : ℝ} (err : dist x y ≤ δ)
    (margin : L * δ ≤ g y) : 0 ≤ g x := by
  have h := output lip err
  rw [Real.dist_eq] at h
  linarith [(abs_le.mp h).1]

/-- 19.7. Les deux volumes bruts sont contrôlés séparément. -/
theorem ratio (a b c d r u v : ℝ) (hr : 0 < r) (hb : r ≤ b) (hd : r ≤ d)
    (hc : 0 ≤ c) (hu : |a-c| ≤ u) (hv : |b-d| ≤ v) :
    |a/b - c/d| ≤ u/r + c*v/r^2 := by
  have bp := hr.trans_le hb
  have dp := hr.trans_le hd
  have up := (abs_nonneg _).trans hu
  have vp := (abs_nonneg _).trans hv
  rw [show a/b - c/d = (a-c)/b + c*(d-b)/(b*d) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div, abs_div, abs_mul, abs_mul, abs_of_pos bp, abs_of_pos dp,
    abs_of_nonneg hc, abs_sub_comm d b, pow_two]
  gcongr

end TST.ReductionError
