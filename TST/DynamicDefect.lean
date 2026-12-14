module

public import TST.ScaleCovariance
public import TST.ReductionError
public import TST.ContractionError
import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace TST.Interaction
open Set Filter Scaling
open scoped RealInnerProductSpace Topology

variable {X Y U V : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] {T L ε a : ℝ}

section Normalization
variable [NormedSpace ℝ X] {D : X ≃L[ℝ] Y} {P : U → V} {u : ℝ → U}
  {F : X → U → X} {G : Y → V → Y} {y : ℝ → Y}

def normalized (D : X ≃L[ℝ] Y) (a : ℝ) (y : ℝ → Y) (s : ℝ) := D.symm (y (s / a))

def pullback (D : X ≃L[ℝ] Y) (P : U → V) (a : ℝ) (G : Y → V → Y) (z : X) (v : U) :=
  a⁻¹ • D.symm (G (D z) (P v))

theorem no_defect (ha : 0 < a) (z : X) (v : U) :
    pullback D P a G z v = F z v ↔ G (D z) (P v) = a • D (F z v) := by
  constructor
  · intro eq
    rw [← eq, pullback, map_smul, D.apply_symm_apply, smul_inv_smul₀ ha.ne']
  · intro eq
    rw [pullback, eq, map_smul, D.symm_apply_apply, inv_smul_smul₀ ha.ne']

/-- The measured field is pulled back on the reference clock, with the
same normalized input as the comparison solution. -/
theorem normalized_motion (D : X ≃L[ℝ] Y) (ha : 0 < a)
    (dy : ∀ t ∈ Icc 0 (T / a), HasDerivAt y (G (y t) (transform P a u t)) t) :
    ∀ s ∈ Icc 0 T, HasDerivAt (normalized D a y)
      (pullback D P a G (normalized D a y s) (u s)) s := by
  intro s hs
  have mem : s / a ∈ Icc 0 (T / a) :=
    ⟨div_nonneg hs.1 ha.le, div_le_div_of_nonneg_right hs.2 ha.le⟩
  have d := dy _ mem
  rw [transform_time P ha] at d
  have clk : HasDerivAt (fun t => t / a) a⁻¹ s := by
    simpa only [one_div] using (hasDerivAt_id' s).div_const a
  have result := D.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (d.scomp s clk)
  simpa only [normalized, pullback, D.apply_symm_apply, map_smul,
    ContinuousLinearEquiv.coe_coe, Function.comp_def] using! result

/-- 35.2. The hypotheses are only needed along the two compared trajectories.
Domain containment is a premise, never a consequence of this estimate. -/
theorem lipschitz_budget (ha : 0 < a) (hL : 0 ≤ L) {x : ℝ → X}
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (F (x t) (u t)) t)
    (dy : ∀ t ∈ Icc 0 (T / a), HasDerivAt y (G (y t) (transform P a u t)) t)
    (err : ∀ t ∈ Ico 0 T,
      ‖pullback D P a G (normalized D a y t) (u t) - F (normalized D a y t) (u t)‖ ≤ ε)
    (lip : ∀ t ∈ Ico 0 T, ‖F (normalized D a y t) (u t) - F (x t) (u t)‖ ≤
      L * ‖normalized D a y t - x t‖) :
    ∀ t ∈ Icc 0 T, ‖normalized D a y t - x t‖ ≤
      Real.exp (L * t) * ‖normalized D a y 0 - x 0‖ +
        if 0 < L then ε * (Real.exp (L * t) - 1) / L else ε * t := by
  intro t ht
  have est := ReductionError.projection id (fun _ => ContinuousLinearMap.id ℝ X)
    (normalized D a y) (fun s => pullback D P a G (normalized D a y s) (u s))
    x (fun s z => F z (u s)) L ε T (normalized_motion D ha dy)
    (fun _ _ => hasFDerivAt_id _) dx err lip t ht
  apply est.trans_eq
  rcases hL.eq_or_lt with z | pos
  · subst L
    simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 pos.ne', ite_eq_left pos]
    simp only [id_eq]
    ring

end Normalization

section Contracting
variable [InnerProductSpace ℝ X] {γ : ℝ} {x z : ℝ → X} {F G : ℝ → X → X}

/-- Direct one-sided bound on F. No Jacobian or differentiability of F
in the state variable is required. G can be the normalized field above. -/
theorem contracting_budget (pos : 0 < γ)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (F t (x t)) t)
    (dz : ∀ t ∈ Icc 0 T, HasDerivAt z (G t (z t)) t)
    (err : ∀ t ∈ Ico 0 T, ‖G t (z t) - F t (z t)‖ ≤ ε)
    (diss : ∀ t ∈ Ico 0 T,
      ⟪z t - x t, F t (z t) - F t (x t)⟫ ≤ -γ * ‖z t - x t‖^2) :
    ∀ t ∈ Icc 0 T, ‖z t - x t‖ ≤ Real.exp (-γ * t) * ‖z 0 - x 0‖ +
      ε * (1 - Real.exp (-γ * t)) / γ := by
  let e (t : ℝ) := z t - x t
  let w (t : ℝ) := G t (z t) - F t (x t)
  have diff (t) (ht : t ∈ Icc 0 T) : HasDerivAt e (w t) t := (dz t ht).sub (dx t ht)
  have slope (t) (ht : t ∈ Ico 0 T) (r : ℝ) (hr : -γ * ‖e t‖ + ε < r) :
      ∃ᶠ s in 𝓝[>] t, (s-t)⁻¹ * (‖e s‖ - ‖e t‖) < r := by
    have d := diff t (Ico_subset_Icc_self ht)
    by_cases zero : e t = 0
    · apply d.hasDerivWithinAt.liminf_right_slope_norm_le
      have eq := sub_eq_zero.mp zero
      change z t = x t at eq
      simpa only [w, ← eq] using (err t ht).trans_lt (by simpa [zero] using hr)
    · have h := norm_pos_iff.mpr zero
      have dn := d.norm_sq.sqrt (pow_ne_zero 2 h.ne')
      simp only [Real.sqrt_sq (norm_nonneg _)] at dn
      apply dn.hasDerivWithinAt.liminf_right_slope_le
      refine lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mpr ?_) hr
      have extra := (real_inner_le_norm (e t) (G t (z t) - F t (z t))).trans
        (mul_le_mul_of_nonneg_left (err t ht) h.le)
      rw [show w t = (F t (z t) - F t (x t)) + (G t (z t) - F t (z t)) by
        unfold w; abel, inner_add_right]
      unfold e at extra ⊢
      linarith [diss t ht]
  intro t ht
  have bound := le_gronwallBound_of_liminf_deriv_right_le
    (fun s hs => (diff s hs).continuousAt.norm.continuousWithinAt) slope le_rfl
    (fun _ _ => le_rfl) t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 (neg_ne_zero.mpr pos.ne')] at bound
  refine bound.trans_eq ?_
  unfold e
  ring

/-- Apply the contraction estimate directly to the rescaled trajectory. -/
theorem normalized_contraction {D : X ≃L[ℝ] Y} {P : U → V} {u : ℝ → U}
    {f : X → U → X} {g : Y → V → Y} {y : ℝ → Y} (ha : 0 < a) (pos : 0 < γ)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (f (x t) (u t)) t)
    (dy : ∀ t ∈ Icc 0 (T / a), HasDerivAt y (g (y t) (transform P a u t)) t)
    (err : ∀ t ∈ Ico 0 T,
      ‖pullback D P a g (normalized D a y t) (u t) - f (normalized D a y t) (u t)‖ ≤ ε)
    (diss : ∀ t ∈ Ico 0 T,
      ⟪normalized D a y t - x t, f (normalized D a y t) (u t) - f (x t) (u t)⟫ ≤
        -γ * ‖normalized D a y t - x t‖^2) :
    ∀ t ∈ Icc 0 T, ‖normalized D a y t - x t‖ ≤
      Real.exp (-γ * t) * ‖normalized D a y 0 - x 0‖ + ε * (1 - Real.exp (-γ * t)) / γ :=
  contracting_budget (F := fun t w => f w (u t)) (G := fun t w => pullback D P a g w (u t))
    pos dx (normalized_motion D ha dy) err diss

end Contracting

theorem guard_margin {x z : X} {g : X → ℝ} {m E : ℝ} (nonneg : 0 ≤ L)
    (lip : |g z - g x| ≤ L * ‖z - x‖) (safe : g x ≤ -m)
    (err : ‖z - x‖ ≤ E) (reserve : L * E < m) : g z < 0 := by
  have le := (le_abs_self _).trans (lip.trans (mul_le_mul_of_nonneg_left err nonneg))
  linarith

end TST.Interaction
