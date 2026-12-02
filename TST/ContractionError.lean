module

public import TST.GraphDiffusion
public import TST.NetworkFlows

@[expose] public section
namespace TST.ContractionError

open Set Filter
open scoped RealInnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- La métrique constante P est le produit scalaire de E. La condition
sur le Jacobien est écrite sous sa forme quadratique, divisée par deux. -/
theorem incremental (D : Set E) (conv : Convex ℝ D) (f : E → E) (J : E → E →L[ℝ] E)
    (df : ∀ x ∈ D, HasFDerivAt f (J x) x) (k : ℝ)
    (jac : ∀ x ∈ D, ∀ v, ⟪v, J x v⟫ ≤ -k * ‖v‖^2)
    {x y : E} (hx : x ∈ D) (hy : y ∈ D) :
    ⟪x-y, f x - f y⟫ ≤ -k * ‖x-y‖^2 := by
  let v := x-y
  let p := fun t : ℝ => y + t • v
  have mem (t) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ D := by
    have h := conv hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert h using 1
    simp only [p, v, smul_sub, sub_smul, one_smul]
    abel
  let g := fun t => ⟪v, f (p t)⟫
  have d (t) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g ⟪v, J (p t) v⟫ t := by
    have dp : HasDerivAt p v t := by
      simpa [p] using ((hasDerivAt_id t).smul_const v).const_add y
    simpa [g] using (hasDerivAt_const t v).inner ℝ ((df _ (mem t ht)).comp_hasDerivAt t dp)
  have h := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => (d t (interior_subset ht)).deriv.le.trans (jac _ (mem t (interior_subset ht)) v))
    0 (by simp) 1 (by simp) zero_le_one
  simpa [g, p, v, inner_sub_right] using h

/-- 19.4. La pente de la norme est traitée séparément aux points de coïncidence. -/
theorem contraction (D : Set E) (conv : Convex ℝ D) (f : ℝ → E → E)
    (J : ℝ → E → E →L[ℝ] E) (x y r : ℝ → E) (T k ε : ℝ) (hk : 0 < k)
    (df : ∀ t ∈ Ico 0 T, ∀ z ∈ D, HasFDerivAt (f t) (J t z) z)
    (jac : ∀ t ∈ Ico 0 T, ∀ z ∈ D, ∀ v, ⟪v, J t z v⟫ ≤ -k * ‖v‖^2)
    (domain : ∀ t ∈ Ico 0 T, x t ∈ D ∧ y t ∈ D)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (f t (x t) + r t) t)
    (dy : ∀ t ∈ Icc 0 T, HasDerivAt y (f t (y t)) t)
    (err : ∀ t ∈ Ico 0 T, ‖r t‖ ≤ ε) :
    ∀ t ∈ Icc 0 T, ‖x t - y t‖ ≤ Real.exp (-k*t) * ‖x 0 - y 0‖ +
      ε/k * (1 - Real.exp (-k*t)) := by
  let e := fun t => x t - y t
  let w := fun t => f t (x t) + r t - f t (y t)
  have d (t) (ht : t ∈ Icc 0 T) : HasDerivAt e (w t) t := (dx t ht).sub (dy t ht)
  have slope (t) (ht : t ∈ Ico 0 T) (a : ℝ) (ha : -k * ‖e t‖ + ε < a) :
      ∃ᶠ s in 𝓝[>] t, (s-t)⁻¹ * (‖e s‖ - ‖e t‖) < a := by
    have de := d t (Ico_subset_Icc_self ht)
    by_cases z : e t = 0
    · have eq : x t = y t := sub_eq_zero.mp z
      apply de.hasDerivWithinAt.liminf_right_slope_norm_le
      simpa [w, eq] using (err t ht).trans_lt (by simpa [z] using ha)
    · have pos := norm_pos_iff.mpr z
      have dn := de.norm_sq.sqrt (pow_ne_zero 2 pos.ne')
      simp only [Real.sqrt_sq (norm_nonneg _)] at dn
      apply dn.hasDerivWithinAt.liminf_right_slope_le
      apply lt_of_le_of_lt _ ha
      apply (div_le_iff₀ (by positivity)).mpr
      have h := incremental D conv (f t) (J t) (df t ht) k (jac t ht)
        (domain t ht).1 (domain t ht).2
      have b := (real_inner_le_norm (e t) (r t)).trans
        (mul_le_mul_of_nonneg_left (err t ht) pos.le)
      rw [show w t = (f t (x t) - f t (y t)) + r t by unfold w; abel, inner_add_right]
      unfold e at b ⊢
      linarith
  intro t ht
  have h := le_gronwallBound_of_liminf_deriv_right_le
    (fun s hs => (d s hs).continuousAt.norm.continuousWithinAt) slope le_rfl
    (fun _ _ => le_rfl) t ht
  rw [sub_zero, gronwallBound_of_K_ne_0 (neg_ne_zero.mpr hk.ne')] at h
  refine h.trans_eq ?_
  unfold e
  ring

/-- Le minorant spectral donne la borne de mobilité en dimension finie. -/
theorem mobility_bound [FiniteDimensional ℝ E] (R : E →ₗ[ℝ] E) (symm : R.IsSymmetric)
    (pos : ∀ v ≠ 0, 0 < ⟪v, R v⟫) (l : ℝ)
    (gap : ∀ k > 0, Module.End.HasEigenvalue R k → l ≤ k) (v : E) :
    l * ‖v‖^2 ≤ ⟪v, R v⟫ := by
  have psd (u : E) : 0 ≤ ⟪u, R u⟫ := by
    by_cases h : u = 0
    · simp [h]
    · exact (pos u h).le
  apply GraphDiffusion.spectral_gap R symm psd gap
  intro u hu
  have zero : u = 0 := by
    by_contra h
    have strict := pos u h
    rw [LinearMap.mem_ker.mp hu, inner_zero_right] at strict
    exact lt_irrefl _ strict
  simp [zero]

/-- 19.5. Dans la métrique P = R⁻¹, ⟪v,Rw⟫ est le produit euclidien.
La borne de Rayleigh l peut être la plus petite valeur propre de R. -/
theorem dissipative (R : E →L[ℝ] E) (grad : E → E) (x : E) (H : E →L[ℝ] E)
    (dh : HasFDerivAt grad H x) (m l : ℝ) (hm : 0 < m) (hl : 0 < l)
    (mobility : ∀ v, l * ‖v‖^2 ≤ ⟪v, R v⟫)
    (hessian : ∀ v, m * ⟪v, R v⟫ ≤ ⟪v, R (H v)⟫) :
    0 < m*l ∧ HasFDerivAt (fun y => -R (grad y)) (-(R.comp H)) x ∧
      ∀ v, ⟪v, (-(R.comp H)) v⟫ ≤ -(m*l) * ‖v‖^2 := by
  refine ⟨mul_pos hm hl, (R.hasFDerivAt.comp x dh).neg, fun v => ?_⟩
  change ⟪v, -R (H v)⟫ ≤ _
  rw [inner_neg_right]
  linarith [(mul_le_mul_of_nonneg_left (mobility v) hm.le).trans (hessian v)]

end TST.ContractionError
