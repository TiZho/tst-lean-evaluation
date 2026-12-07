module

public import TST.LangevinResidual

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory Filter Set Topology
open scoped NNReal Convolution BoundedContinuousFunction
variable {d : ℕ}

private def cutoffOrigin {r : ℝ} (hr : 0 < r) : C(Space d, Metric.closedBall (0 : Space d) (4*r)) := by
  let ψ := spatialCutoff (d := d) (2*r) (by positivity : 0 < 2*r)
  have inside (x : Space d) : ψ x • x ∈ Metric.closedBall (0 : Space d) (4*r) := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have h := (spatialCutoff_properties (by positivity : 0 < 2*r)).2.2 x
    by_cases hx : 4*r ≤ ‖x‖
    · rw [show ψ x = 0 from h.2.2 (by linarith), abs_zero, zero_mul]
      positivity
    · rw [abs_of_nonneg h.1.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) h.1.2).trans (not_le.mp hx).le
  exact ⟨fun x => ⟨ψ x • x, inside x⟩, (ψ.continuous.smul continuous_id).subtype_mk inside⟩

private def cutoffExtension {r : ℝ} (hr : 0 < r) :
    C(Metric.closedBall (0 : Space d) (4*r), ℝ) →L[ℝ] Space d →ᵇ ℝ :=
  (ContinuousLinearMap.mul ℝ _ (spatialCutoff r hr)).comp
    ((BoundedContinuousFunction.compContinuousCLM ℝ ℝ (cutoffOrigin hr)).comp
      (ContinuousMap.linearIsometryBoundedOfCompact _ ℝ ℝ).toContinuousLinearEquiv.toContinuousLinearMap)

private theorem cutoffExtension_restrict {r : ℝ} (hr : 0 < r) (g : Space d →ᵇ ℝ)
    (w : C(Metric.closedBall (0 : Space d) (4*r), ℝ)) (eq : ∀ y, w y = g y.val) :
    cutoffExtension hr w = spatialCutoff r hr * g := by
  ext x
  change spatialCutoff r hr x * w (cutoffOrigin hr x) = spatialCutoff r hr x * g x
  by_cases hx : 2*r ≤ ‖x‖
  · rw [((spatialCutoff_properties hr).2.2 x).2.2 hx, zero_mul, zero_mul]
  · rw [eq]
    change _ * g (spatialCutoff (2*r) _ x • x) = _
    rw [((spatialCutoff_properties (by positivity : 0 < 2*r)).2.2 x).2.1 (not_le.mp hx).le, one_smul]

private theorem mollify_bound (φ : ContDiffBump (0 : Space d)) {g : Space d → ℝ}
    {M : ℝ} (hm : ∀ x, |g x| ≤ M) (x : Space d) : |(φ.normed volume ⋆ g) x| ≤ M := by
  have est := norm_integral_le_of_norm_le (φ.integrable_normed (μ := volume) |>.mul_const M)
    (f := fun y => φ.normed volume y * g (x-y)) (ae_of_all _ fun y => by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed y)] using
        mul_le_mul_of_nonneg_left (hm (x-y)) (φ.nonneg_normed y))
  change |∫ y, φ.normed volume y * g (x-y)| ≤ M
  simpa only [Real.norm_eq_abs, integral_mul_const, φ.integral_normed, one_mul] using est

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {fil : Filtration ℝ≥0 m} {b : Space d → Space d} {K : ℝ≥0} (hb : LipschitzWith K b)
    (z : Ω → C(ℝ, Space d)) (ad : Adapted fil (fun t ω => z ω (t : ℝ)))

private def smoothSlice (φ : ContDiffBump (0 : Space d)) {g : Space d → ℝ}
    (c : Continuous g) (k : HasCompactSupport g) (q : ℝ≥0) : Space d →ᵇ ℝ := by
  let h := expectedTest P hb z g q
  let M := (k.exists_bound_of_continuous c).choose
  have hm := (k.exists_bound_of_continuous c).choose_spec
  have ch : Continuous h := (expectedTest_joint hb P z ad c hm).comp
    (continuous_const.prodMk continuous_id : Continuous (fun x : Space d => (q,x)))
  let v : Space d → ℝ := φ.normed volume ⋆ h
  have cv : Continuous v := (φ.hasCompactSupport_normed.contDiff_convolution_left _
    φ.contDiff_normed ch.locallyIntegrable : ContDiff ℝ (⊤ : ℕ∞) v).continuous
  have bound := mollify_bound φ (expectedTest_bound P hb z hm q)
  exact BoundedContinuousFunction.mkOfBound ⟨v,cv⟩ (M+M) (fun x y =>
    (dist_triangle (v x) 0 (v y)).trans (by
      simpa only [dist_zero_left, dist_zero_right, Real.norm_eq_abs] using add_le_add (bound x) (bound y)))

include ad in
/-- Composing transitions and deterministic-start weak forward equations supply
the compact backward tests needed for uniqueness of the weak forward solution. -/
theorem backward_approximation_of_transitions (J R : Matrix (Fin d) (Fin d) ℝ)
    {H : Space d → ℝ} {K₀ : ℝ≥0} (reg : ContDiff ℝ 1 H) (lipH : LipschitzWith K₀ (gradient H))
    (fw : ∀ T x, WeakForward (langevinGenerator J R H) T (fun s => P.map (fun ω => drivenPath hb (z ω) x s)))
    (T : ℝ≥0) (compose : ∀ f : Space d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
      ∀ q ≤ T, ∀ h : ℝ≥0, expectedTest P hb z f (q+h) = expectedTest P hb z (expectedTest P hb z f q) h) :
    HasBackwardApproximation (langevinGenerator J R H) T := by
  intro f hf hc ε hε
  let L := langevinGenerator J R H
  obtain ⟨cg,sg⟩ := generator_test J R reg hf hc
  obtain ⟨φ, terminal, near, defect⟩ := mollifiedTransition_approximation P hb z ad J R reg fw hf hc
    T (compose f hf hc) (half_pos hε)
  let q (s : ℝ) := ((T : ℝ)-s).toNNReal
  let U (s : ℝ) := smoothSlice P hb z ad φ hf.continuous hc (q s)
  let V (s : ℝ) := -smoothSlice P hb z ad φ cg sg (q s)
  have duration {s : ℝ} (hs : s ∈ Icc 0 (T : ℝ)) : q s ≤ T := by
    change ((T : ℝ)-s).toNNReal ≤ T
    exact Real.toNNReal_le_iff_le_coe.mpr (sub_le_self _ hs.1)
  have endEq : (U T : Space d → ℝ) = φ.normed volume ⋆ f := by
    change (φ.normed volume ⋆ expectedTest P hb z f (((T : ℝ)-T).toNNReal)) = _
    rw [sub_self, Real.toNNReal_zero, show expectedTest P hb z f 0 = f from funext (expectedTest_initial P hb z f)]
  obtain ⟨A,lip⟩ := compact_terminal_lipschitz hf hc
  obtain ⟨M,hm⟩ := hc.exists_bound_of_continuous hf.continuous
  have slice (s : ℝ) := mollify_lipschitz φ (expectedTest_lipschitz P hb z ad lip hm (q s))
  have space (s : ℝ) (_ : s ∈ Icc 0 (T : ℝ)) : ContDiff ℝ 2 (U s : Space d → ℝ) :=
    (slice s).1.of_le (by norm_num)
  have time (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : t ∈ Icc 0 (T : ℝ)) :
      HasDerivWithinAt (fun s => spatialCutoff r hr * U s) (spatialCutoff r hr * V t) (Icc 0 T) t := by
    let a : C(Metric.closedBall (0 : Space d) (4*r), Space d) := ⟨Subtype.val, continuous_subtype_val⟩
    have maps : MapsTo ((T : ℝ) - ·) (Icc 0 (T : ℝ)) (Icc 0 (T : ℝ)) :=
      fun s hs => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have rev : HasDerivWithinAt (fun s : ℝ => (T : ℝ)-s) (-1) (Icc 0 (T : ℝ)) t := by
      simpa [Pi.sub_def, id_def] using ((hasDerivAt_const t (T : ℝ)).sub (hasDerivAt_id t)).hasDerivWithinAt (s := Icc 0 (T : ℝ))
    have der := mollifiedCompactTransition_derivative P hb z ad a φ (fw _) hf hc cg sg (maps ht)
    have extDer := (cutoffExtension hr).hasFDerivAt.comp_hasDerivWithinAt t (der.scomp t rev maps)
    have eq {g : Space d → ℝ} (c : Continuous g) (k : HasCompactSupport g) (s : ℝ) :=
      cutoffExtension_restrict hr (smoothSlice P hb z ad φ c k (q s))
        (mollifiedCompactTransition P hb z ad a φ c k ((T : ℝ)-s))
        (fun y => mollifiedCompactTransition_apply P hb z ad a φ c k _ y)
    have sign : spatialCutoff r hr * V t = -(spatialCutoff r hr * smoothSlice P hb z ad φ cg sg (q t)) := by
      ext x
      exact mul_neg _ _
    rw [sign]
    simpa only [Function.comp_def, neg_smul, one_smul, map_neg, eq, U] using extDer
  have base (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (x : Space d) :
      |V s x + L (U s) x| ≤ ε/2 := by
    change |-(φ.normed volume ⋆ expectedTest P hb z (L f) (q s)) x +
      L (φ.normed volume ⋆ expectedTest P hb z f (q s)) x| ≤ _
    rw [neg_add_eq_sub, abs_sub_comm]
    exact defect (q s) (duration hs) x
  have grad (s : ℝ) (hs : s ∈ Icc 0 (T : ℝ)) (x : Space d) (i : Fin d) :
      |partialD i (U s) x| ≤ A * Real.exp (K*(T : ℝ)) := by
    have bound := norm_fderiv_le_of_lipschitz (x₀ := x) ℝ (slice s).2.1
    have h := (fderiv ℝ (U s) x).le_opNorm (coord i)
    rw [show ‖coord i‖ = 1 by simp [coord, EuclideanSpace.single, PiLp.norm_single], mul_one] at h
    apply (h.trans bound).trans
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]
    gcongr
    exact_mod_cast duration hs
  obtain ⟨w, same, small⟩ := compact_backward_of_locally_differentiable_family J R lipH U V space time
    (half_pos hε).le (fun s _ => mollify_bound φ (expectedTest_bound P hb z hm (q s))) grad base
    (endEq.symm ▸ terminal) (half_pos hε)
  refine ⟨w, fun x => ?_, fun s hs x => (small s hs x).trans_eq (add_halves ε)⟩
  rw [same, congrFun endEq x]
  exact (near x).trans (half_le_self hε.le)

end TST.Langevin
