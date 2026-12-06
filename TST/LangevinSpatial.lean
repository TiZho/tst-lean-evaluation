module

public import TST.LangevinExpectation

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory Set
open scoped NNReal Convolution
variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {fil : Filtration ℝ≥0 m} {b : Space d → Space d} {K A : ℝ≥0} (hb : LipschitzWith K b)
    (z : Ω → C(ℝ, Space d)) {f : Space d → ℝ}

/-- Spatial approximation with exact terminal data, uniform on a finite horizon. -/
theorem spatial_approximation (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    (hf : LipschitzWith A f) (cf : ContDiff ℝ 2 f) {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    (T : ℝ≥0) (φ : ContDiffBump (0 : Space d)) :
    let L := A * Real.toNNReal (Real.exp (K * (T : ℝ)))
    let u := expectedBackward P hb z ad hf bound T
    ∃ v : ℝ → Space d → ℝ, v T = f ∧ ∀ s ∈ Icc 0 (T : ℝ),
      ContDiff ℝ 2 (v s) ∧ LipschitzWith (L+A+A) (v s) ∧
      ∀ x, dist (v s x) (u s x) ≤ (L+A : ℝ≥0) * φ.rOut := by
  intro L u
  let g (s : ℝ) (x : Space d) := u s x - f x
  refine ⟨fun s x => (φ.normed volume ⋆ g s) x + f x, ?_, ?_⟩
  · have eq := (expectedBackward_bounds P hb z ad hf bound T).1
    have hg : g T = 0 := funext fun x => sub_eq_zero.mpr (congrFun eq x)
    simp [hg]
  · intro s hs
    have htime : (((T : ℝ)-s).toNNReal : ℝ) ≤ T := by
      rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]
      linarith [hs.1]
    have hu : LipschitzWith L (u s : Space d → ℝ) := by
      apply (expectedTest_lipschitz P hb z ad hf bound ((T : ℝ)-s).toNNReal).weaken
      dsimp only [L]
      gcongr
    obtain ⟨smooth, lip, close⟩ := mollify_lipschitz φ (hu.sub hf)
    refine ⟨(smooth.of_le (by norm_num)).add cf, lip.add hf, fun x => ?_⟩
    simpa only [g, Pi.sub_apply, dist_eq_norm, sub_sub_eq_add_sub] using close x

theorem translated_lipschitz {E : Type*} [PseudoMetricSpace E] {g : Space d → E}
    (hg : LipschitzWith K g) (h : Space d) : LipschitzWith K (fun y => g (y+h)) :=
  LipschitzWith.of_dist_le_mul fun x y => by simpa using hg.dist_le_mul (x+h) (y+h)

/-- Translation of the initial state is equivalent to translating the drift and the endpoint. -/
theorem drivenPath_translate (w : C(ℝ, Space d)) (x h : Space d) (t : ℝ≥0) :
    drivenPath hb w (x+h) t = drivenPath (translated_lipschitz hb h) w x t + h := by
  let hg := translated_lipschitz hb h
  have xs := drivenPath_spec hb w (x+h)
  have ys := drivenPath_spec hg w x
  apply prefix_unique hb (x₀ := x+h) (w := fun s => w s - w 0) (v := fun s => w s - w 0)
    xs.1 (ys.1.add continuous_const) _ _ (Set.eqOn_refl _ _) (show (t : ℝ) ∈ Icc 0 (t : ℝ) from ⟨t.coe_nonneg, le_rfl⟩)
  · intro s hs
    rw [xs.2 s hs.1]
    abel
  · intro s hs
    change drivenPath hg w x s + h = _
    simp only [Pi.add_apply] at *
    rw [ys.2 s hs.1]
    abel

/-- Error made by exchanging a spatial translation and a transition of duration t. -/
theorem expectedTest_translation_error (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    (hf : LipschitzWith A f) {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    (x h : Space d) (t : ℝ≥0) :
    |expectedTest P hb z f t (x+h) - expectedTest P hb z (fun y => f (y+h)) t x| ≤
      A * (Real.exp (K*(t : ℝ)) * ((K*‖h‖)*t)) := by
  have close (y : Space d) : dist (b (y+h)) (b y) ≤ K * ‖h‖ := by
    simpa using hb.dist_le_mul (y+h) y
  have est := expectedTest_drift_stability P hb z ad (translated_lipschitz hb h)
    (by positivity) close (translated_lipschitz hf h) (fun y => bound (y+h)) t x
  rw [abs_sub_comm] at est
  simpa only [expectedTest, drivenPath_translate hb _ x h] using est

/-- The spatial smoothing error in one transition is proportional to both duration and radius. -/
theorem expectedTest_mollify_error (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    (hf : LipschitzWith A f) {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    (φ : ContDiffBump (0 : Space d)) (x : Space d) (t : ℝ≥0) :
    |(φ.normed volume ⋆ expectedTest P hb z f t) x -
      expectedTest P hb z (φ.normed volume ⋆ f) t x| ≤
      A * (Real.exp (K*(t : ℝ)) * ((K*φ.rOut)*t)) := by
  let X (ω : Ω) := drivenPath hb (z ω) x t
  let k := φ.normed volume
  let F (y : Space d) (ω : Ω) := k y * f (X ω - y)
  have mx : Measurable X := ((driven_adapted hb z ad x t).mono (fil.le t) le_rfl)
  have mk : Measurable k := φ.continuous_normed.measurable
  have hi : Integrable (Function.uncurry F) (volume.prod P) := by
    apply ((φ.integrable_normed.mul_const M).comp_fst P).mono'
    · exact ((mk.comp measurable_fst).mul (hf.continuous.measurable.comp
        ((mx.comp measurable_snd).sub measurable_fst))).aestronglyMeasurable
    · exact ae_of_all _ fun p => by
        change |φ.normed volume p.1 * f (X p.2 - p.1)| ≤ _
        simpa only [abs_mul, abs_of_nonneg (φ.nonneg_normed (μ := volume) p.1)] using
          mul_le_mul_of_nonneg_left (bound (X p.2 - p.1)) (φ.nonneg_normed (μ := volume) p.1)
  have hu := (expectedTest_lipschitz P hb z ad hf bound t).continuous
  have huInt := (φ.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed (hu.locallyIntegrable (μ := volume)) x
  change |(∫ y, k y * expectedTest P hb z f t (x-y)) - ∫ ω, ∫ y, F y ω ∂volume ∂P| ≤ _
  have leftInt : Integrable (fun y => k y * expectedTest P hb z f t (x-y)) volume := huInt.integrable
  have rightInt : Integrable (fun y => ∫ ω, F y ω ∂P) volume := hi.integral_prod_left
  rw [← integral_integral_swap hi, ← integral_sub leftInt rightInt]
  let C := (A : ℝ) * (Real.exp (K*(t : ℝ)) * ((K*φ.rOut)*t))
  calc
    _ ≤ ∫ y, k y * C := by
      rw [← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (φ.integrable_normed (μ := volume) |>.mul_const C)
      refine ae_of_all _ fun y => ?_
      change ‖k y * expectedTest P hb z f t (x-y) - ∫ ω, k y * f (X ω-y) ∂P‖ ≤ _
      rw [integral_const_mul, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed y)]
      by_cases hy : φ.normed volume y = 0
      · simp [hy]
      · have mem : y ∈ Function.support (φ.normed volume) := hy
        rw [φ.support_normed_eq, Metric.mem_ball, dist_zero_right] at mem
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
        have est := expectedTest_translation_error P hb z ad hf bound x (-y) t
        simp only [← sub_eq_add_neg, norm_neg] at est
        apply est.trans
        dsimp only [C]
        gcongr
    _ = _ := by rw [integral_mul_const, show ∫ y, k y = 1 from φ.integral_normed, one_mul]

end TST.Langevin
