module

public import TST.LangevinAnnuli

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel MeasureTheory ProbabilityTheory Set
open scoped NNReal BoundedContinuousFunction
variable {d : ℕ} {b : Space d → Space d} {K : ℝ≥0}

def initialInput (z : C(ℝ, Space d)) (x : Space d) : C(ℝ, Space d) :=
  ⟨fun s => x + (z s - z 0), continuous_const.add (z.continuous.sub continuous_const)⟩

/-- Additive solution from x, driven by increments of the path z. -/
def drivenPath (hb : LipschitzWith K b) (z : C(ℝ, Space d)) (x : Space d) :=
  solutionPath hb (initialInput z x)

theorem drivenPath_spec (hb : LipschitzWith K b) (z : C(ℝ, Space d)) (x : Space d) :
    Continuous (drivenPath hb z x) ∧ ∀ t, 0 ≤ t → drivenPath hb z x t =
      (∫ s in 0..t, b (drivenPath hb z x s)) + (x + (z t - z 0)) :=
  solutionPath_spec hb (initialInput z x)

theorem drivenPath_initial (hb : LipschitzWith K b) (z : C(ℝ, Space d)) (x : Space d) :
    drivenPath hb z x 0 = x := by simp [(drivenPath_spec hb z x).2 0 le_rfl]

theorem drivenPath_dist (hb : LipschitzWith K b) (z : C(ℝ, Space d)) (x y : Space d)
    (t : ℝ≥0) : dist (drivenPath hb z x t) (drivenPath hb z y t) ≤
      Real.exp (K * (t : ℝ)) * dist x y := by
  obtain ⟨cx, ex⟩ := drivenPath_spec hb z x
  obtain ⟨cy, ey⟩ := drivenPath_spec hb z y
  exact input_stability hb cx cy (fun s hs => ex s hs.1) (fun s hs => ey s hs.1)
    (fun s _ => (dist_add_right _ _ _).le) t ⟨t.coe_nonneg, le_rfl⟩

/-- Future increments from time s, extended by zero before the new origin. -/
def incrementPath (s : ℝ≥0) (z : C(ℝ, Space d)) : C(ℝ, Space d) :=
  ⟨fun r => z (s + max r 0) - z s, (z.continuous.comp
    (continuous_const.add (continuous_id.max continuous_const))).sub continuous_const⟩

/-- Restarting at time s with the translated driving path gives the same endpoint. -/
theorem drivenPath_restart (hb : LipschitzWith K b) (z : C(ℝ, Space d)) (x : Space d)
    (s t : ℝ≥0) :
    drivenPath hb z x ((s : ℝ) + t) =
      drivenPath hb (incrementPath s z)
        (drivenPath hb z x s) t := by
  let X := drivenPath hb z x
  let Z := incrementPath s z
  have spec := drivenPath_spec hb z x
  have shifted := drivenPath_spec hb Z (X s)
  have c := hb.continuous.comp spec.1
  refine prefix_unique hb (T := (t : ℝ)) (x₀ := X s) (spec.1.comp (continuous_const.add continuous_id)) shifted.1
    (w := fun r => z (s+r) - z s) (v := fun r => Z r - Z 0) ?_ ?_ ?_ (show (t : ℝ) ∈ Icc 0 (t : ℝ) from ⟨t.coe_nonneg, le_rfl⟩)
  · intro r hr
    change X (s+r) = (X s + ∫ a in 0..r, b (X (s+a))) + _
    rw [intervalIntegral.integral_comp_add_left (fun a => b (X a)), add_zero]
    have adj := intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable (μ := volume) 0 (s : ℝ)) (c.intervalIntegrable (s : ℝ) (s+r))
    dsimp only [X]
    dsimp only [Function.comp_apply] at adj
    rw [spec.2 _ (add_nonneg s.coe_nonneg hr.1), spec.2 _ s.coe_nonneg, ← adj]
    abel
  · intro r hr
    rw [shifted.2 r hr.1]
    abel
  · intro r hr
    simp [Z, incrementPath, max_eq_left hr.1]

variable {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {fil : Filtration ℝ≥0 m} (hb : LipschitzWith K b) (z : Ω → C(ℝ, Space d))

private theorem driven_adapted (ad : Adapted fil (fun t ω => z ω (t : ℝ))) (x : Space d) :
    Adapted fil (fun t ω => drivenPath hb (z ω) x (t : ℝ)) := by
  apply solutionPath_adapted fil hb (fun ω => initialInput (z ω) x)
  intro t
  exact measurable_const.add ((ad t).sub ((ad 0).mono (fil.mono (zero_le : 0 ≤ t)) le_rfl))

private theorem measurable_endpoint (t : ℝ≥0) :
    Measurable (fun p : Space d × C(ℝ, Space d) => drivenPath hb p.2 p.1 t) := by
  let m₀ : MeasurableSpace (Space d × C(ℝ, Space d)) := inferInstance
  let F := Filtration.const ℝ≥0 m₀ (le_refl m₀)
  have h : Adapted F (fun a (p : Space d × C(ℝ, Space d)) => initialInput p.2 p.1 (a : ℝ)) := by
    intro a
    exact measurable_fst.add (((continuous_eval_const (a : ℝ)).measurable.comp measurable_snd).sub
      ((continuous_eval_const (0 : ℝ)).measurable.comp measurable_snd))
  exact solutionPath_adapted F hb (fun p => initialInput p.2 p.1) h t

/-- Expected terminal observable after duration t, starting at x. -/
def expectedTest (f : Space d → ℝ) (t : ℝ≥0) (x : Space d) :=
  ∫ ω, f (drivenPath hb (z ω) x t) ∂P

theorem expectedTest_initial (f : Space d → ℝ) (x : Space d) :
    expectedTest P hb z f 0 x = f x := by simp [expectedTest, drivenPath_initial]

theorem expectedTest_bound {f : Space d → ℝ} {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    (t : ℝ≥0) (x : Space d) : |expectedTest P hb z f t x| ≤ M := by
  simpa [expectedTest] using norm_integral_le_of_norm_le_const (μ := P)
    (f := fun ω => f (drivenPath hb (z ω) x t)) (ae_of_all _ fun ω => bound _)

private theorem driven_test_integrable (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    {f : Space d → ℝ} (hf : Continuous f) {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    (t : ℝ≥0) (x : Space d) : Integrable (fun ω => f (drivenPath hb (z ω) x t)) P :=
  Integrable.of_bound (hf.measurable.comp
    ((driven_adapted hb z ad x t).mono (fil.le t) le_rfl)).aestronglyMeasurable M
    (ae_of_all _ fun _ => bound _)

theorem expectedTest_lipschitz (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    {f : Space d → ℝ} {A : ℝ≥0} (hf : LipschitzWith A f) {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    (t : ℝ≥0) : LipschitzWith (A * Real.toNNReal (Real.exp (K * (t : ℝ))))
      (expectedTest P hb z f t) := by
  have integrable := driven_test_integrable P hb z ad hf.continuous bound t
  apply LipschitzWith.of_dist_le_mul
  intro x y
  unfold expectedTest
  rw [Real.dist_eq, ← integral_sub (integrable x) (integrable y)]
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le, mul_assoc]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => f (drivenPath hb (z ω) x t) - f (drivenPath hb (z ω) y t)) (ae_of_all _ fun ω =>
    (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (drivenPath_dist hb (z ω) x y t) A.coe_nonneg))

theorem expectedTest_continuous_time (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    {f : Space d → ℝ} (hf : Continuous f) {M : ℝ} (bound : ∀ x, |f x| ≤ M) (x : Space d) :
    Continuous (fun t : ℝ≥0 => expectedTest P hb z f t x) := by
  apply continuous_of_dominated (bound := fun _ => M)
  · intro t
    exact (hf.measurable.comp ((driven_adapted hb z ad x t).mono (fil.le t) le_rfl)).aestronglyMeasurable
  · exact fun _ => ae_of_all _ fun _ => bound _
  · exact integrable_const _
  · exact ae_of_all _ fun ω => hf.comp ((drivenPath_spec hb (z ω) x).1.comp NNReal.continuous_coe)

/-- Spatial slice of the backward candidate at time s with terminal time T. -/
def expectedBackward (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    {f : Space d → ℝ} {A : ℝ≥0} (hf : LipschitzWith A f) {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    (T s : ℝ) : Space d →ᵇ ℝ :=
  let t := (T-s).toNNReal
  let g := expectedTest P hb z f t
  BoundedContinuousFunction.mkOfBound ⟨g, (expectedTest_lipschitz P hb z ad hf bound t).continuous⟩
    (M+M) (fun x y => (dist_triangle (g x) 0 (g y)).trans (by
      simpa only [dist_zero_right, dist_zero_left, Real.norm_eq_abs] using
        add_le_add (expectedTest_bound P hb z bound t x) (expectedTest_bound P hb z bound t y)))

theorem compact_terminal_lipschitz {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    ∃ A : ℝ≥0, LipschitzWith A f := by
  have dc := hf.continuous_fderiv (by norm_num)
  obtain ⟨B,hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous dc
  refine ⟨B.toNNReal, lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable (by norm_num)) ?_⟩
  intro x
  exact_mod_cast (hB x).trans (Real.le_coe_toNNReal B)

theorem expectedBackward_derivative_bound (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    {f : Space d → ℝ} {A : ℝ≥0} (hf : LipschitzWith A f) {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    {T s : ℝ} (hs : s ∈ Icc 0 T) (x : Space d) :
    ‖fderiv ℝ (expectedBackward P hb z ad hf bound T s) x‖ ≤ A * Real.exp (K*T) := by
  have dt : ((T-s).toNNReal : ℝ) ≤ T := by rw [Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]; linarith [hs.1]
  have estimate := norm_fderiv_le_of_lipschitz (x₀ := x) ℝ
    (expectedTest_lipschitz P hb z ad hf bound (T-s).toNNReal)
  apply estimate.trans
  simp only [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]
  gcongr

theorem expectedBackward_bounds (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    {f : Space d → ℝ} {A : ℝ≥0} (hf : LipschitzWith A f) {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    (T : ℝ) :
    let u := expectedBackward P hb z ad hf bound T
    (u T : Space d → ℝ) = f ∧ (∀ s x, |u s x| ≤ M) ∧
      ∀ s ∈ Icc 0 T, ∀ x i, |partialD i (u s) x| ≤ A * Real.exp (K*T) := by
  intro u
  refine ⟨funext (fun x => ?_), fun s x => expectedTest_bound P hb z bound _ x, ?_⟩
  · simpa [u, expectedBackward] using expectedTest_initial P hb z f x
  · intro s hs x i
    have h := (fderiv ℝ (u s) x).le_opNorm (coord i)
    have unit : ‖coord i‖ = 1 := by simp [coord, EuclideanSpace.single, PiLp.norm_single]
    rw [unit, mul_one] at h
    apply h.trans
    exact expectedBackward_derivative_bound P hb z ad hf bound hs x

/-- Generator with arbitrary drift g and a fixed additive noise factor. -/
def additiveTestGenerator {n : ℕ} (S : Matrix (Fin d) (Fin n) ℝ) (g : Space d → Space d)
    (f : Space d → ℝ) (x : Space d) :=
  fderiv ℝ f x (g x) + (1/2 : ℝ) * ∑ k, fderiv ℝ (fderiv ℝ f) x
    (WithLp.toLp 2 (S.col k)) (WithLp.toLp 2 (S.col k))

/-- The covariance contribution cancels when only the drift is smoothed. -/
theorem expectedBackward_generator_error (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    {f : Space d → ℝ} {A : ℝ≥0} (hf : LipschitzWith A f) {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    (J R : Matrix (Fin d) (Fin d) ℝ) {n : ℕ} (S : Matrix (Fin d) (Fin n) ℝ)
    (cov : S * S.transpose = (2 : ℝ) • R) (H : Space d → ℝ) {T s : ℝ} (hs : s ∈ Icc 0 T)
    (smooth : ContDiff ℝ 2 (expectedBackward P hb z ad hf bound T s : Space d → ℝ))
    {δ : ℝ} (close : ∀ x, dist (Matrix.toEuclideanCLM (𝕜 := ℝ) (J-R) (gradient H x)) (b x) ≤ δ)
    (x : Space d) :
    let u := expectedBackward P hb z ad hf bound T s
    |langevinGenerator J R H u x - additiveTestGenerator S b u x| ≤
      (A * Real.exp (K*T)) * δ := by
  intro u
  rw [← ito_generator J R S cov H u smooth x]
  unfold additiveTestGenerator
  rw [add_sub_add_right_eq_sub, ← map_sub]
  exact ((fderiv ℝ u x).le_opNorm _).trans (mul_le_mul
    (expectedBackward_derivative_bound P hb z ad hf bound hs x)
    (by simpa only [dist_eq_norm] using close x) (norm_nonneg _) (by positivity))

/-- Uniform drift perturbations on the same additive input cause a controlled path error. -/
theorem drivenPath_drift_stability {g : Space d → Space d} {K' : ℝ≥0}
    (hg : LipschitzWith K' g) {δ : ℝ} (hδ : 0 ≤ δ) (close : ∀ x, dist (g x) (b x) ≤ δ)
    (w : C(ℝ, Space d)) (x : Space d) (t : ℝ≥0) :
    dist (drivenPath hb w x t) (drivenPath hg w x t) ≤ Real.exp (K*(t : ℝ)) * (δ*t) := by
  let X := drivenPath hb w x
  let Y := drivenPath hg w x
  let a (s : ℝ) := x + (w s - w 0)
  let e (s : ℝ) := ∫ q in 0..s, g (Y q) - b (Y q)
  have ys := drivenPath_spec hg w x
  have xs := drivenPath_spec hb w x
  apply input_stability hb (X := X) (Y := Y) (u := a) (v := fun s => e s + a s)
    xs.1 ys.1 (fun s hs => xs.2 s hs.1) _ _ (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  · intro s hs
    change drivenPath hg w x s = _ + ((∫ q in 0..s, g (Y q) - b (Y q)) + a s)
    rw [ys.2 s hs.1, intervalIntegral.integral_sub (f := fun q => g (Y q)) (g := fun q => b (Y q))
      ((hg.continuous.comp ys.1).intervalIntegrable 0 s) ((hb.continuous.comp ys.1).intervalIntegrable 0 s)]
    unfold Y a
    abel
  · intro s hs
    have est := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := s) (f := fun q => g (Y q) - b (Y q)) (fun q _ => by
        simpa only [← dist_eq_norm] using close (Y q))
    rw [sub_zero, abs_of_nonneg hs.1] at est
    rw [dist_comm, dist_add_self_left]
    exact est.trans (by nlinarith [mul_le_mul_of_nonneg_left hs.2 hδ])

theorem expectedTest_drift_stability (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    {g : Space d → Space d} {K' : ℝ≥0} (hg : LipschitzWith K' g)
    {δ : ℝ} (hδ : 0 ≤ δ) (close : ∀ x, dist (g x) (b x) ≤ δ)
    {f : Space d → ℝ} {A : ℝ≥0} (hf : LipschitzWith A f) {M : ℝ} (bound : ∀ x, |f x| ≤ M)
    (t : ℝ≥0) (x : Space d) :
    |expectedTest P hb z f t x - expectedTest P hg z f t x| ≤
      A * (Real.exp (K*(t : ℝ)) * (δ*t)) := by
  unfold expectedTest
  rw [← integral_sub (driven_test_integrable P hb z ad hf.continuous bound t x)
    (driven_test_integrable P hg z ad hf.continuous bound t x)]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := P) (f := fun ω =>
      f (drivenPath hb (z ω) x t) - f (drivenPath hg (z ω) x t)) (ae_of_all _ fun ω =>
        (hf.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
          (drivenPath_drift_stability hb hg hδ close (z ω) x t) A.coe_nonneg))

/-- The expected test for a smooth drift approximates the original expected test at
every initial point. The same Lipschitz constant is valid at every smoothing scale. -/
theorem smooth_expectedTest_approximation (ad : Adapted fil (fun t ω => z ω (t : ℝ)))
    {r : ℝ} (hr : 0 < r) : ∃ (g : Space d → Space d) (hg : LipschitzWith K g),
      ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, dist (g x) (b x) ≤ K*r) ∧
      ∀ {f : Space d → ℝ} {A : ℝ≥0}, LipschitzWith A f → ∀ {M : ℝ}, (∀ x, |f x| ≤ M) →
      ∀ (t : ℝ≥0) (x : Space d), |expectedTest P hb z f t x - expectedTest P hg z f t x| ≤
        A * (Real.exp (K*(t : ℝ)) * ((K*r)*t)) := by
  obtain ⟨g, smooth, hg, close⟩ := smooth_drift_approximation hb hr
  refine ⟨g, hg, smooth, close, ?_⟩
  intro f A hf M bound t x
  exact expectedTest_drift_stability P hb z ad hg (by positivity) close hf bound t x

private theorem increment_measurable (s : ℝ≥0) : Measurable (incrementPath (d := d) s) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro a
  exact (continuous_eval_const ((s : ℝ) + max a 0)).measurable.sub
    (continuous_eval_const (s : ℝ)).measurable

private theorem integrate_restart {E V : Type*} [MeasurableSpace E] [MeasurableSpace V]
    {X : Ω → E} {Z z₀ : Ω → V} (mx : Measurable X) (mZ : Measurable Z) (mz : Measurable z₀)
    (indep : IndepFun X Z P) (law : P.map Z = P.map z₀) {F : E × V → ℝ} (mF : Measurable F)
    {M : ℝ} (bound : ∀ p, |F p| ≤ M) :
    (∫ ω, F (X ω, Z ω) ∂P) = ∫ ω, ∫ w, F (X ω, z₀ w) ∂P ∂P := by
  have pair := indep.map_prod_eq_prod_map_map mx.aemeasurable mZ.aemeasurable
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff mx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map z₀) := (Measure.isProbabilityMeasure_map_iff mz.aemeasurable).mpr inferInstance
  have hi : Integrable F ((P.map X).prod (P.map z₀)) :=
    Integrable.of_bound mF.aestronglyMeasurable M (ae_of_all _ bound)
  calc
    _ = ∫ p, F p ∂P.map (fun ω => (X ω, Z ω)) :=
      (integral_map (mx.prodMk mZ).aemeasurable mF.aestronglyMeasurable).symm
    _ = ∫ p, F p ∂((P.map X).prod (P.map z₀)) := by rw [pair, law]
    _ = ∫ y, ∫ w, F (y,w) ∂P.map z₀ ∂P.map X := integral_prod F hi
    _ = ∫ ω, ∫ w, F (X ω,w) ∂P.map z₀ ∂P :=
      integral_map mx.aemeasurable (mF.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    _ = _ := integral_congr_ae (ae_of_all _ fun ω => integral_map mz.aemeasurable
      (mF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)

set_option maxHeartbeats 800000 in
/-- Composition of transition expectations when the future increment path is
independent of the state at s and has the original driver's law. -/
theorem expectedTest_compose (mz : Measurable z) (s t : ℝ≥0) (x : Space d)
    (indep : IndepFun (fun ω => drivenPath hb (z ω) x s) (fun ω => incrementPath s (z ω)) P)
    (stationary : P.map (fun ω => incrementPath s (z ω)) = P.map z)
    {f : Space d → ℝ} (hf : Continuous f) {M : ℝ} (bound : ∀ a, |f a| ≤ M) :
    expectedTest P hb z f (s+t) x = expectedTest P hb z (expectedTest P hb z f t) s x := by
  let X (ω : Ω) := drivenPath hb (z ω) x s
  let Z (ω : Ω) := incrementPath s (z ω)
  let F (p : Space d × C(ℝ, Space d)) := f (drivenPath hb p.2 p.1 t)
  have mx : Measurable X := (measurable_endpoint hb s).comp (measurable_const.prodMk mz)
  have mZ : Measurable Z := (increment_measurable s).comp mz
  have mF : Measurable F := hf.measurable.comp (measurable_endpoint hb t)
  change (∫ ω, f (drivenPath hb (z ω) x ((s : ℝ) + t)) ∂P) =
    ∫ ω, ∫ w, F (X ω, z w) ∂P ∂P
  calc
    _ = ∫ ω, F (X ω, Z ω) ∂P := integral_congr_ae (ae_of_all _ fun ω =>
      congrArg f (drivenPath_restart hb (z ω) x s t))
    _ = _ := integrate_restart P (X := X) (Z := Z) (z₀ := z) (F := F) (M := M)
      mx mZ mz indep stationary mF (fun p => bound _)

end TST.Langevin
