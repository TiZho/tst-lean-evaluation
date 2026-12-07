module

public import TST.LangevinDuality

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel Set Finset
open scoped BoundedContinuousFunction
variable {d : ℕ}

def unitCutoff (d : ℕ) : ContDiffBump (0 : Space d) := ⟨1, 2, by norm_num, by norm_num⟩

/-- Smooth cutoff on the balls of radii r and 2r. -/
def spatialCutoff (r : ℝ) (hr : 0 < r) : Space d →ᵇ ℝ :=
  let χ : CompactlySupportedContinuousMap (Space d) ℝ :=
    ⟨⟨fun x => unitCutoff d (r⁻¹ • x), (unitCutoff d).continuous.comp
      (continuous_const_smul r⁻¹)⟩, (unitCutoff d).hasCompactSupport.comp_smul (inv_ne_zero hr.ne')⟩
  χ.toBoundedContinuousFunction

theorem spatialCutoff_properties {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 2 (spatialCutoff (d := d) r hr : Space d → ℝ) ∧
    HasCompactSupport (spatialCutoff r hr : Space d → ℝ) ∧
    ∀ x : Space d, spatialCutoff r hr x ∈ Set.Icc 0 1 ∧
      (‖x‖ ≤ r → spatialCutoff r hr x = 1) ∧
      (2*r ≤ ‖x‖ → spatialCutoff r hr x = 0) := by
  refine ⟨(unitCutoff d).contDiff.comp (contDiff_const_smul _),
    (unitCutoff d).hasCompactSupport.comp_smul (inv_ne_zero hr.ne'), ?_⟩
  intro x
  refine ⟨⟨(unitCutoff d).nonneg, (unitCutoff d).le_one⟩, ?_, ?_⟩
  · intro hx
    apply (unitCutoff d).one_of_mem_closedBall
    simpa [Metric.mem_closedBall, norm_smul, abs_of_pos hr, unitCutoff, inv_mul_eq_div] using
      (div_le_one hr).mpr hx
  · intro hx
    apply (unitCutoff d).zero_of_le_dist
    simpa [norm_smul, abs_of_pos hr, unitCutoff, inv_mul_eq_div] using (le_div_iff₀ hr).mpr hx

private theorem partial_scaled {f : Space d → ℝ} (hf : Differentiable ℝ f)
    (c : ℝ) (i : Fin d) (x : Space d) :
    partialD i (fun y => f (c • y)) x = c * partialD i f (c • x) := by
  unfold partialD
  have h : HasFDerivAt (fun y : Space d => f (c • y)) _ x :=
    (hf _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
  rw [h.fderiv]
  simp

private theorem partial_regular {n : ℕ} {f : Space d → ℝ} (hf : ContDiff ℝ (n+1 : ℕ) f)
    (i : Fin d) : ContDiff ℝ n (partialD i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- Scale-independent coordinate bounds for the first two derivatives. -/
theorem spatialCutoff_derivative_bounds (i j : Fin d) :
    ∃ A B : ℝ, ∀ r (hr : 0 < r) (x : Space d),
      |partialD i (spatialCutoff r hr) x| ≤ r⁻¹ * A ∧
      |partialD j (partialD i (spatialCutoff r hr)) x| ≤ r⁻¹ ^ 2 * B := by
  let χ := unitCutoff d
  have sm : ContDiff ℝ 2 (χ : Space d → ℝ) := χ.contDiff
  have dχ := partial_regular (n := 1) sm i
  have ddχ := partial_regular (n := 0) dχ j
  have hc := χ.hasCompactSupport.fderiv_apply ℝ (coord i)
  have hc' : HasCompactSupport (partialD i χ) := hc
  obtain ⟨A,hA⟩ := hc'.exists_bound_of_continuous dχ.continuous
  obtain ⟨B,hB⟩ := (show HasCompactSupport (partialD j (partialD i χ)) from
    hc'.fderiv_apply ℝ (coord j)).exists_bound_of_continuous ddχ.continuous
  refine ⟨A,B,fun r hr x => ?_⟩
  have first : partialD i (spatialCutoff r hr) = fun y => r⁻¹ * partialD i χ (r⁻¹ • y) :=
    funext (partial_scaled (sm.differentiable (by norm_num)) r⁻¹ i)
  have comp : Differentiable ℝ (fun y : Space d => partialD i χ (r⁻¹ • y)) := (dχ.differentiable one_ne_zero).comp (differentiable_id.const_smul r⁻¹)
  have second : partialD j (partialD i (spatialCutoff r hr)) x =
      r⁻¹ * (r⁻¹ * partialD j (partialD i χ) (r⁻¹ • x)) := by
    rw [first, ← partial_scaled (dχ.differentiable one_ne_zero)]
    exact congrArg (fun F : Space d →L[ℝ] ℝ => F (coord j))
      ((comp x).hasFDerivAt.const_mul r⁻¹).fderiv
  rw [second, first]
  simp only [abs_mul, abs_of_pos (inv_pos.mpr hr), sq, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (hA _) (inv_nonneg.mpr hr.le),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB _) (inv_nonneg.mpr hr.le))
      (inv_nonneg.mpr hr.le)⟩

private theorem partial_mul {f g : Space d → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin d) :
    partialD i (fun x => f x * g x) = fun x => f x * partialD i g x + g x * partialD i f x := by
  funext x
  simp [partialD, fderiv_fun_mul (hf x) (hg x)]

/-- Product rule including both mixed second-order terms of the generator. -/
theorem langevinGenerator_mul (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ)
    {f g : Space d → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : Space d) :
    langevinGenerator J R H (fun y => f y * g y) x =
      f x * langevinGenerator J R H g x + g x * langevinGenerator J R H f x +
      ∑ i, ∑ j, R i j * (partialD j f x * partialD i g x + partialD j g x * partialD i f x) := by
  have df := hf.differentiable (by norm_num)
  have dg := hg.differentiable (by norm_num)
  have mixed (i j) : partialD j (partialD i (fun y => f y * g y)) x =
      (f x * partialD j (partialD i g) x + partialD i g x * partialD j f x) +
      (g x * partialD j (partialD i f) x + partialD i f x * partialD j g x) := by
    have dgi := (partial_regular (n := 1) hg i).differentiable one_ne_zero
    have dfi := (partial_regular (n := 1) hf i).differentiable one_ne_zero
    rw [partial_mul df dg]
    change fderiv ℝ (fun y => _ + _) x (coord j) = _
    rw [fderiv_fun_add (f := fun y => f y * partialD i g y) (g := fun y => g y * partialD i f y) ((df x).mul (dgi x)) ((dg x).mul (dfi x))]
    exact congrArg₂ (· + ·) (congrFun (partial_mul df dgi j) x) (congrFun (partial_mul dg dfi j) x)
  unfold langevinGenerator
  simp_rw [mixed, partial_mul df dg, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- Construct a backward test when the truncated family has a uniform time derivative. -/
def localizedBackwardTest {T : ℝ} (r : ℝ) (hr : 0 < r)
    (u v : ℝ → Space d →ᵇ ℝ)
    (space : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ))
    (time : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s => spatialCutoff r hr * u s) (spatialCutoff r hr * v t) (Set.Icc 0 T) t) : BackwardTest d T where
  value t := spatialCutoff r hr * u t
  velocity t := spatialCutoff r hr * v t
  smooth t ht := (spatialCutoff_properties hr).1.mul (space t ht)
  compact _ _ := (spatialCutoff_properties hr).2.1.mul_right
  timeDeriv := time
  velocity_compact _ _ := (spatialCutoff_properties hr).2.1.mul_right

/-- Turn a uniformly time-differentiable bounded family into a compact backward test. -/
def cutoffBackwardTest {T : ℝ} (r : ℝ) (hr : 0 < r)
    (u v : ℝ → Space d →ᵇ ℝ)
    (space : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ))
    (time : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (v t) (Set.Icc 0 T) t) : BackwardTest d T :=
  localizedBackwardTest r hr u v space (fun t ht => (time t ht).const_mul _)

/-- Exact error introduced in the backward equation by spatial truncation. -/
theorem localizedBackwardTest_residual {T r : ℝ} (hr : 0 < r) (u v : ℝ → Space d →ᵇ ℝ)
    (space : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ))
    (time : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s => spatialCutoff r hr * u s) (spatialCutoff r hr * v t) (Set.Icc 0 T) t)
    (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Space d) :
    let χ := spatialCutoff (d := d) r hr
    (localizedBackwardTest r hr u v space time).residual (langevinGenerator J R H) t x =
      χ x * (v t x + langevinGenerator J R H (u t) x) + u t x * langevinGenerator J R H χ x +
      ∑ i, ∑ j, R i j * (partialD j χ x * partialD i (u t) x + partialD j (u t) x * partialD i χ x) := by
  intro χ
  change χ x * v t x + langevinGenerator J R H (fun y => χ y * u t y) x = _
  rw [langevinGenerator_mul J R H (f := (χ : Space d → ℝ)) (spatialCutoff_properties hr).1 (space t ht) x]
  ring

theorem cutoffBackwardTest_residual {T r : ℝ} (hr : 0 < r) (u v : ℝ → Space d →ᵇ ℝ)
    (space : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ))
    (time : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (v t) (Set.Icc 0 T) t)
    (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Space d) :
    let χ := spatialCutoff (d := d) r hr
    (cutoffBackwardTest r hr u v space time).residual (langevinGenerator J R H) t x =
      χ x * (v t x + langevinGenerator J R H (u t) x) + u t x * langevinGenerator J R H χ x +
      ∑ i, ∑ j, R i j * (partialD j χ x * partialD i (u t) x + partialD j (u t) x * partialD i χ x) :=
  localizedBackwardTest_residual hr u v space (fun t ht => (time t ht).const_mul _) J R H ht x

open Filter Topology

private theorem partial_germ {f g : Space d → ℝ} {x : Space d}
    (h : f =ᶠ[𝓝 x] g) (i : Fin d) : partialD i f =ᶠ[𝓝 x] partialD i g :=
  (h.fderiv (𝕜 := ℝ)).mono fun _ e => congrArg (fun F : Space d →L[ℝ] ℝ => F (coord i)) e

theorem generator_germ (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ)
    {f g : Space d → ℝ} {x : Space d} (h : f =ᶠ[𝓝 x] g) :
    langevinGenerator J R H f x = langevinGenerator J R H g x := by
  unfold langevinGenerator
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [(partial_germ h i).eq_of_nhds, (partial_germ (partial_germ h i) j).eq_of_nhds]

/-- Inside the inner ball the entire residual is preserved. Beyond the outer
ball it is zero, so new residual terms only need estimates in the annulus. -/
theorem localizedBackwardTest_regions {T r : ℝ} (hr : 0 < r) (u v : ℝ → Space d →ᵇ ℝ)
    (space : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ))
    (time : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s => spatialCutoff r hr * u s) (spatialCutoff r hr * v t) (Set.Icc 0 T) t)
    (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ) (t : ℝ) (x : Space d) :
    let M := (localizedBackwardTest r hr u v space time).residual (langevinGenerator J R H) t x
    (‖x‖ < r → M = v t x + langevinGenerator J R H (u t) x) ∧ (2*r < ‖x‖ → M = 0) := by
  let χ := spatialCutoff (d := d) r hr
  change (‖x‖ < r → χ x * v t x + langevinGenerator J R H (fun y => χ y * u t y) x = _) ∧
    (2*r < ‖x‖ → χ x * v t x + langevinGenerator J R H (fun y => χ y * u t y) x = 0)
  constructor
  · intro hx
    have e : (fun y => χ y * u t y) =ᶠ[𝓝 x] (u t : Space d → ℝ) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hx] with y hy
      rw [show χ y = 1 from ((spatialCutoff_properties hr).2.2 y).2.1 hy.le, one_mul]
    rw [generator_germ J R H e, show χ x = 1 from ((spatialCutoff_properties hr).2.2 x).2.1 hx.le, one_mul]
  · intro hx
    have e : (fun y => χ y * u t y) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt hx] with y hy
      rw [show χ y = 0 from ((spatialCutoff_properties hr).2.2 y).2.2 hy.le, zero_mul]
    rw [generator_germ J R H e, show χ x = 0 from ((spatialCutoff_properties hr).2.2 x).2.2 hx.le]
    have zeroPD (i : Fin d) : partialD i (fun _ : Space d => 0) = fun _ => 0 := by
      funext y
      simp [partialD]
    simp [langevinGenerator, zeroPD]

theorem cutoffBackwardTest_regions {T r : ℝ} (hr : 0 < r) (u v : ℝ → Space d →ᵇ ℝ)
    (space : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ))
    (time : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (v t) (Set.Icc 0 T) t)
    (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ) (t : ℝ) (x : Space d) :
    let M := (cutoffBackwardTest r hr u v space time).residual (langevinGenerator J R H) t x
    (‖x‖ < r → M = v t x + langevinGenerator J R H (u t) x) ∧ (2*r < ‖x‖ → M = 0) :=
  localizedBackwardTest_regions hr u v space (fun t ht => (time t ht).const_mul _) J R H t x

/-- Every compact terminal observable is preserved by all sufficiently large cutoffs. -/
theorem spatialCutoff_preserves_terminal {f : Space d → ℝ} (hc : HasCompactSupport f) :
    ∃ r₀ > (0 : ℝ), ∀ r (hr : 0 < r), r₀ ≤ r → ∀ x, spatialCutoff r hr x * f x = f x := by
  obtain ⟨r₀, pos, bound⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨r₀, pos, fun r hr h x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · rw [((spatialCutoff_properties hr).2.2 x).2.1 ((bound x hx).trans h), one_mul]
  · simp [image_eq_zero_of_notMem_tsupport hx]

/-- Uniform error after truncation. Only the closed annulus needs bounds on the
two terms generated by derivatives of the cutoff. -/
theorem localizedBackwardTest_bound {T r : ℝ} (hr : 0 < r) (u v : ℝ → Space d →ᵇ ℝ)
    (space : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ))
    (time : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt (fun s => spatialCutoff r hr * u s) (spatialCutoff r hr * v t) (Set.Icc 0 T) t)
    (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (base : ∀ x, ‖x‖ ≤ 2*r → |v t x + langevinGenerator J R H (u t) x| ≤ ε)
    (annulus : ∀ x : Space d, r ≤ ‖x‖ → ‖x‖ ≤ 2*r →
      let χ := spatialCutoff (d := d) r hr
      |u t x * langevinGenerator J R H χ x +
        ∑ i, ∑ j, R i j * (partialD j χ x * partialD i (u t) x + partialD j (u t) x * partialD i χ x)| ≤ δ)
    (x : Space d) :
    |(localizedBackwardTest r hr u v space time).residual (langevinGenerator J R H) t x| ≤ ε + δ := by
  have reg := localizedBackwardTest_regions hr u v space time J R H t x
  by_cases outside : 2*r < ‖x‖
  · rw [reg.2 outside, abs_zero]
    positivity
  have hx := le_of_not_gt outside
  by_cases inside : ‖x‖ < r
  · rw [reg.1 inside]
    linarith [base x hx]
  rw [localizedBackwardTest_residual hr u v space time J R H ht x, add_assoc]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (annulus x (le_of_not_gt inside) hx)
  rw [abs_mul, abs_of_nonneg ((spatialCutoff_properties hr).2.2 x).1.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((spatialCutoff_properties hr).2.2 x).1.2).trans (base x hx)

theorem cutoffBackwardTest_bound {T r : ℝ} (hr : 0 < r) (u v : ℝ → Space d →ᵇ ℝ)
    (space : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ))
    (time : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (v t) (Set.Icc 0 T) t)
    (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (base : ∀ x, ‖x‖ ≤ 2*r → |v t x + langevinGenerator J R H (u t) x| ≤ ε)
    (annulus : ∀ x : Space d, r ≤ ‖x‖ → ‖x‖ ≤ 2*r →
      let χ := spatialCutoff (d := d) r hr
      |u t x * langevinGenerator J R H χ x +
        ∑ i, ∑ j, R i j * (partialD j χ x * partialD i (u t) x + partialD j (u t) x * partialD i χ x)| ≤ δ)
    (x : Space d) :
    |(cutoffBackwardTest r hr u v space time).residual (langevinGenerator J R H) t x| ≤ ε + δ :=
  localizedBackwardTest_bound hr u v space (fun t ht => (time t ht).const_mul _) J R H ht hε hδ base annulus x

end TST.Langevin
