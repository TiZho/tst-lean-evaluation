module

public import TST.GibbsStationary
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
noncomputable section
namespace TST.RelativeDissipation
open MeasureTheory InformationTheory Filter Set GaussianModel Langevin Matrix Finset
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator

section Measures
variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]

/-- Distributional tension relative to the specified reference (16.5). -/
abbrev tension (Q P : Measure A) := klDiv Q P

theorem tension_spec (Q P : Measure A) [IsProbabilityMeasure Q] [IsProbabilityMeasure P] :
    0 ≤ tension Q P ∧ (tension Q P = 0 ↔ Q = P) ∧
    (tension Q P ≠ ∞ ↔ Q ≪ P ∧ Integrable (llr Q P) Q) ∧
    (Q ≪ P → (tension Q P).toReal = ∫ x, llr Q P x ∂Q) :=
  ⟨bot_le, klDiv_eq_zero_iff, klDiv_ne_top_iff, fun h => toReal_klDiv_of_measure_eq h (by simp)⟩

theorem tension_transport (Q P : Measure A) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (e : A ≃ᵐ B) : tension (Q.map e) (P.map e) = tension Q P := by
  apply le_antisymm (klDiv_map_le _ _ e.measurable)
  simpa using klDiv_map_le (Q.map e) (P.map e) e.symm.measurable

/-- Swapping a point mass and a reference giving that atom intermediate
probability exchanges a finite divergence with an infinite one. -/
theorem tension_asymmetry [MeasurableSingletonClass A] (P : Measure A) [IsProbabilityMeasure P]
    (x : A) (positive : 0 < P {x}) (below_one : P {x} < 1) :
    tension (Measure.dirac x) P ≠ ∞ ∧ tension P (Measure.dirac x) = ∞ := by
  constructor
  · apply klDiv_ne_top _ (integrable_dirac (by simp))
    intro s null
    have outside : x ∉ s := fun h =>
      positive.not_ge ((measure_mono (singleton_subset_iff.mpr h)).trans null.le)
    simp [Measure.dirac_apply, outside]
  · apply klDiv_of_not_ac
    intro ac
    have zero : P ({x}ᶜ : Set A) = 0 := ac (by simp)
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top P _), measure_univ] at zero
    exact below_one.not_ge (tsub_eq_zero_iff_le.mp zero)

end Measures
variable {d : ℕ}

def law (q : Space d → ℝ) : Measure (Space d) := volume.withDensity (fun x => ENNReal.ofReal (q x))

theorem integral_law {q : Space d → ℝ} (mq : Measurable q) (hq : ∀ x, 0 ≤ q x) (g : Space d → ℝ) :
    ∫ x, g x ∂law q = ∫ x, q x * g x := by
  rw [law, integral_withDensity_eq_integral_toReal_smul mq.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal, hq, smul_eq_mul]

/-- Finite measure-theoretic KL is the integral of the log ratio of the two actual densities. -/
theorem density_tension {q p : Space d → ℝ} (mq : Measurable q) (mp : Measurable p)
    (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 < p x)
    [IsProbabilityMeasure (law q)] [IsProbabilityMeasure (law p)]
    (finite : tension (law q) (law p) ≠ ∞) :
    Integrable (fun x => q x * Real.log (q x / p x)) ∧
    (tension (law q) (law p)).toReal = ∫ x, q x * Real.log (q x / p x) := by
  let f x := ENNReal.ofReal (q x / p x)
  have mf : Measurable f := (mq.div mp).ennreal_ofReal
  have factor : (law p).withDensity f = law q := by
    rw [law, ← withDensity_mul _ mp.ennreal_ofReal mf]
    congr 1
    funext x
    change ENNReal.ofReal (p x) * ENNReal.ofReal (q x / p x) = _
    rw [← ENNReal.ofReal_mul (hp x).le, mul_div_cancel₀ _ (hp x).ne']
  have ac := (klDiv_ne_top_iff.mp finite).1
  have rn := Measure.rnDeriv_withDensity (law p) mf
  rw [factor] at rn
  have logeq : llr (law q) (law p) =ᵐ[law q] fun x => Real.log (q x / p x) := by
    filter_upwards [ac.ae_le rn] with x hx
    simp [llr, hx, f, ENNReal.toReal_ofReal (div_pos (hq x) (hp x)).le]
  have hi := (klDiv_ne_top_iff.mp finite).2.congr logeq
  have weighted := (integrable_withDensity_iff_integrable_smul' mq.ennreal_ofReal
    (ae_of_all volume fun _ => ENNReal.ofReal_lt_top)).mp hi
  refine ⟨?_, ?_⟩
  · simpa [ENNReal.toReal_ofReal, fun x => (hq x).le, smul_eq_mul] using weighted
  · rw [toReal_klDiv_of_measure_eq ac (by simp), integral_congr_ae logeq, integral_law mq (fun x => (hq x).le)]

/-- Analytic hypotheses for coordinatewise whole-space integration by parts.
The three products ensure that no flux survives at infinity. -/
structure Parts (φ : Space d → ℝ) (F : Fin d → Space d → ℝ) : Prop where
  test_diff : Differentiable ℝ φ
  flux_diff : ∀ i, Differentiable ℝ (F i)
  left_int : ∀ i, Integrable (fun x => partialD i φ x * F i x)
  right_int : ∀ i, Integrable (fun x => φ x * partialD i (F i) x)
  product_int : ∀ i, Integrable (fun x => φ x * F i x)

def pairing (φ : Space d → ℝ) (F : Fin d → Space d → ℝ) (x : Space d) :=
  ∑ i, partialD i φ x * F i x

theorem Parts.integral {φ : Space d → ℝ} {F : Fin d → Space d → ℝ} (parts : Parts φ F) :
    (∫ x, φ x * divergence F x) = - ∫ x, pairing φ F x := by
  simp only [divergence, mul_sum, pairing]
  rw [integral_finsetSum _ (fun i _ => parts.right_int i),
    integral_finsetSum _ (fun i _ => parts.left_int i), ← sum_neg_distrib]
  exact sum_congr rfl fun i _ =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := coord i) (parts.left_int i)
      (parts.right_int i) (parts.product_int i) (fun x _ => parts.test_diff x)
      (fun x _ => parts.flux_diff i x)

def logRatio (q p : Space d → ℝ) (x : Space d) := Real.log (q x / p x)

def scoreVector (g : Space d → ℝ) (x : Space d) (i : Fin d) := partialD i g x

def densityTension (p : Space d → ℝ) (x : Space d) := - scoreVector (fun y => Real.log (p y)) x

def fisherDensity (R : Matrix (Fin d) (Fin d) ℝ) (q p : Space d → ℝ) (x : Space d) :=
  let v := scoreVector (logRatio q p) x
  q x * (v ⬝ᵥ (R *ᵥ v))

def fisher (R : Matrix (Fin d) (Fin d) ℝ) (q p : Space d → ℝ) := ∫ x, fisherDensity R q p x

theorem fisher_nonneg {R : Matrix (Fin d) (Fin d) ℝ} (pos : R.PosSemidef)
    {q p : Space d → ℝ} (hq : ∀ x, 0 ≤ q x) : 0 ≤ fisher R q p :=
  integral_nonneg fun x => mul_nonneg (hq x) (by simpa using pos.dotProduct_mulVec_nonneg (scoreVector (logRatio q p) x))

theorem fisher_tensions (R : Matrix (Fin d) (Fin d) ℝ) {q p : Space d → ℝ}
    (dq : Differentiable ℝ q) (dp : Differentiable ℝ p) (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 < p x) :
    fisher R q p = ∫ x, (let v := densityTension q x - densityTension p x; v ⬝ᵥ (R *ᵥ v)) ∂law q := by
  have ratio : logRatio q p = fun x => Real.log (q x) - Real.log (p x) :=
    funext fun x => Real.log_div (hq x).ne' (hp x).ne'
  have scores x : densityTension q x - densityTension p x = - scoreVector (logRatio q p) x := by
    ext i
    simp only [densityTension, scoreVector, Pi.sub_apply, Pi.neg_apply, ratio, partialD,
      fderiv_fun_sub ((dq x).log (hq x).ne') ((dp x).log (hp x).ne'), sub_apply]
    ring
  rw [integral_law dq.continuous.measurable (fun x => (hq x).le)]
  simp only [scores, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, fisher, fisherDensity]

/-- Product rule for the physical probability current. Only the stationary
current survives in addition to the negative relative Fisher integrand. -/
private theorem current_pairing (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ)
    {q p : Space d → ℝ} (dq : Differentiable ℝ q) (dp : Differentiable ℝ p)
    (hq : ∀ x, 0 < q x) (hp : ∀ x, 0 < p x) (x : Space d) :
    pairing (fun y => logRatio q p y + 1) (current J R H q) x =
      pairing (fun y => q y / p y) (current J R H p) x - fisherDensity R q p x := by
  let f y := q y / p y
  let v := scoreVector (logRatio q p) x
  have df : Differentiable ℝ f := by
    have eq : f = q * p⁻¹ := funext fun _ => div_eq_mul_inv ..
    rw [eq]
    exact dq.mul (dp.inv fun y => (hp y).ne')
  have hf : 0 < f x := div_pos (hq x) (hp x)
  have product : (fun y => p y * f y) = q := funext fun y => mul_div_cancel₀ _ (hp y).ne'
  have prodAt := congrFun product x
  have dprod j : partialD j q x = p x * partialD j f x + f x * partialD j p x := by
    conv_lhs => rw [← product]
    have der := ((dp x).hasFDerivAt.mul (df x).hasFDerivAt).fderiv
    simp only [Pi.mul_def] at der
    simp [partialD, der, smul_eq_mul]
  have dlog i : f x * v i = partialD i f x := by
    change f x * (fderiv ℝ (fun y => Real.log (f y)) x (coord i)) = _
    rw [fderiv.log (df x) hf.ne']
    simp [partialD, smul_eq_mul, hf.ne']
  have flux i : current J R H q i x =
      f x * current J R H p i x - q x * (R *ᵥ v) i := by
    simp only [current, mulVec, dotProduct, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    rw [dprod, ← dlog, ← prodAt]
    ring
  change (∑ i, partialD i (fun y => logRatio q p y + 1) x * current J R H q i x) =
    (∑ i, partialD i f x * current J R H p i x) - q x * (v ⬝ᵥ (R *ᵥ v))
  simp only [partialD, fderiv_add_const, dotProduct, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  change v i * current J R H q i x = partialD i f x * current J R H p i x - _
  rw [flux, ← dlog]
  ring

theorem entropy_production (J R : Matrix (Fin d) (Fin d) ℝ) (skew : J.transpose = -J)
    {H : Space d → ℝ} (hH : ContDiff ℝ 2 H) {Z : ℝ} (hZ : 0 < Z)
    {q : Space d → ℝ} (dq : Differentiable ℝ q) (hq : ∀ x, 0 < q x)
    (evolving : Parts (fun x => logRatio q (density H Z) x + 1) (current J R H q))
    (reference : Parts (fun x => q x / density H Z x) (current J R H (density H Z))) :
    Integrable (fisherDensity R q (density H Z)) ∧
    (∫ x, (logRatio q (density H Z) x + 1) * (-divergence (current J R H q) x)) =
      -fisher R q (density H Z) := by
  let p := density H Z
  have dp : Differentiable ℝ p := ((hH.differentiable (by decide)).neg.exp).const_mul _
  have hp (x) : 0 < p x := mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
  have split := current_pairing J R H dq dp hq hp
  have iref : Integrable (pairing (fun y => q y / p y) (current J R H p)) :=
    integrable_finsetSum univ fun i _ => reference.left_int i
  have ievo := integrable_finsetSum univ fun i _ => evolving.left_int i
  have finite : Integrable (fisherDensity R q p) := by
    apply (iref.sub ievo).congr
    filter_upwards with x
    change pairing _ _ x - pairing _ _ x = fisherDensity R q p x
    linarith [split x]
  have zero := reference.integral
  simp only [stationary J R skew hH Z, mul_zero, integral_zero] at zero
  have rate := evolving.integral
  simp only [mul_neg, integral_neg, rate, neg_neg]
  refine ⟨finite, ?_⟩
  change (∫ x, pairing _ _ x) = -∫ x, fisherDensity R q p x
  rw [integral_congr_ae (ae_of_all _ split)]
  rw [integral_sub iref finite]
  linarith

/-- Differentiate KL along a continuity equation with an arbitrary flux.
The reference law is fixed and need not be given in Gibbs form. -/
theorem flux_derivative {p : Space d → ℝ} (mp : Measurable p) (hp : ∀ x, 0 < p x)
    [IsProbabilityMeasure (law p)] (q : ℝ → Space d → ℝ)
    (flux : ℝ → Fin d → Space d → ℝ) {t : ℝ} {U : Set ℝ} (nh : U ∈ 𝓝 t)
    (mq : ∀ s ∈ U, Measurable (q s)) (hq : ∀ s ∈ U, ∀ x, 0 < q s x)
    (prob : ∀ s ∈ U, IsProbabilityMeasure (law (q s)))
    (finite : ∀ s ∈ U, tension (law (q s)) (law p) ≠ ∞)
    (forward : ∀ᵐ x ∂volume, ∀ s ∈ U, HasDerivAt (fun u => q u x)
      (-divergence (flux s) x) s)
    (evolving : Parts (fun x => logRatio (q t) p x + 1) (flux t))
    (bound : Space d → ℝ) (bound_int : Integrable bound)
    (dominated : ∀ᵐ x ∂volume, ∀ s ∈ U, |(logRatio (q s) p x + 1) *
      (-divergence (flux s) x)| ≤ bound x) :
    HasDerivAt (fun s => (tension (law (q s)) (law p)).toReal)
      (∫ x, (logRatio (q t) p x + 1) * (-divergence (flux t) x)) t := by
  let F s x := q s x * logRatio (q s) p x
  let rate s x := (logRatio (q s) p x + 1) * (-divergence (flux s) x)
  have ht := mem_of_mem_nhds nh
  have entropy (s) (hs : s ∈ U) : Integrable (F s) ∧
      (tension (law (q s)) (law p)).toReal = ∫ x, F s x := by
    let := prob s hs
    exact density_tension (mq s hs) mp (hq s hs) hp (finite s hs)
  have rate_int : Integrable (rate t) := by
    have right := integrable_finsetSum univ fun i _ => evolving.right_int i
    apply right.neg.congr
    filter_upwards with x
    simp only [rate, divergence, mul_neg, mul_sum, Pi.neg_apply]
  have diff : ∀ᵐ x ∂volume, ∀ s ∈ U, HasDerivAt (fun u => F u x) (rate s x) s := by
    filter_upwards [forward] with x hx s hs
    have d := hx s hs
    have h := d.mul ((d.div_const (p x)).log (div_pos (hq s hs x) (hp x)).ne')
    apply h.congr_deriv
    change _ = (Real.log (q s x / p x) + 1) * _
    field_simp [(hp x).ne', (hq s hs x).ne']
    ring
  have near : ∀ᶠ s in 𝓝 t, s ∈ U := nh
  have deriv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := rate)
    nh (near.mono fun s hs => (entropy s hs).1.aestronglyMeasurable) (entropy t ht).1
    rate_int.aestronglyMeasurable dominated bound_int diff).2
  exact deriv.congr_of_eventuallyEq (near.mono fun s hs => (entropy s hs).2)

/-- 16.6 at an interior time. The density solves the forward equation with the
current of 16.2. A local integrable bound permits differentiation under the
integral, and the two whole-space integration-by-parts tests control the boundary. -/
theorem fixed_reference_dissipation (J R : Matrix (Fin d) (Fin d) ℝ)
    (skew : J.transpose = -J) (pos : R.PosSemidef)
    {H : Space d → ℝ} (hH : ContDiff ℝ 2 H) {Z : ℝ} (hZ : 0 < Z)
    (mass : ∫ x, Real.exp (-H x) = Z) (q : ℝ → Space d → ℝ)
    {t : ℝ} {U : Set ℝ} (nh : U ∈ 𝓝 t)
    (dq : ∀ s ∈ U, Differentiable ℝ (q s)) (hq : ∀ s ∈ U, ∀ x, 0 < q s x)
    (prob : ∀ s ∈ U, IsProbabilityMeasure (law (q s)))
    (finite : ∀ s ∈ U, tension (law (q s)) (gibbs H Z) ≠ ∞)
    (forward : ∀ᵐ x ∂volume, ∀ s ∈ U, HasDerivAt (fun u => q u x)
      (-divergence (current J R H (q s)) x) s)
    (evolving : Parts (fun x => logRatio (q t) (density H Z) x + 1) (current J R H (q t)))
    (reference : Parts (fun x => q t x / density H Z x) (current J R H (density H Z)))
    (bound : Space d → ℝ) (bound_int : Integrable bound)
    (dominated : ∀ᵐ x ∂volume, ∀ s ∈ U, |(logRatio (q s) (density H Z) x + 1) *
      (-divergence (current J R H (q s)) x)| ≤ bound x) :
    HasDerivAt (fun s => (tension (law (q s)) (gibbs H Z)).toReal)
      (-fisher R (q t) (density H Z)) t ∧
    0 ≤ fisher R (q t) (density H Z) := by
  let p := density H Z
  have hp (x) : 0 < p x := mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
  have mp : Measurable p := (continuous_const.mul (Real.continuous_exp.comp hH.continuous.neg)).measurable
  let : IsProbabilityMeasure (law p) := gibbs_probability mass hZ
  have deriv := flux_derivative mp hp q (fun s => current J R H (q s)) nh
    (fun s hs => (dq s hs).continuous.measurable) hq prob finite forward evolving
    bound bound_int dominated
  have ht := mem_of_mem_nhds nh
  have production := entropy_production J R skew hH hZ (dq t ht) (hq t ht) evolving reference
  exact ⟨deriv.congr_deriv production.2, fisher_nonneg pos (fun x => (hq t ht x).le)⟩

end TST.RelativeDissipation
