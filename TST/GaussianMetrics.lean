module

public import TST.GaussianJKO

@[expose] public section
noncomputable section
namespace TST.GaussianMetrics
open GaussianModel GaussianJKO MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Matrix

local notation "γ" => gaussianReal 0 1

/-- All Gaussian laws below use the standard deviation as second parameter. -/
def law (m s : ℝ) := gaussianReal m (varianceParam s)

theorem sample_law (m s : ℝ) :
    MeasurePreserving (fun z : ℝ => m + s*z) γ (law m s) := by
  refine ⟨by fun_prop, ?_⟩
  change Measure.map ((m + ·) ∘ (s * ·)) γ = _
  rw [← Measure.map_map (show Measurable (fun x : ℝ => m + x) by fun_prop)
    (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
  simp [law, varianceParam]
  rfl

theorem second_moment : (∫ z, z^2 ∂γ) = 1 := by
  have v := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at v
  simpa using v

private def M (t : ℝ) := Real.exp (t^2/2)

private theorem deriv_M (t : ℝ) : HasDerivAt M (t * M t) t := by
  apply (((hasDerivAt_id' t).pow 2).div_const 2).exp.congr_deriv
  simp [M, mul_comm]

private theorem mgf_eq : mgf (fun x : ℝ => x) γ = M := by
  rw [mgf_fun_id_gaussianReal]
  simp
  rfl

private theorem third_deriv :
    iteratedDeriv 3 M = fun t => (3*t + t^3) * M t := by
  have d1 : deriv M = fun t => t * M t := funext fun t => (deriv_M t).deriv
  have d2 : deriv (fun t => t * M t) = fun t => (1 + t^2) * M t := by
    funext t
    apply ((hasDerivAt_id' t).mul (deriv_M t)).deriv.trans
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, d1, d2]
  funext t
  apply ((((hasDerivAt_id' t).pow 2).const_add 1).mul (deriv_M t)).deriv.trans
  simp only [Pi.pow_apply]
  ring

theorem third_moment : (∫ z, z^3 ∂γ) = 0 := by
  have e := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := γ) (by simp) 3
  rw [mgf_eq, third_deriv] at e
  simpa using e.symm

theorem fourth_moment : (∫ z, z^4 ∂γ) = 3 := by
  have e := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := γ) (by simp) 4
  rw [mgf_eq, iteratedDeriv_succ, third_deriv] at e
  have d := (((hasDerivAt_id' (0 : ℝ)).const_mul 3).add
    ((hasDerivAt_id' (0 : ℝ)).pow 3)).mul (deriv_M 0)
  exact e.symm.trans (d.deriv.trans (by norm_num [M]))

private theorem integrable_pow (n : ℕ) : Integrable (fun z : ℝ => z^n) γ :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun z : ℝ => z) (by simp) n

def logDensity (m ρ x : ℝ) :=
  Real.log (gaussianPDFReal m (varianceParam (Real.exp ρ)) x)

theorem logDensity_eq (m ρ x : ℝ) :
    logDensity m ρ x = -Real.log (2*Real.pi)/2 - ρ - (x-m)^2 / (2*(Real.exp ρ)^2) := by
  change Real.log ((Real.sqrt (2*Real.pi*(Real.exp ρ)^2))⁻¹ *
    Real.exp (-(x-m)^2 / (2*(Real.exp ρ)^2))) = _
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_exp, Real.log_exp]
  push_cast
  ring

theorem mean_derivative (m ρ x : ℝ) :
    HasDerivAt (fun a => logDensity a ρ x) ((x-m)/(Real.exp ρ)^2) m := by
  simp_rw [logDensity_eq]
  apply (((((hasDerivAt_id' m).const_sub x).pow 2).div_const
    (2*(Real.exp ρ)^2)).const_sub (-Real.log (2*Real.pi)/2 - ρ)).congr_deriv
  ring

theorem logScale_derivative (m ρ x : ℝ) :
    HasDerivAt (fun r => logDensity m r x) (-1 + (x-m)^2/(Real.exp ρ)^2) ρ := by
  simp_rw [logDensity_eq]
  have d := ((hasDerivAt_id' ρ).exp.pow 2).const_mul 2
  apply (((hasDerivAt_id' ρ).const_sub (-Real.log (2*Real.pi)/2)).sub
    ((hasDerivAt_const ρ ((x-m)^2)).div d (by simp only [Pi.pow_apply]; positivity))).congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Fisher matrix given the two partial derivatives of the log density. -/
def information (P : Measure ℝ) (u v : ℝ → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![∫ x, u x ^ 2 ∂P, ∫ x, u x * v x ∂P;
     ∫ x, u x * v x ∂P, ∫ x, v x ^ 2 ∂P]

def fisher (m ρ : ℝ) := information (law m (Real.exp ρ))
  (fun x => deriv (fun a => logDensity a ρ x) m)
  (fun x => deriv (fun r => logDensity m r x) ρ)

private theorem expectation (m s : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂law m s) = ∫ z, f (m+s*z) ∂γ := by
  rw [← (sample_law m s).map_eq, integral_map (by fun_prop) hf.aestronglyMeasurable]

private theorem mean_square (m : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, ((x-m)/s^2)^2 ∂law m s) = (s^2)⁻¹ := by
  rw [expectation _ _ _ (by fun_prop)]
  have eq (z : ℝ) : ((m+s*z-m)/s^2)^2 = (s^2)⁻¹ * z^2 := by field_simp; ring
  simp_rw [eq]
  rw [integral_const_mul, second_moment, mul_one]

private theorem cross (m : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, (x-m)/s^2 * (-1+(x-m)^2/s^2) ∂law m s) = 0 := by
  rw [expectation _ _ _ (by fun_prop)]
  have eq (z : ℝ) : (m+s*z-m)/s^2 * (-1+(m+s*z-m)^2/s^2) = s⁻¹ * (z^3-z) := by
    field_simp
    ring
  simp_rw [eq]
  have hi : Integrable (fun z : ℝ => z) γ := (memLp_id_gaussianReal 2).integrable one_le_two
  rw [integral_const_mul, integral_sub (integrable_pow 3) hi, third_moment, integral_id_gaussianReal]
  ring

private theorem scale_square (m : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ x, (-1+(x-m)^2/s^2)^2 ∂law m s) = 2 := by
  rw [expectation _ _ _ (by fun_prop)]
  have eq (z : ℝ) : (-1+(m+s*z-m)^2/s^2)^2 = z^4 - 2*z^2 + 1 := by
    field_simp
    ring
  simp_rw [eq]
  have hi := (integrable_pow 2).const_mul 2
  have hi' : Integrable (fun z : ℝ => z^4 - 2*z^2) γ := (integrable_pow 4).sub hi
  rw [integral_add hi' (integrable_const (1:ℝ)),
    integral_sub (integrable_pow 4) hi, integral_const_mul, fourth_moment, second_moment]
  norm_num

/-- Proposition 23.4, Fisher information in mean and log scale. -/
theorem fisher_eq (m ρ : ℝ) : fisher m ρ = !![((Real.exp ρ)^2)⁻¹, 0; 0, 2] := by
  unfold fisher information
  simp_rw [(mean_derivative _ _ _).deriv, (logScale_derivative _ _ _).deriv,
    mean_square _ (Real.exp_pos _), cross _ (Real.exp_pos _), scale_square _ (Real.exp_pos _)]

section Redundancy

/-- Example 23.5. The observable law depends only on the sum. -/
def regime (a b : ℝ) := law (a+b) 1

def redundantFisher (a b : ℝ) := information (regime a b)
  (fun x => deriv (fun u => logDensity (u+b) 0 x) a)
  (fun x => deriv (fun v => logDensity (a+v) 0 x) b)

theorem redundant_fisher (a b : ℝ) : redundantFisher a b = !![1, 1; 1, 1] := by
  have da (x : ℝ) : deriv (fun u => logDensity (u+b) 0 x) a = x - (a+b) := by
    have d := (mean_derivative (a+b) 0 x).comp a ((hasDerivAt_id' a).add_const b)
    simpa [Function.comp_def] using d.deriv
  have db (x : ℝ) : deriv (fun v => logDensity (a+v) 0 x) b = x - (a+b) := by
    have d := (mean_derivative (a+b) 0 x).comp b ((hasDerivAt_id' b).const_add a)
    simpa [Function.comp_def] using d.deriv
  have sq : (∫ x, (x-(a+b))^2 ∂regime a b) = 1 := by
    simpa [regime] using mean_square (a+b) (s := 1) zero_lt_one
  simp only [redundantFisher, information, da, db, ← pow_two, sq]

theorem redundant_kernel (a b u v : ℝ) :
    redundantFisher a b *ᵥ ![u,v] = 0 ↔ u+v = 0 := by
  rw [redundant_fisher]
  simp [funext_iff, Fin.forall_fin_two]

theorem same_regime (a b c d : ℝ) : regime a b = regime c d ↔ a+b = c+d := by
  simp [regime, law, gaussianReal_ext_iff]

theorem shift_invariant (a b t : ℝ) : regime (a+t) (b-t) = regime a b :=
  (same_regime _ _ _ _).mpr (by ring)

def descends (L : ℝ → ℝ → ℝ) := ∃ f : Measure ℝ → ℝ, ∀ a b, L a b = f (regime a b)

theorem factor_iff (L : ℝ → ℝ → ℝ) :
    descends L ↔ ∃ g : ℝ → ℝ, ∀ a b, L a b = g (a+b) := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun s => f (law s 1), hf⟩
  · rintro ⟨g, hg⟩
    refine ⟨fun P => g (∫ x, x ∂P), fun a b => ?_⟩
    simp [regime, law, hg a b]

theorem first_not_identifiable : ¬ descends (fun a _ => a) := by
  rintro ⟨f, hf⟩
  have e := hf 1 (-1)
  rw [(same_regime 1 (-1) 0 0).mpr (by norm_num), ← hf 0 0] at e
  norm_num at e

theorem quadratic_identifiable : descends (fun a b => (a+b)^2/2) :=
  (factor_iff _).mpr ⟨fun s => s^2/2, fun _ _ => rfl⟩

end Redundancy

section Transport

def sample (m s z : ℝ) := line (m + s*z)

theorem sample_normal (m s : ℝ) : MeasurePreserving (sample m s) γ (normal m s) := by
  have mp : MeasurePreserving line (law m s) (normal m s) := ⟨line.measurable, rfl⟩
  exact mp.comp (sample_law m s)

/-- One half of the mean cost plus the two centered marginal terms. -/
private def potential (m s a b : ℝ) (x : Space 1) :=
  (m-a)^2/2 + 2*(m-a)*(x 0-m) + ((s-b)/s)*(x 0-m)^2

variable {m s a b : ℝ}

private theorem sample_potential (m a b : ℝ) (hs : 0 < s) (z : ℝ) :
    potential m s a b (sample m s z) =
      (m-a)^2/2 + (2*(m-a)*s)*z + ((s-b)*s)*z^2 := by
  change (m-a)^2/2 + 2*(m-a)*(m+s*z-m) + ((s-b)/s)*(m+s*z-m)^2 = _
  field_simp
  ring

private theorem marginal (m a b : ℝ) (hs : 0 < s) :
    Integrable (potential m s a b) (normal m s) ∧
    (∫ x, potential m s a b x ∂normal m s) = (m-a)^2/2 + (s-b)*s := by
  have mp := sample_normal m s
  have meas : Measurable (potential m s a b) := by unfold potential; fun_prop
  have i₁ : Integrable (fun z : ℝ => z) γ := (memLp_id_gaussianReal 2).integrable one_le_two
  have i₂ := (integrable_pow 2).const_mul ((s-b)*s)
  have i₃ := i₁.const_mul (2*(m-a)*s)
  have i₄ : Integrable (fun z : ℝ => (m-a)^2/2 + (2*(m-a)*s)*z) γ :=
    (integrable_const _).add i₃
  constructor
  · apply (mp.integrable_comp meas.aestronglyMeasurable).mp
    simp only [Function.comp_def, sample_potential m a b hs]
    exact i₄.add i₂
  · rw [← mp.map_eq, integral_map mp.measurable.aemeasurable meas.aestronglyMeasurable]
    simp_rw [sample_potential m a b hs]
    rw [integral_add i₄ i₂, integral_add (integrable_const _) i₃, integral_const_mul,
      integral_const_mul, integral_id_gaussianReal, second_moment]
    simp

private theorem gap (m a : ℝ) (hs : 0 < s) (hb : 0 < b) (x y : Space 1) :
    GaussianFlow.quad 1 (x-y) =
      potential m s a b x + potential a b m s y +
        s*b*((x 0-m)/s - (y 0-a)/b)^2 := by
  rw [quad_line]
  unfold potential
  field_simp
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → Space 1}

private theorem joint (hs : 0 < s) (hb : 0 < b)
    (mx : MeasurePreserving X P (normal m s)) (my : MeasurePreserving Y P (normal a b)) :
    let F ω := potential m s a b (X ω) + potential a b m s (Y ω)
    Integrable F P ∧ (∫ ω, F ω ∂P) = (m-a)^2 + (s-b)^2 := by
  intro F
  obtain ⟨ix, ex⟩ := marginal m a b hs
  obtain ⟨iy, ey⟩ := marginal a m s hb
  have iu : Integrable (fun ω => potential m s a b (X ω)) P :=
    (mx.integrable_comp ix.aestronglyMeasurable).mpr ix
  have iv : Integrable (fun ω => potential a b m s (Y ω)) P :=
    (my.integrable_comp iy.aestronglyMeasurable).mpr iy
  refine ⟨iu.add iv, ?_⟩
  unfold F
  rw [integral_add iu iv, ← integral_map mx.measurable.aemeasurable
    (mx.map_eq.symm ▸ ix.aestronglyMeasurable), ← integral_map my.measurable.aemeasurable
    (my.map_eq.symm ▸ iy.aestronglyMeasurable), mx.map_eq, my.map_eq, ex, ey]
  ring

/-- The expected cost of using a single standard normal for both laws. -/
theorem common_sample_cost (m a : ℝ) (hs : 0 < s) (hb : 0 < b) :
    (∫⁻ z, ENNReal.ofReal (GaussianFlow.quad 1 (sample m s z - sample a b z)) ∂γ) =
      ENNReal.ofReal ((m-a)^2 + (s-b)^2) := by
  have mx := sample_normal m s
  have my := sample_normal a b
  obtain ⟨hi, he⟩ := joint hs hb mx my
  have eq (z : ℝ) : GaussianFlow.quad 1 (sample m s z - sample a b z) =
      potential m s a b (sample m s z) + potential a b m s (sample a b z) := by
    rw [gap m a hs hb]
    have id (u v : ℝ) (hv : 0 < v) : (sample u v z 0 - u)/v = z := by
      change (u + v*z - u)/v = z
      field_simp
      ring
    rw [id m s hs, id a b hb, sub_self]
    ring
  simp_rw [eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hi, he]
  exact ae_of_all _ fun z => by
    simp only [Pi.zero_apply, ← eq, quad_line]
    exact sq_nonneg _

/-- Exact squared transport cost. The residual for any coupling is
nonnegative, and vanishes on the common standard normal sample. -/
theorem wasserstein_sq (m a : ℝ) (hs : 0 < s) (hb : 0 < b) :
    Transport.squared 1 (normal m s) (normal a b) =
      ENNReal.ofReal ((m-a)^2 + (s-b)^2) := by
  apply le_antisymm
  · have mx := sample_normal m s
    have my := sample_normal a b
    have upper := Transport.squared_le_joint 1 γ mx.measurable my.measurable
    rw [mx.map_eq, my.map_eq] at upper
    exact upper.trans_eq (common_sample_cost m a hs hb)
  · unfold Transport.squared
    apply le_iInf
    intro π
    have mx : MeasurePreserving Prod.fst π.law (normal m s) := ⟨measurable_fst, π.fst⟩
    have my : MeasurePreserving Prod.snd π.law (normal a b) := ⟨measurable_snd, π.snd⟩
    obtain ⟨hi, he⟩ := joint hs hb mx my
    have ic : Integrable (fun z => GaussianFlow.quad 1 (z.1-z.2)) π.law := by
      simp_rw [quad_line]
      exact ((((normal_moment m s).comp_measurePreserving mx).sub
        ((normal_moment a b).comp_measurePreserving my)).continuousLinearMap_comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal ic, ← he]
    · apply ENNReal.ofReal_le_ofReal
      apply integral_mono hi ic
      intro z
      dsimp only
      rw [gap m a hs hb]
      exact le_add_of_nonneg_right (by positivity)
    · exact ae_of_all _ fun z => by simp only [Pi.zero_apply, quad_line]; exact sq_nonneg _

/-- Proposition 23.4. Along any differentiable path of means and
log scales the squared metric speed is μ'² + exp(ρ)² ρ'². -/
theorem wasserstein_speed {μ ρ : ℝ → ℝ} {u v t : ℝ}
    (dm : HasDerivAt μ u t) (dr : HasDerivAt ρ v t) :
    Tendsto (fun h => (Transport.squared 1
        (normal (μ (t+h)) (Real.exp (ρ (t+h)))) (normal (μ t) (Real.exp (ρ t)))).toReal / h^2)
      (𝓝[≠] 0) (𝓝 (u^2 + Real.exp (ρ t)^2 * v^2)) := by
  rw [← mul_pow]
  apply ((dm.tendsto_slope_zero.pow 2).add (dr.exp.tendsto_slope_zero.pow 2)).congr'
  filter_upwards with h
  rw [wasserstein_sq _ _ (Real.exp_pos _) (Real.exp_pos _), ENNReal.toReal_ofReal (by positivity)]
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

end Transport

theorem fisher_form (m ρ u v : ℝ) :
    ![u,v] ⬝ᵥ (fisher m ρ *ᵥ ![u,v]) = u^2 / (Real.exp ρ)^2 + 2*v^2 := by
  rw [fisher_eq]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- Even allowing the rescaling to depend on the base point, the
two quadratic forms cannot agree in all tangent directions. -/
theorem not_proportional (m ρ : ℝ) :
    ¬ ∃ c : ℝ, ∀ u v : ℝ, u^2 + Real.exp ρ^2 * v^2 =
      c * (![u,v] ⬝ᵥ (fisher m ρ *ᵥ ![u,v])) := by
  rintro ⟨c, h⟩
  have hm := h 1 0
  have hs := h 0 1
  rw [fisher_form] at hm hs
  have hp := Real.exp_pos ρ
  field_simp at hm hs
  nlinarith [sq_pos_of_pos hp]

end TST.GaussianMetrics
