module

public import TST.JKO

@[expose] public section
noncomputable section
namespace TST.GaussianJKO
open GaussianModel Langevin RelativeDissipation MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace

/-- Identify the real line with the one-dimensional space of chapter 22. -/
def line : ℝ ≃ᵐ Space 1 where
  toFun x := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => x)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; exact congrArg (fun j => x j) (Subsingleton.elim _ _)
  measurable_toFun := (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.measurable.comp
    (Measurable.of_eval fun _ => measurable_id)
  measurable_invFun := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable

def varianceParam (s : ℝ) : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩

def normal (m s : ℝ) := (gaussianReal m (varianceParam s)).map line

instance (m s : ℝ) : IsProbabilityMeasure (normal m s) :=
  (Measure.isProbabilityMeasure_map_iff line.measurable.aemeasurable).mpr inferInstance

variable {a b m s σ h : ℝ}

private theorem var_ne (hs : 0 < s) : varianceParam s ≠ 0 :=
  fun e => (sq_pos_of_pos hs).ne' (congrArg NNReal.toReal e)

theorem normal_moment (m s : ℝ) : MemLp id 2 (normal m s) := by
  rw [normal, memLp_map_measure_iff measurable_id.aestronglyMeasurable line.measurable.aemeasurable]
  refine (memLp_id_gaussianReal' 2 (by norm_num)).norm.mono'
    line.measurable.aestronglyMeasurable ?_
  filter_upwards with x
  simp [EuclideanSpace.norm_eq, line, Real.sqrt_sq_eq_abs]

theorem normal_ac (m a : ℝ) (hs : 0 < s) (hb : 0 < b) : normal m s ≪ normal a b :=
  ((gaussianReal_absolutelyContinuous m (var_ne hs)).trans
    (gaussianReal_absolutelyContinuous' a (var_ne hb))).map line.measurable

def offset (s : ℝ) := Real.log (Real.sqrt (2 * Real.pi * s^2))⁻¹

def potential (m s σ : ℝ) (x : Space 1) :=
  (offset s - offset σ) - (x 0 - m)^2 / (2*s^2) + (x 0)^2 / (2*σ^2)

private theorem log_pdf (m x : ℝ) (hs : 0 < s) :
    Real.log (gaussianPDFReal m (varianceParam s) x) =
      offset s - (x - m)^2 / (2*s^2) := by
  change Real.log ((Real.sqrt (2 * Real.pi * s^2))⁻¹ *
    Real.exp (-(x - m)^2 / (2*s^2))) = _
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, neg_div, sub_eq_add_neg]
  rfl

theorem normal_llr (m : ℝ) (hs : 0 < s) (hσ : 0 < σ) :
    llr (normal m s) (normal 0 σ) =ᵐ[normal 0 σ] potential m s σ := by
  let G := gaussianReal m (varianceParam s)
  let P := gaussianReal 0 (varianceParam σ)
  have gp : G ≪ volume := gaussianReal_absolutelyContinuous _ (var_ne hs)
  have pp : P ≪ volume := gaussianReal_absolutelyContinuous _ (var_ne hσ)
  apply line.measurableEmbedding.ae_map_iff.mpr
  filter_upwards [line.measurableEmbedding.rnDeriv_map G P, Measure.rnDeriv_eq_div gp pp,
    pp.ae_le (rnDeriv_gaussianReal m (varianceParam s)),
    pp.ae_le (rnDeriv_gaussianReal 0 (varianceParam σ))] with x hx hd hg hp
  change Real.log (((G.map line).rnDeriv (P.map line) (line x)).toReal) = _
  rw [hx, hd, hg, hp, ENNReal.toReal_div, toReal_gaussianPDF, toReal_gaussianPDF,
    Real.log_div (gaussianPDFReal_pos _ _ _ (var_ne hs)).ne'
      (gaussianPDFReal_pos _ _ _ (var_ne hσ)).ne', log_pdf _ _ hs, log_pdf _ _ hσ]
  unfold potential
  change _ = _ - (x - m)^2 / _ + x^2 / _
  ring

theorem potential_integrable {q : Measure (Space 1)} [IsProbabilityMeasure q]
    (hq : MemLp id 2 q) (m s σ : ℝ) : Integrable (potential m s σ) q := by
  have hp : MemLp (fun x : Space 1 => x 0) 2 q :=
    hq.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  exact ((integrable_const _).sub ((hp.sub (memLp_const m)).integrable_sq.div_const _)).add
    (hp.integrable_sq.div_const _)

section ChangeReference
variable {q g p : Measure (Space 1)} [IsProbabilityMeasure q] [IsProbabilityMeasure g]
  [IsProbabilityMeasure p] {L : Space 1 → ℝ}

/-- The exact change of reference for a finite-KL competitor. -/
theorem change_reference (ac : p ≪ g) (eq : llr g p =ᵐ[p] L)
    (iq : Integrable L q) (fin : tension q p ≠ ∞) :
    tension q g ≠ ∞ ∧
    (tension q p).toReal = (tension q g).toReal + ∫ x, L x ∂q := by
  obtain ⟨qp, hi⟩ := klDiv_ne_top_iff.mp fin
  have qg := qp.trans ac
  let : q.HaveLebesgueDecomposition g := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  let : g.HaveLebesgueDecomposition p := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have sub : llr q g =ᵐ[q] fun x => llr q p x - L x := by
    filter_upwards [qp.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := p) qg), qp.ae_le eq,
      Measure.rnDeriv_pos qg, qp.ae_le (Measure.rnDeriv_pos' ac),
      qg.ae_le (Measure.rnDeriv_lt_top q g), qp.ae_le (Measure.rnDeriv_lt_top g p)]
      with x prod he h₁ h₂ t₁ t₂
    rw [← he]
    unfold llr
    rw [← prod, Pi.mul_apply, ENNReal.toReal_mul, Real.log_mul
      (ENNReal.toReal_pos h₁.ne' t₁.ne).ne' (ENNReal.toReal_pos h₂.ne' t₂.ne).ne',
      add_sub_cancel_right]
  refine ⟨klDiv_ne_top qg ((hi.sub iq).congr sub.symm), ?_⟩
  rw [(tension_spec q p).2.2.2 qp, (tension_spec q g).2.2.2 qg,
    integral_congr_ae sub, integral_sub hi iq, sub_add_cancel]

end ChangeReference

def nextMean (a σ h : ℝ) := a / (1 + h / σ^2)

def nextScale (b σ h : ℝ) :=
  (b + Real.sqrt (b^2 + 4*h*(1 + h / σ^2))) / (2*(1 + h / σ^2))

theorem nextScale_pos (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) :
    0 < nextScale b σ h := by unfold nextScale; positivity

theorem mean_eq (a : ℝ) (hσ : 0 < σ) (hh : 0 < h) :
    (1 + h / σ^2) * nextMean a σ h = a := by
  exact mul_div_cancel₀ _ (by positivity)

theorem scale_eq (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) :
    (1 + h / σ^2) * nextScale b σ h - h / nextScale b σ h = b := by
  let A := 1 + h / σ^2
  have ha : 0 < A := by unfold A; positivity
  have hs := nextScale_pos hb hσ hh
  rw [sub_eq_iff_eq_add, ← mul_left_inj' hs.ne', add_mul b, div_mul_cancel₀ _ hs.ne']
  change A * ((b + Real.sqrt (b^2 + 4*h*A))/(2*A)) *
    ((b + Real.sqrt (b^2 + 4*h*A))/(2*A)) = b * ((b + Real.sqrt (b^2 + 4*h*A))/(2*A)) + h
  field_simp
  nlinarith [Real.sq_sqrt (show 0 ≤ b^2 + A*4*h by positivity)]

def stepMap (a b m s : ℝ) (y : Space 1) := line (m + s * ((y 0 - a) / b))

theorem stepMap_law (a m s : ℝ) (hb : 0 < b) :
    MeasurePreserving (stepMap a b m s) (normal a b) (normal m s) := by
  have ms : Measurable (stepMap a b m s) := line.measurable.comp (by fun_prop)
  refine ⟨ms, ?_⟩
  unfold normal
  rw [Measure.map_map ms line.measurable]
  change ((gaussianReal a (varianceParam b)).map
    (line ∘ (m + ·) ∘ (s * ·) ∘ (· / b) ∘ (· - a))) = _
  rw [← Measure.map_map line.measurable (by fun_prop),
    ← Measure.map_map (show Measurable (fun x : ℝ => m + x) by fun_prop) (by fun_prop),
    ← Measure.map_map (show Measurable (fun x : ℝ => s * x) by fun_prop) (by fun_prop),
    ← Measure.map_map (show Measurable (fun x : ℝ => x / b) by fun_prop) (by fun_prop),
    gaussianReal_map_sub_const, gaussianReal_map_div_const, gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  change Measure.map line (gaussianReal _ (varianceParam s * (varianceParam b / varianceParam b))) = _
  simp [div_self (var_ne hb)]

theorem quad_line (x y : Space 1) :
    GaussianFlow.quad 1 (x - y) = (x 0 - y 0)^2 := by
  simp [GaussianFlow.quad, EuclideanSpace.norm_eq, Real.sq_sqrt (sq_nonneg _)]

/-- Completing the square at the image of the old point gives a
lower bound simultaneously for every coupling of a competitor. -/
theorem pointwise_bound (hb : 0 < b) (hs : 0 < s) (hσ : 0 < σ) (hh : 0 < h)
    (em : (1 + h / σ^2) * m = a) (es : (1 + h / σ^2) * s - h / s = b)
    (x y : Space 1) :
    potential m s σ (stepMap a b m s y) +
      GaussianFlow.quad 1 (stepMap a b m s y - y) / (2*h) ≤
    potential m s σ x + GaussianFlow.quad 1 (x - y) / (2*h) := by
  rw [quad_line, quad_line]
  let z := (y 0 - a) / b
  have ey : y 0 = a + b*z := by unfold z; rw [mul_div_cancel₀ _ hb.ne']; ring
  have bound (X Y : ℝ) (e : Y = a + b*z) :
      (offset s - offset σ - (m + s*z - m)^2/(2*s^2) + (m + s*z)^2/(2*σ^2)) +
        (m + s*z - Y)^2/(2*h) ≤
      (offset s - offset σ - (X - m)^2/(2*s^2) + X^2/(2*σ^2)) + (X - Y)^2/(2*h) := by
    have eq : (offset s - offset σ - (X - m)^2/(2*s^2) + X^2/(2*σ^2)) + (X - Y)^2/(2*h) -
        ((offset s - offset σ - (m + s*z - m)^2/(2*s^2) + (m + s*z)^2/(2*σ^2)) +
          (m + s*z - Y)^2/(2*h)) = b / (2*h*s) * (X - (m + s*z))^2 := by
      rw [e, ← em, ← es]
      field_simp
      ring
    exact sub_nonneg.mp (eq.symm ▸ (by positivity : 0 ≤ b / (2*h*s) * (X - (m + s*z))^2))
  exact bound (x 0) (y 0) ey

section Comparison
variable {q g p old : Measure (Space 1)} {L : Space 1 → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → Space 1}

private def joint (L : Space 1 → ℝ) (h : ℝ) (X Y : Ω → Space 1) (ω : Ω) :=
  L (X ω) + GaussianFlow.quad 1 (X ω - Y ω) / (2*h)

private def expense (P : Measure Ω) (X Y : Ω → Space 1) :=
  ∫⁻ ω, ENNReal.ofReal (GaussianFlow.quad 1 (X ω - Y ω)) ∂P

private theorem joint_integral (hh : 0 < h) (mx : MeasurePreserving X P q)
    (my : MeasurePreserving Y P old) (hq : MemLp id 2 q) (ho : MemLp id 2 old)
    (hi : Integrable L q) :
    Integrable (joint L h X Y) P ∧ expense P X Y ≠ ∞ ∧
    (∫ ω, joint L h X Y ω ∂P) =
      (∫ x, L x ∂q) + (expense P X Y / (2 * ENNReal.ofReal h)).toReal := by
  have iL : Integrable (fun ω => L (X ω)) P := (mx.integrable_comp hi.aestronglyMeasurable).mpr hi
  have iD : Integrable (fun ω => GaussianFlow.quad 1 (X ω - Y ω)) P := by
    simp_rw [quad_line]
    exact (((hq.comp_measurePreserving mx).sub
      (ho.comp_measurePreserving my)).continuousLinearMap_comp
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))).integrable_sq
  have eq : expense P X Y = ENNReal.ofReal (∫ ω, GaussianFlow.quad 1 (X ω - Y ω) ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal iD (ae_of_all _ fun ω => by
      simp only [Pi.zero_apply, quad_line]; exact sq_nonneg _)).symm
  refine ⟨iL.add (iD.div_const _), eq ▸ ENNReal.ofReal_ne_top, ?_⟩
  have map : (∫ ω, L (X ω) ∂P) = ∫ x, L x ∂q := by
    rw [← mx.map_eq]
    exact (integral_map mx.measurable.aemeasurable
      (mx.map_eq.symm ▸ hi.aestronglyMeasurable)).symm
  unfold joint
  rw [integral_add iL (iD.div_const _), map, integral_div, eq, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le, ENNReal.toReal_ofReal
      (integral_nonneg (fun ω => by rw [quad_line]; exact sq_nonneg _))]
  norm_num

variable [IsProbabilityMeasure q] [IsProbabilityMeasure g]
  [IsProbabilityMeasure p]

/-- A pointwise optimal transport map for the log likelihood gives a
global JKO bound. No existence theorem for optimal couplings is needed. -/
theorem objective_gap {T : Space 1 → Space 1} (hh : 0 < h)
    (hq : MemLp id 2 q) (hg : MemLp id 2 g) (ho : MemLp id 2 old)
    (pg : p ≪ g) (gp : g ≪ p) (eq : llr g p =ᵐ[p] L)
    (iq : Integrable L q) (ig : Integrable L g) (mt : MeasurePreserving T old g)
    (bound : ∀ x y, L (T y) + GaussianFlow.quad 1 (T y - y) / (2*h) ≤
      L x + GaussianFlow.quad 1 (x - y) / (2*h)) :
    JKO.objective (fun r => tension r p) (Transport.squared 1) h old g + tension q g ≤
      JKO.objective (fun r => tension r p) (Transport.squared 1) h old q := by
  by_cases fin : tension q p = ∞
  · simp only [JKO.objective, fin, top_add, le_top]
  obtain ⟨qg, kl⟩ := change_reference pg eq iq fin
  have fg : tension g p ≠ ∞ := klDiv_ne_top gp (ig.congr (gp.ae_le eq.symm))
  have gl : (tension g p).toReal = ∫ x, L x ∂g :=
    ((tension_spec g p).2.2.2 gp).trans (integral_congr_ae (gp.ae_le eq))
  have nz : 2 * ENNReal.ofReal h ≠ 0 := by positivity
  have nt : 2 * ENNReal.ofReal h ≠ ∞ := by finiteness
  unfold JKO.objective
  conv_rhs => rw [Transport.squared, ENNReal.iInf_div_of_ne nz nt, ENNReal.add_iInf]
  apply le_iInf
  intro γ
  have mx : MeasurePreserving Prod.fst γ.law q := ⟨measurable_fst, γ.fst⟩
  have my : MeasurePreserving Prod.snd γ.law old := ⟨measurable_snd, γ.snd⟩
  have mz := mt.comp my
  obtain ⟨ix, fx, ex⟩ := joint_integral hh mx my hq ho iq
  obtain ⟨iz, fz, ez⟩ := joint_integral hh mz my hg ho ig
  have cmp := integral_mono iz ix (fun r => bound r.1 r.2)
  rw [ez, ex] at cmp
  have upper : Transport.squared 1 g old ≤ expense γ.law (T ∘ Prod.snd) Prod.snd := by
    have hu := Transport.squared_le_joint 1 γ.law mz.measurable my.measurable
    rw [mz.map_eq, my.map_eq] at hu
    exact hu
  refine le_trans (add_le_add_left (add_le_add_right
    (ENNReal.div_le_div_right upper _) _) _) ?_
  change tension g p + expense γ.law (T ∘ Prod.snd) Prod.snd / (2 * ENNReal.ofReal h) +
    tension q g ≤ tension q p + expense γ.law Prod.fst Prod.snd / (2 * ENNReal.ofReal h)
  have f₁ := ENNReal.div_ne_top fz nz
  have f₂ := ENNReal.div_ne_top fx nz
  rw [← ENNReal.toReal_le_toReal
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨fg, f₁⟩, qg⟩)
    (ENNReal.add_ne_top.mpr ⟨fin, f₂⟩), ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨fg, f₁⟩) qg,
    ENNReal.toReal_add fg f₁, ENNReal.toReal_add fin f₂, gl, kl]
  linarith

end Comparison


/-- The entire quadratic-moment domain, including singular laws. -/
def domain : Set (Measure (Space 1)) := {q | IsProbabilityMeasure q ∧ MemLp id 2 q}

abbrev step (a b σ h : ℝ) := normal (nextMean a σ h) (nextScale b σ h)

def energy (a b σ h : ℝ) := JKO.objective (fun r => tension r (normal 0 σ))
  (Transport.squared 1) h (normal a b)

theorem step_finite (a : ℝ) (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) :
    energy a b σ h (step a b σ h) ≠ ∞ := by
  have hs := nextScale_pos hb hσ hh
  have gp := normal_ac (nextMean a σ h) 0 hs hσ
  have ig := potential_integrable (normal_moment (nextMean a σ h) (nextScale b σ h))
    (nextMean a σ h) (nextScale b σ h) σ
  refine ENNReal.add_ne_top.mpr ⟨klDiv_ne_top gp (ig.congr
    (gp.ae_le (normal_llr _ hs hσ).symm)), ENNReal.div_ne_top ?_ (by positivity)⟩
  exact (Transport.squared_lt_top 1 _ _ Matrix.PosSemidef.one
    (normal_moment _ _) (normal_moment _ _)).ne

/-- The excess in the JKO objective controls the full KL to the next law. -/
theorem step_gap (a : ℝ) (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h)
    {q : Measure (Space 1)} (hq : q ∈ domain) :
    energy a b σ h (step a b σ h) + tension q (step a b σ h) ≤ energy a b σ h q := by
  let _ := hq.1
  have hs := nextScale_pos hb hσ hh
  exact objective_gap hh hq.2 (normal_moment _ _) (normal_moment _ _)
    (normal_ac _ _ hσ hs) (normal_ac _ _ hs hσ) (normal_llr _ hs hσ)
    (potential_integrable hq.2 _ _ _) (potential_integrable (normal_moment _ _) _ _ _)
    (stepMap_law a _ _ hb) (pointwise_bound hb hs hσ hh (mean_eq a hσ hh) (scale_eq hb hσ hh))

/-- Theorem 22.6. The explicit Gaussian step is the unique minimizer
over all probability laws with finite second moment. -/
theorem exact_step (a : ℝ) (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) :
    step a b σ h ∈ domain ∧ IsMinOn (energy a b σ h) domain (step a b σ h) ∧
    ∀ q ∈ domain, IsMinOn (energy a b σ h) domain q → q = step a b σ h := by
  have ok : step a b σ h ∈ domain := ⟨inferInstance, normal_moment _ _⟩
  refine ⟨ok, isMinOn_iff.mpr (fun q hq => le_trans le_self_add
    (step_gap a hb hσ hh hq)), ?_⟩
  intro q hq best
  let _ := hq.1
  have le := (step_gap a hb hσ hh hq).trans (isMinOn_iff.mp best _ ok)
  have zero := (ENNReal.add_le_add_iff_left (step_finite a hb hσ hh)).mp
    (le.trans_eq (add_zero _).symm)
  exact klDiv_eq_zero_iff.mp (bot_unique zero)

/-- Implicit Euler equations for the mean and standard deviation. -/
theorem implicit_euler (a : ℝ) (hb : 0 < b) (hσ : 0 < σ) (hh : 0 < h) :
    (nextMean a σ h - a) / h = -nextMean a σ h / σ^2 ∧
    (nextScale b σ h - b) / h = 1 / nextScale b σ h - nextScale b σ h / σ^2 := by
  constructor
  · rw [div_eq_iff hh.ne']
    linear_combination mean_eq a hσ hh
  · rw [div_eq_iff hh.ne']
    linear_combination scale_eq hb hσ hh

end TST.GaussianJKO
