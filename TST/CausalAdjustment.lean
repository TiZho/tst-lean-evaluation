module

public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section
noncomputable section
namespace TST.CausalAdjustment
open MeasureTheory ProbabilityTheory Filter Set

variable {Ω T C : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace C]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- If two outcomes agree on a stratum defined by X, their conditional laws
given X agree almost everywhere on that stratum. -/
theorem conditional_law_local {X : Ω → C} {Y V : Ω → ℝ} {s : Set C}
    (hX : Measurable X) (hY : Measurable Y) (hV : Measurable V) (hs : MeasurableSet s)
    (same : ∀ᵐ ω ∂P, X ω ∈ s → Y ω = V ω) :
    ∀ᵐ x ∂P.map X, x ∈ s → condDistrib Y X P x = condDistrib V X P x := by
  rw [← ae_restrict_iff' hs]
  apply Kernel.compProd_eq_iff.mp
  apply Measure.ext_prod
  intro u t hu ht
  rw [Measure.compProd_apply_prod hu ht, Measure.compProd_apply_prod hu ht,
    Measure.restrict_restrict hu, ← Measure.compProd_apply_prod (hu.inter hs) ht,
    ← Measure.compProd_apply_prod (hu.inter hs) ht,
    compProd_map_condDistrib hX.aemeasurable hY.aemeasurable,
    compProd_map_condDistrib hX.aemeasurable hV.aemeasurable,
    Measure.map_apply (hX.prodMk hY) ((hu.inter hs).prod ht),
    Measure.map_apply (hX.prodMk hV) ((hu.inter hs).prod ht)]
  apply measure_congr
  filter_upwards [same] with ω eq
  by_cases hx : X ω ∈ s
  · simp [eq hx]
  · simp [hx]

variable [StandardBorelSpace T] [Nonempty T]
  {A : Ω → T} {Z : Ω → C} {Y V : Ω → ℝ} {a : T}

/-- Positivity promotes an almost-sure statement about the observed pair
(Z,A) to a statement at a fixed action for almost every target context. -/
theorem at_action (hZ : Measurable Z) (hA : Measurable A)
    (positive : ∀ᵐ z ∂P.map Z, 0 < condDistrib A Z P z {a})
    {p : C × T → Prop} (obs : ∀ᵐ x ∂P.map (fun ω => (Z ω, A ω)), p x) :
    ∀ᵐ z ∂P.map Z, p (z, a) := by
  rw [← compProd_map_condDistrib hZ.aemeasurable hA.aemeasurable] at obs
  filter_upwards [Measure.ae_ae_of_ae_compProd obs, positive] with z hz hp
  by_contra h
  apply hp.ne'
  exact measure_mono_null (singleton_subset_iff.mpr h) (ae_iff.mp hz)

/-- The observational response kernel evaluated at a selected action.
The target Z distribution is not conditioned on receiving this action. -/
def responseLaw (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → T)
    (Z : Ω → C) (Y : Ω → ℝ) (a : T) : Kernel C ℝ :=
  (condDistrib Y (fun ω => (Z ω, A ω)) P).comap (fun z => (z, a))
    (measurable_id.prodMk measurable_const)

variable [StandardBorelSpace Ω]

/-- Assumptions of 17.6 for a single action. V denotes Y(a). -/
structure Adjustment (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → T)
    (Z : Ω → C) (Y : Ω → ℝ) (a : T) (V : Ω → ℝ) : Prop where
  action : Measurable A
  context : Measurable Z
  observed : Measurable Y
  potential : Measurable V
  consistency : ∀ᵐ ω ∂P, A ω = a → Y ω = V ω
  exchangeability : V ⟂ᵢ[Z, context; P] A
  positivity : ∀ᵐ z ∂P.map Z, 0 < condDistrib A Z P z {a}

/-- Distributional adjustment, prior to taking expectations. -/
theorem conditional_identification (h : Adjustment P A Z Y a V) :
    responseLaw P A Z Y a =ᵐ[P.map Z] condDistrib V Z P := by
  let X (ω : Ω) := (Z ω, A ω)
  let s : Set (C × T) := Prod.snd ⁻¹' {a}
  have localEq := conditional_law_local (X := X) (s := s) (h.context.prodMk h.action)
    h.observed h.potential (measurable_snd (measurableSet_singleton a)) h.consistency
  have exch := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight
    h.potential h.action h.context).mp h.exchangeability.symm
  have eq : ∀ᵐ x ∂P.map X, x ∈ s →
      condDistrib Y X P x = condDistrib V Z P x.1 := by
    filter_upwards [localEq, exch] with x hx he
    exact fun hs => (hx hs).trans he
  filter_upwards [at_action h.context h.action h.positivity eq] with z hz
  exact hz rfl

/-- Mixing over the entire distribution of pre-action contexts recovers
the marginal law of the potential outcome. -/
theorem population_law (h : Adjustment P A Z Y a V) :
    responseLaw P A Z Y a ∘ₘ P.map Z = P.map V := by
  rw [Measure.comp_congr (conditional_identification h),
    condDistrib_comp_map h.context.aemeasurable h.potential.aemeasurable]

/-- Two models satisfying the adjustment assumptions and having the same
observed law must agree on the law of the specified potential outcome.
The models may have different latent sample spaces. -/
theorem identified_by_observations {Ω' : Type*} [MeasurableSpace Ω'] [StandardBorelSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {A' : Ω' → T} {Z' : Ω' → C} {Y' V' : Ω' → ℝ}
    (h : Adjustment P A Z Y a V) (h' : Adjustment Q A' Z' Y' a V')
    (obs : P.map (fun ω => ((Z ω, A ω), Y ω)) =
      Q.map (fun ω => ((Z' ω, A' ω), Y' ω))) :
    P.map V = Q.map V' := by
  let X (ω : Ω) := (Z ω, A ω)
  let X' (ω : Ω') := (Z' ω, A' ω)
  have hx : Measurable X := h.context.prodMk h.action
  have hx' : Measurable X' := h'.context.prodMk h'.action
  have pairs : P.map X = Q.map X' := by
    have eq := congrArg Measure.fst obs
    rw [Measure.fst_map_prodMk hx h.observed, Measure.fst_map_prodMk hx' h'.observed] at eq
    exact eq
  have ctx : P.map Z = Q.map Z' := by
    have eq := congrArg Measure.fst pairs
    unfold X X' at eq
    rw [Measure.fst_map_prodMk h.context h.action,
      Measure.fst_map_prodMk h'.context h'.action] at eq
    exact eq
  have kernels : condDistrib Y X P =ᵐ[P.map X] condDistrib Y' X' Q := by
    apply Kernel.compProd_eq_iff.mp
    rw [compProd_map_condDistrib hx.aemeasurable h.observed.aemeasurable, pairs,
      compProd_map_condDistrib hx'.aemeasurable h'.observed.aemeasurable]
    exact obs
  rw [← population_law h, ← population_law h', ← ctx]
  apply Measure.comp_congr
  exact at_action h.context h.action h.positivity
    (p := fun x => condDistrib Y X P x = condDistrib Y' X' Q x) kernels

/-- Regression of the observed outcome on context and action, at A = a. -/
def responseMean (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → T)
    (Z : Ω → C) (Y : Ω → ℝ) (a : T) (z : C) : ℝ :=
  ∫ y, y ∂responseLaw P A Z Y a z

omit [StandardBorelSpace T] [Nonempty T] [StandardBorelSpace Ω] in
private theorem mean_measurable (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Ω → T) (Z : Ω → C) (Y : Ω → ℝ) (a : T) :
    StronglyMeasurable (responseMean P A Z Y a) :=
  stronglyMeasurable_id.integral_kernel (κ := responseLaw P A Z Y a)

/-- The adjusted regression evaluated at Z is a version of E[Y(a) | Z]. -/
theorem conditional_mean (h : Adjustment P A Z Y a V) (hi : Integrable V P) :
    P[V | MeasurableSpace.comap Z inferInstance] =ᵐ[P] (responseMean P A Z Y a) ∘ Z := by
  refine (condExp_ae_eq_integral_condDistrib' h.context hi).trans ?_
  filter_upwards [ae_of_ae_map h.context.aemeasurable (conditional_identification h)] with ω he
  simp only [Function.comp_apply, responseMean, he]

/-- Theorem 17.6. Standardization uses the marginal distribution of Z.
Only integrability of the potential outcome at the action of interest is needed. -/
theorem adjustment_formula (h : Adjustment P A Z Y a V) (hi : Integrable V P) :
    Integrable (responseMean P A Z Y a) (P.map Z) ∧
    (∫ ω, V ω ∂P) = ∫ z, responseMean P A Z Y a z ∂P.map Z := by
  have hm := (mean_measurable P A Z Y a).aestronglyMeasurable (μ := P.map Z)
  have hc := conditional_mean h hi
  constructor
  · exact (integrable_map_measure hm h.context.aemeasurable).mpr (integrable_condExp.congr hc)
  · rw [integral_map h.context.aemeasurable hm, ← integral_condExp h.context.comap_le (f := V)]
    exact integral_congr_ae hc

/-- Average effect of a versus b, integrated under the same context law. -/
theorem average_effect {b : T} {W : Ω → ℝ}
    (ha : Adjustment P A Z Y a V) (hb : Adjustment P A Z Y b W)
    (hi : Integrable V P) (hj : Integrable W P) :
    (∫ ω, V ω - W ω ∂P) =
      ∫ z, responseMean P A Z Y a z - responseMean P A Z Y b z ∂P.map Z := by
  obtain ⟨ia, ea⟩ := adjustment_formula ha hi
  obtain ⟨ib, eb⟩ := adjustment_formula hb hj
  rw [integral_sub hi hj, integral_sub ia ib, ea, eb]

end TST.CausalAdjustment
