module

public import TSTGaussian

@[expose] public section
noncomputable section
namespace TST.CausalIdentification
open MeasureTheory ProbabilityTheory Matrix Set

local notation "γ" => gaussianReal 0 1

/-- U and V are the projections of this product of standard normal laws. -/
abbrev noise : Measure (ℝ × ℝ) := (γ).prod γ

inductive Model where
  | A
  | B

open Model

/-- The structural equation for Y takes the current value of X separately
from the exogenous pair (U,V). Only model A uses that value of X. -/
def outcome : Model → ℝ → ℝ × ℝ → ℝ
  | A, x, z => x + z.2
  | B, _, z => z.1 + z.2

def observe (m : Model) (z : ℝ × ℝ) : ℝ × ℝ := (z.1, outcome m z.1 z)

def joint (m : Model) : Measure (ℝ × ℝ) := noise.map (observe m)

/-- Replacing X = U by X = x leaves the outcome equation and noise law intact. -/
def response (m : Model) (x : ℝ) := ∫ z, outcome m x z ∂noise

theorem observational_equivalence : joint A = joint B := rfl

instance joint_probability (m : Model) : IsProbabilityMeasure (joint m) := by
  have hm : Measurable (observe m) := by
    cases m <;> unfold observe <;> simp only [outcome] <;> fun_prop
  exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance

def pairCovariance (P : Measure (ℝ × ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![covariance Prod.fst Prod.fst P, covariance Prod.fst Prod.snd P;
     covariance Prod.snd Prod.fst P, covariance Prod.snd Prod.snd P]

private theorem standard_variance {U : ℝ × ℝ → ℝ} (h : MeasurePreserving U noise γ) :
    covariance U U noise = 1 := by
  rw [covariance_self h.measurable.aemeasurable, ← variance_id_map h.measurable.aemeasurable,
    h.map_eq, variance_id_gaussianReal]
  rfl

/-- The observed covariance is computed from the actual pushforward law. -/
theorem observed_covariance (m : Model) :
    pairCovariance (joint m) = !![(1 : ℝ), 1; 1, 2] := by
  let U : ℝ × ℝ → ℝ := Prod.fst
  let V : ℝ × ℝ → ℝ := Prod.snd
  have sq : MemLp id 2 γ := memLp_id_gaussianReal 2
  have hu : MemLp U 2 noise := sq.comp_fst γ
  have hv : MemLp V 2 noise := sq.comp_snd γ
  have uu : covariance U U noise = 1 := standard_variance measurePreserving_fst
  have vv : covariance V V noise = 1 := standard_variance measurePreserving_snd
  have uv : covariance U V noise = 0 := covariance_fst_snd_prod sq sq
  have vu : covariance V U noise = 0 := (covariance_comm ..).trans uv
  have ux : covariance U (U + V) noise = 1 := by
    rw [covariance_add_right hu hu hv, uu, uv, add_zero]
  have xu : covariance (U + V) U noise = 1 := (covariance_comm ..).trans ux
  have xx : covariance (U + V) (U + V) noise = 2 := by
    rw [covariance_add_left hu hv (hu.add hv), ux, covariance_add_right hv hu hv, vu, vv]
    norm_num
  have obs : observe m = fun z => (U z, (U + V) z) := by cases m <;> rfl
  unfold pairCovariance joint
  rw [obs]
  have hm : Measurable (fun z => (U z, (U + V) z)) := by unfold U V; fun_prop
  simp only [covariance_map_fun measurable_fst.aestronglyMeasurable
      measurable_fst.aestronglyMeasurable hm.aemeasurable,
    covariance_map_fun measurable_fst.aestronglyMeasurable
      measurable_snd.aestronglyMeasurable hm.aemeasurable,
    covariance_map_fun measurable_snd.aestronglyMeasurable
      measurable_fst.aestronglyMeasurable hm.aemeasurable,
    covariance_map_fun measurable_snd.aestronglyMeasurable
      measurable_snd.aestronglyMeasurable hm.aemeasurable, uu, ux, xu, xx]

theorem nondegenerate (m : Model) : (pairCovariance (joint m)).PosDef := by
  rw [observed_covariance]
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro w hw
    have form : star w ⬝ᵥ (!![(1 : ℝ), 1; 1, 2] *ᵥ w) =
        (w 0 + w 1)^2 + (w 1)^2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [form]
    by_cases h : w 1 = 0
    · have h0 : w 0 ≠ 0 := fun z => hw (by ext i; fin_cases i <;> assumption)
      simpa [h] using sq_pos_of_ne_zero h0
    · positivity

private theorem centered {U : ℝ × ℝ → ℝ} (h : MeasurePreserving U noise γ) :
    (∫ z, U z ∂noise) = 0 := by
  have e := integral_map (μ := noise) h.measurable.aemeasurable (f := id)
    stronglyMeasurable_id.aestronglyMeasurable
  rw [h.map_eq] at e
  simpa only [id_eq, integral_id_gaussianReal] using e.symm

theorem intervention_means (x : ℝ) : response A x = x ∧ response B x = 0 := by
  have hi : Integrable id γ := (memLp_id_gaussianReal 2).integrable (by norm_num)
  have hu : Integrable Prod.fst noise := hi.comp_fst γ
  have hv : Integrable Prod.snd noise := hi.comp_snd γ
  have eu : (∫ z, z.1 ∂noise) = 0 := centered measurePreserving_fst
  have ev : (∫ z, z.2 ∂noise) = 0 := centered measurePreserving_snd
  simp only [response, outcome]
  rw [integral_add (integrable_const x) hv, integral_add hu hv, eu, ev]
  simp

/-- Theorem 17.2. Even a nonsingular joint law need not determine the
mean response to setting X. The two response functions agree only at zero. -/
theorem intervention_counterexample :
    joint A = joint B ∧ (pairCovariance (joint A)).PosDef ∧
    ∀ x, response A x = x ∧ response B x = 0 :=
  ⟨observational_equivalence, nondegenerate A, intervention_means⟩

/-- An exact reconstruction from the observational law is possible in
this two-model class precisely at the common response point. -/
theorem identified_iff (x : ℝ) :
    (∃ f : Measure (ℝ × ℝ) → ℝ, ∀ m, f (joint m) = response m x) ↔ x = 0 := by
  obtain ⟨a, b⟩ := intervention_means x
  constructor
  · rintro ⟨f, hf⟩
    exact (hf A |>.trans a).symm.trans
      ((congrArg f observational_equivalence).trans ((hf B).trans b))
  · intro hx
    refine ⟨fun _ => 0, ?_⟩
    rintro (_ | _)
    · exact (a.trans hx).symm
    · exact b.symm

/-- Law of n independent observational pairs. -/
abbrev samples (m : Model) (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ => joint m)

theorem sample_equivalence (n : ℕ) : samples A n = samples B n := by
  unfold samples
  rw [observational_equivalence]

/-- At every sample size, at least one of the two models incurs error
at least |x|/2 with probability at least 1/2. For x ≠ 0 this rules out
a uniformly consistent estimator of the intervention mean. -/
theorem estimator_lower_bound {n : ℕ} (T : (Fin n → ℝ × ℝ) → ℝ) (hT : Measurable T)
    (x : ℝ) :
    ∃ m : Model, (1/2 : ℝ) ≤ ((samples m n).map T).real
      {t | |x| / 2 ≤ |t - response m x|} := by
  let P := (samples A n).map T
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr inferInstance
  let bad (m : Model) := {t : ℝ | |x| / 2 ≤ |t - response m x|}
  have cover : bad A ∪ bad B = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨a, b⟩ := intervention_means x
    change |x| / 2 ≤ |t - response A x| ∨ |x| / 2 ≤ |t - response B x|
    rw [a, b, sub_zero, abs_sub_comm t x]
    have triangle : |x| ≤ |x - t| + |t| := by
      simpa only [sub_add_cancel] using abs_add_le (x - t) t
    by_cases h : |x| / 2 ≤ |x - t|
    · exact .inl h
    · exact .inr (by linarith)
  have bound := measureReal_union_le (μ := P) (bad A) (bad B)
  rw [cover, probReal_univ] at bound
  by_cases large : 1 / 2 ≤ P.real (bad A)
  · exact ⟨A, large⟩
  · refine ⟨B, ?_⟩
    rw [← sample_equivalence]
    change 1 / 2 ≤ P.real (bad B)
    linarith

end TST.CausalIdentification
