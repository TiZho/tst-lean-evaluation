module

public import TST.RelativeDissipation
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.RadonNikodym
public import Mathlib.Probability.Moments.SubGaussian

@[expose] public section
noncomputable section
namespace TST.RelativeDissipation
open MeasureTheory ProbabilityTheory InformationTheory Filter Set Real
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem conditional_density [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η] {x : X} (hx : κ x ≪ η x) :
    tension (κ x) (η x) =
      ∫⁻ y, ENNReal.ofReal (klFun (κ.rnDeriv η x y).toReal) ∂η x := by
  rw [tension, klDiv_eq_lintegral_klFun_of_ac hx]
  apply lintegral_congr_ae
  filter_upwards [κ.rnDeriv_eq_rnDeriv_measure (η := η) (a := x)] with y hy
  rw [hy]

/-- Chain rule with the conditional KL integrated against the first marginal of
the evolving law. The joint absolute continuity needed in the proof follows
from finiteness of joint KL. -/
theorem conditional_chain [MeasurableSpace.CountableOrCountablyGenerated X Y]
    (Q P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (κ η : Kernel X Y) [IsMarkovKernel κ] [IsMarkovKernel η]
    (finite : tension (Q ⊗ₘ κ) (P ⊗ₘ η) ≠ ∞) :
    tension (Q ⊗ₘ κ) (P ⊗ₘ η) = tension Q P + ∫⁻ x, tension (κ x) (η x) ∂Q := by
  have ac := (klDiv_ne_top_iff.mp finite).1
  have fibers := Measure.AbsolutelyContinuous.kernel_of_compProd ac
  unfold tension
  rw [klDiv_compProd_eq_add]
  congr 1
  rw [klDiv_eq_lintegral_klFun_of_ac (Measure.absolutelyContinuous_compProd_right_iff.mpr fibers)]
  calc
    _ = ∫⁻ z, ENNReal.ofReal (klFun (κ.rnDeriv η z.1 z.2).toReal) ∂(Q ⊗ₘ η) := by
      apply lintegral_congr_ae
      filter_upwards [rnDeriv_measure_compProd_right Q κ η] with z hz
      rw [hz]
    _ = _ := by
      rw [Measure.lintegral_compProd (by fun_prop)]
      apply lintegral_congr_ae
      filter_upwards [fibers] with x hx
      exact (conditional_density κ η hx).symm

/-- The chain rule for actual joint laws and their regular conditional laws. -/
theorem joint_chain [StandardBorelSpace Y] [Nonempty Y]
    (Q P : Measure (X × Y)) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (finite : tension Q P ≠ ∞) :
    tension Q P = tension Q.fst P.fst + ∫⁻ x, tension (Q.condKernel x) (P.condKernel x) ∂Q.fst := by
  have split := conditional_chain Q.fst P.fst Q.condKernel P.condKernel
  rw [Q.disintegrate Q.condKernel, P.disintegrate P.condKernel] at split
  exact split finite

/-- Real-valued expectation in 16.7. Finiteness of joint KL ensures the conditional
KL is finite almost everywhere and integrable under the first marginal. -/
theorem joint_chain_real [StandardBorelSpace Y] [Nonempty Y]
    (Q P : Measure (X × Y)) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (finite : tension Q P ≠ ∞) :
    let D x := tension (Q.condKernel x) (P.condKernel x)
    (∀ᵐ x ∂Q.fst, D x < ∞) ∧ Integrable (fun x => (D x).toReal) Q.fst ∧
    (tension Q P).toReal = (tension Q.fst P.fst).toReal + ∫ x, (D x).toReal ∂Q.fst := by
  intro D
  have ac : Q.fst ⊗ₘ Q.condKernel ≪ P.fst ⊗ₘ P.condKernel := by
    rw [Q.disintegrate Q.condKernel, P.disintegrate P.condKernel]
    exact (klDiv_ne_top_iff.mp finite).1
  have md : AEMeasurable D Q.fst := by
    have m := (measurable_klFun.comp (Kernel.measurable_rnDeriv Q.condKernel
      P.condKernel).ennreal_toReal).ennreal_ofReal
    apply (m.lintegral_kernel_prod_right' (κ := P.condKernel)).aemeasurable.congr
    filter_upwards [Measure.AbsolutelyContinuous.kernel_of_compProd ac] with x hx
    exact (conditional_density _ _ hx).symm
  have eq := joint_chain Q P finite
  rw [eq] at finite
  obtain ⟨left, right⟩ := ENNReal.add_ne_top.mp finite
  have hD := ae_lt_top' md right
  refine ⟨hD, integrable_toReal_of_lintegral_ne_top md right, ?_⟩
  rw [eq, ENNReal.toReal_add left right, integral_toReal md hD]

private theorem entropy_exp_bound {u : ℝ} (hu : 0 ≤ u) (z : ℝ) :
    u * z ≤ klFun u + exp z - 1 := by
  rcases hu.eq_or_lt with h | h
  · simp [← h, klFun, (exp_pos z).le]
  have e := mul_nonneg (exp_pos z).le (klFun_nonneg (div_nonneg hu (exp_pos z).le))
  rw [klFun, log_div h.ne' (exp_pos z).ne', log_exp] at e
  field_simp [(exp_pos z).ne'] at e
  dsimp [klFun]
  nlinarith

/-- An exponential test whose exponential moment under P is at most one has
expectation under Q bounded by the relative entropy. -/
private theorem integral_le_tension (Q P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (finite : tension Q P ≠ ∞) {f : X → ℝ} (hf : Integrable f Q)
    (he : Integrable (fun x => exp (f x)) P) (moment : ∫ x, exp (f x) ∂P ≤ 1) :
    ∫ x, f x ∂Q ≤ (tension Q P).toReal := by
  obtain ⟨ac, hllr⟩ := klDiv_ne_top_iff.mp finite
  have hk := (integrable_klFun_rnDeriv_iff ac).mpr hllr
  have estimate := integral_mono ((integrable_toReal_rnDeriv_mul_iff ac).mpr hf)
    ((hk.add he).sub (integrable_const (1 : ℝ))) (fun x => entropy_exp_bound ENNReal.toReal_nonneg (f x))
  simp only [Pi.sub_apply, Pi.add_apply] at estimate
  have hs : Integrable (fun x => klFun (Q.rnDeriv P x).toReal + exp (f x)) P := hk.add he
  rw [integral_toReal_rnDeriv_mul ac, integral_sub hs (integrable_const _),
    integral_add hk he, integral_const, probReal_univ, one_smul, ← toReal_klDiv_eq_integral_klFun ac] at estimate
  linarith

/-- 16.7, event form of Pinsker's inequality with natural logarithms. -/
theorem event_bound (Q P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (finite : tension Q P ≠ ∞) {E : Set X} (hE : MeasurableSet E) :
    |Q.real E - P.real E| ≤ √((tension Q P).toReal / 2) := by
  classical
  let I := E.indicator (fun _ => (1 : ℝ))
  have meas : Measurable I := measurable_const.indicator hE
  have bounds x : I x ∈ Icc (0 : ℝ) 1 := by
    by_cases h : x ∈ E <;> simp [I, h]
  have mean (μ : Measure X) [IsProbabilityMeasure μ] : ∫ x, I x ∂μ = μ.real E :=
    integral_indicator_one hE
  have sg := hasSubgaussianMGF_of_mem_Icc (μ := P) meas.aemeasurable (ae_of_all _ bounds)
  let t := 4 * (Q.real E - P.real E)
  let c := t ^ 2 / 8
  let f x := t * (I x - P.real E) - c
  have hi := Integrable.of_mem_Icc 0 1 meas.aemeasurable (ae_of_all Q bounds)
  have centered : Integrable (fun x => I x - P.real E) Q := hi.sub (integrable_const _)
  have hf : Integrable f Q := (centered.const_mul t).sub (integrable_const _)
  have shifted x : exp (f x) = exp (-c) * exp (t * (I x - P.real E)) := by
    rw [← exp_add]
    congr 1
    dsimp [f]
    ring
  rw [mean P] at sg
  have he : Integrable (fun x => exp (f x)) P := by
    simp_rw [shifted]
    exact (sg.integrable_exp_mul t).const_mul _
  have mgf_bound : (∫ x, exp (t * (I x - P.real E)) ∂P) ≤ exp c := by
    have h := sg.mgf_le t
    simp [mgf] at h
    convert h using 2
    unfold c
    ring
  have moment : (∫ x, exp (f x) ∂P) ≤ 1 := by
    simp_rw [shifted]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left mgf_bound (exp_pos _).le).trans_eq (by rw [← exp_add]; simp)
  have lower := integral_le_tension Q P finite hf he moment
  have expectation : (∫ x, f x ∂Q) = t * (Q.real E - P.real E) - c := by
    dsimp only [f]
    rw [integral_sub (centered.const_mul t) (integrable_const _),
      integral_const_mul, integral_sub hi (integrable_const _), mean Q]
    simp
  rw [expectation] at lower
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  dsimp [c, t] at lower
  linarith only [lower]

/-- Squared form of the bound, also valid for mutually singular laws. -/
theorem event_bound_extended (Q P : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    {E : Set X} (hE : MeasurableSet E) :
    ENNReal.ofReal (2 * (Q.real E - P.real E)^2) ≤ tension Q P := by
  by_cases finite : tension Q P = ∞
  · rw [finite]
    exact le_top
  have sq := (Real.le_sqrt (abs_nonneg _) (div_nonneg ENNReal.toReal_nonneg (by norm_num))).mp (event_bound Q P finite hE)
  rw [sq_abs] at sq
  apply ENNReal.ofReal_le_of_le_toReal
  linarith

end TST.RelativeDissipation
