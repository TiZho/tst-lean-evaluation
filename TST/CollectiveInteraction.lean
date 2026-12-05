module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.CollectiveInteraction
open MeasureTheory
open scoped ENNReal

/-- 15.8. Each factor is evaluated at the configuration and its parents. -/
theorem potential_sum {ι : Type*} (nodes : Finset ι) (factor : ι → ℝ)
    {joint : ℝ} (factored : joint = ∏ i ∈ nodes, factor i)
    (positive : ∀ i ∈ nodes, 0 < factor i) (c : ℝ) :
    -Real.log joint + c = (∑ i ∈ nodes, -Real.log (factor i)) + c := by
  rw [factored, Real.log_prod (fun i hi => (positive i hi).ne'), Finset.sum_neg_distrib]

/-- Parent-dependent normalizers contribute to the joint potential. -/
theorem anchored_factors {ι : Type*} (nodes : Finset ι) (factor peak : ι → ℝ)
    (positive : ∀ i ∈ nodes, 0 < factor i) (bounded : ∀ i ∈ nodes, factor i ≤ peak i) (c : ℝ) :
    (∀ i ∈ nodes, 0 ≤ -Real.log (factor i / peak i)) ∧
    -Real.log (∏ i ∈ nodes, factor i) + c =
      (∑ i ∈ nodes, -Real.log (factor i / peak i)) - (∑ i ∈ nodes, Real.log (peak i)) + c := by
  have hp i hi := (positive i hi).trans_le (bounded i hi)
  constructor
  · intro i hi
    exact neg_nonneg.mpr (Real.log_nonpos (div_pos (positive i hi) (hp i hi)).le
      ((div_le_one (hp i hi)).mpr (bounded i hi)))
  · rw [potential_sum nodes factor rfl positive, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Real.log_div (positive i hi).ne' (hp i hi).ne']
    ring

/-- Integrating out the last node preserves the mass of its predecessors.
Iteration eliminates nodes in reverse topological order. -/
theorem integrate_last {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν] (p : X → ℝ≥0∞) (k : X → Y → ℝ≥0∞)
    (hp : Measurable p) (hk : Measurable (Function.uncurry k))
    (normalized : ∀ᵐ x ∂μ, ∫⁻ y, k x y ∂ν = 1) :
    ∫⁻ z, p z.1 * k z.1 z.2 ∂μ.prod ν = ∫⁻ x, p x ∂μ := by
  rw [lintegral_prod]
  · apply lintegral_congr_ae
    filter_upwards [normalized] with x hx
    have measurable_slice : Measurable (k x) := hk.comp (measurable_prodMk_left (x := x))
    rw [lintegral_const_mul _ measurable_slice, hx, mul_one]
  · exact ((hp.comp measurable_fst).mul hk).aemeasurable

/-- 15.9. True denotes one, and the alternating term is negative on odd parity. -/
def mass (ε : ℝ) (a b c : Bool) : ℝ :=
  (1 + if ((a ^^ b) ^^ c) then -ε else ε) / 8

theorem positive_mass {ε : ℝ} (h : |ε| < 1) (a b c : Bool) : 0 < mass ε a b c := by
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  unfold mass
  split <;> linarith

theorem pair_marginals (ε : ℝ) (a b : Bool) :
    (∑ c, mass ε a b c) = 1/4 ∧ (∑ c, mass ε a c b) = 1/4 ∧
    (∑ c, mass ε c a b) = 1/4 := by
  cases a <;> cases b <;> norm_num [mass, Fintype.sum_bool] <;> ring

theorem single_marginals (ε : ℝ) (a : Bool) :
    (∑ b, ∑ c, mass ε a b c) = 1/2 ∧ (∑ b, ∑ c, mass ε b a c) = 1/2 ∧
    (∑ b, ∑ c, mass ε b c a) = 1/2 := by
  simp only [(pair_marginals ε _ _).1, (pair_marginals ε _ _).2.1, Fintype.sum_bool]
  norm_num

theorem normalized_mass (ε : ℝ) : ∑ a, ∑ b, ∑ c, mass ε a b c = 1 := by
  rw [Fintype.sum_bool, (single_marginals ε true).1, (single_marginals ε false).1]
  norm_num

theorem even_parity (ε : ℝ) :
    (∑ a, ∑ b, ∑ c, if ((a ^^ b) ^^ c) then 0 else mass ε a b c) = (1 + ε)/2 := by
  simp [mass]
  ring

theorem distinct_laws : Function.Injective mass := by
  intro ε δ h
  have e := congrFun (congrFun (congrFun h false) false) false
  simp [mass] at e
  linarith

end TST.CollectiveInteraction
