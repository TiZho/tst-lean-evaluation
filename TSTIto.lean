module

public import TST.Generator
public import MathFin.Probability.Brownian.Ito.Filtered.JointItoFormula

@[expose] public section
namespace TST.Generator
open Matrix Finset
variable {ι : Type*} [Fintype ι]

/-- Les colonnes de Σ sont les amplitudes des deux bruits. -/
def twoColumns (b c : ι → ℝ) : Matrix ι (Fin 2) ℝ := fun i => ![b i, c i]

theorem two_trace (b c : ι → ℝ) (Q : Matrix ι ι ℝ) :
    (twoColumns b c * (twoColumns b c)ᵀ * Q).trace =
      ∑ i, ∑ k, Q i k * (b i * b k + c i * c k) := by
  rw [diffusion_trace, Fin.sum_univ_two]
  change (∑ i, b i * ∑ k, Q i k * b k) + (∑ i, c i * ∑ k, Q i k * c k) = _
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro k _
  ring

open MeasureTheory ProbabilityTheory MathFin.FilteredIto
open CommonIto CommonNoise CommonPredictable CommonRiemann CommonCovariation
open scoped NNReal
variable [DecidableEq ι]

/-- Générateur évalué à l'état x, avec dérive a et amplitudes b et c. -/
noncomputable def twoGenerator (H : (ι → ℝ) → ℝ) (x a b c : ι → ℝ) : ℝ :=
  let S := twoColumns b c
  let Q : Matrix ι ι ℝ := fun i k => pd2 H i k x
  (∑ i, pd H i x * a i) + (1 / 2) * (S * Sᵀ * Q).trace

theorem twoGenerator_eq (H : (ι → ℝ) → ℝ) (x a b c : ι → ℝ) :
    twoGenerator H x a b c = (∑ i, pd H i x * a i) +
      (1 / 2) * ∑ i, ∑ k, pd2 H i k x * (b i * b k + c i * c k) := by
  exact congrArg (fun z : ℝ => (∑ i, pd H i x * a i) + (1 / 2) * z)
    (two_trace b c (fun i k => pd2 H i k x))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {B Z : ℝ≥0 → Ω → ℝ}

/-- 8.5 à horizon fixé. Les deux sommes sont les intégrales d'Itô des
composantes du gradient pondérées par chaque colonne de la diffusion.
La convergence stochastique est démontrée par MathFin. -/
theorem ito_two (hP : IndependentPair ℱ B Z μ)
    (hB : ∀ ω, Continuous fun t : ℝ≥0 => B t ω)
    (hZ : ∀ ω, Continuous fun t : ℝ≥0 => Z t ω)
    {T : ℝ≥0} {X : ι → ℝ≥0 → Ω → ℝ} {x : ι → ℝ} {a b c : ι → ℝ≥0 → Ω → ℝ}
    {φB φZ : ι → Lp ℝ 2 (trimMeasureT (μ := μ) T ℱ)}
    (hX : ItoProc hP T X x a b c φB φZ)
    {H : (ι → ℝ) → ℝ} {C₁ C₂ : ℝ} (hH : ItoTest H C₁ C₂) :
    ∀ᵐ ω ∂μ, H (fun i => X i T ω) = H x
      + ∫ s in Set.Ioc 0 T, twoGenerator H (fun i => X i s ω) (fun i => a i s ω)
          (fun i => b i s ω) (fun i => c i s ω) ∂MathFin.ItoIntegralL2.timeMeasure
      + ∑ i, CommonIntegral.sIntegral T ℱ hP.left (Function.curry ⇑(mulKernel T
          (goodProcess_pd hX.proc hH i).pred (goodProcess_pd hX.proc hH i).bdd (φB i))) ω
      + ∑ i, CommonIntegral.sIntegral T ℱ hP.right (Function.curry ⇑(mulKernel T
          (goodProcess_pd hX.proc hH i).pred (goodProcess_pd hX.proc hH i).bdd (φZ i))) ω := by
  simpa only [twoGenerator_eq] using ito_formula_stochasticIntegral hP hB hZ hX hH

end TST.Generator
