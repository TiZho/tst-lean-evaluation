module

public import TST.Effort
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section
namespace TST.ObservedPotential

open Filter
open scoped Topology RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- 13.11. Le second terme mesure la courbure de l'observation. -/
theorem pullback {Y : E → F} {H : F → ℝ} (ySmooth : ContDiff ℝ 2 Y)
    (hSmooth : ContDiff ℝ 2 H) (z : E) :
    gradient (H ∘ Y) z = (fderiv ℝ Y z).adjoint (gradient H (Y z)) ∧
    ∀ v w, fderiv ℝ (fderiv ℝ (H ∘ Y)) z v w =
      fderiv ℝ (fderiv ℝ H) (Y z) (fderiv ℝ Y z v) (fderiv ℝ Y z w) +
        fderiv ℝ H (Y z) (fderiv ℝ (fderiv ℝ Y) z v w) := by
  have dy := ySmooth.differentiable (by norm_num)
  have dh := hSmooth.differentiable (by norm_num)
  have chain := Effort.chain Y H z (fderiv ℝ Y) (fderiv ℝ H) _ _
    (Eventually.of_forall fun x => (dy x).hasFDerivAt)
    (Eventually.of_forall fun x => (dh x).hasFDerivAt)
    (((ySmooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) z).hasFDerivAt)
    (((hSmooth.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (Y z)).hasFDerivAt)
  refine ⟨?_, chain.2⟩
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert chain.1 using 1
  ext1 v
  rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.comp_apply, (dh (Y z)).hasGradientAt.hasFDerivAt.fderiv,
    InnerProductSpace.toDual_apply_apply]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Pour une observation linéaire, l'invisibilité vaut sur toute la fibre. -/
theorem linear_invisible (Y : E →L[ℝ] F) (H : F → ℝ) (z v : E) (hv : Y v = 0) :
    (H ∘ Y) (z + v) = (H ∘ Y) z := by simp [hv]

end TST.ObservedPotential
