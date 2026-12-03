module

public import TST.StatisticalGeometry
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section
noncomputable section
namespace TST.StatisticalChanges
open MeasureTheory Set
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Densité en coordonnées d'arrivée, sur la cible de la carte. -/
def transported (f : OpenPartialHomeomorph E E) (D : E → E →L[ℝ] E) (p : E → ℝ) (y : E) :=
  p (f.symm y) / |(D (f.symm y)).det|

omit [FiniteDimensional ℝ E] in
theorem transported_apply (f : OpenPartialHomeomorph E E) (D : E → E →L[ℝ] E)
    (p : E → ℝ) {x : E} (hx : x ∈ f.source) :
    transported f D p (f x) = p x / |(D x).det| := by
  simp [transported, f.left_inv hx]

/-- 12.7. Égalité des masses sur toute partie mesurable de la source.
Le choix de la densité transportée fixe aussi ses valeurs ponctuelles. -/
theorem density_change [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (f : OpenPartialHomeomorph E E) (D : E → E →L[ℝ] E)
    (deriv : ∀ x ∈ f.source, HasFDerivAt f (D x) x)
    (unit : ∀ x ∈ f.source, (D x).det ≠ 0) (p : E → ℝ)
    {s : Set E} (hs : MeasurableSet s) (sub : s ⊆ f.source) :
    (μ.withDensity (fun y => ENNReal.ofReal (transported f D p y))) (f '' s) =
      (μ.withDensity (fun x => ENNReal.ofReal (p x))) s := by
  have hd x hx := (deriv x (sub hx)).hasFDerivWithinAt (s := s)
  rw [withDensity_apply _ (measurable_image_of_fderivWithin hs hd (f.injOn.mono sub)),
    withDensity_apply _ hs, lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hd (f.injOn.mono sub)]
  apply setLIntegral_congr_fun hs
  intro x hx
  dsimp only
  rw [transported_apply f D p (sub hx), ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm, div_mul_cancel₀ _ (abs_ne_zero.mpr (unit x (sub hx)))]

def anchoredLog (p : E → ℝ) (reference x : E) := -Real.log (p x / p reference)

omit [FiniteDimensional ℝ E] in
/-- Le rapport est ancré au même état physique dans les deux cartes. -/
theorem anchored_change (f : OpenPartialHomeomorph E E) (D : E → E →L[ℝ] E)
    (p : E → ℝ) {r x : E} (hr : r ∈ f.source) (hx : x ∈ f.source)
    (pr : 0 < p r) (px : 0 < p x) (dr : (D r).det ≠ 0) (dx : (D x).det ≠ 0) :
    anchoredLog (transported f D p) (f r) (f x) = anchoredLog p r x +
      Real.log |(D x).det| - Real.log |(D r).det| := by
  unfold anchoredLog
  rw [transported_apply _ _ _ hx, transported_apply _ _ _ hr]
  simp only [Real.log_div (div_ne_zero px.ne' (abs_ne_zero.mpr dx))
    (div_ne_zero pr.ne' (abs_ne_zero.mpr dr)),Real.log_div px.ne' (abs_ne_zero.mpr dx),
    Real.log_div pr.ne' (abs_ne_zero.mpr dr),Real.log_div px.ne' pr.ne']
  ring

section Motion
omit [FiniteDimensional ℝ E]
variable [CompleteSpace E]
local notation "Op" => E →L[ℝ] E

/-- Dérivée de la précision au point où la covariance est inversible. -/
theorem inverse_rate (C : ℝ → Op) (t : ℝ) (V : Op)
    (dC : HasDerivAt C V t) (unit : IsUnit (C t)) :
    let K := Ring.inverse (C t)
    HasDerivAt (fun s => Ring.inverse (C s)) (-(K * V * K)) t := by
  obtain ⟨u,hu⟩ := unit
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at h
  have e := h.comp_hasDerivAt t dC
  simpa [Function.comp_def,← hu,Ring.inverse_unit,ContinuousLinearMap.mulLeftRight_apply] using e

/-- 12.9. Bilan du potentiel pour un état, un centre et une covariance mobiles.
La symétrie et l'inversibilité ne sont requises qu'à l'instant considéré. -/
theorem moving_energy (x μ : ℝ → E) (C : ℝ → Op) (t : ℝ) (v m : E) (V : Op)
    (dx : HasDerivAt x v t) (dm : HasDerivAt μ m t) (dC : HasDerivAt C V t)
    (unit : IsUnit (C t)) (symm : ∀ a b, ⟪C t a,b⟫ = ⟪a,C t b⟫) :
    let τ := Ring.inverse (C t) (x t - μ t)
    HasDerivAt (fun s => ⟪x s - μ s,Ring.inverse (C s) (x s - μ s)⟫ / 2)
      (⟪τ,v⟫ - ⟪τ,m⟫ - ⟪τ,V τ⟫ / 2) t := by
  intro τ
  let K := Ring.inverse (C t)
  have right (a : E) : C t (K a) = a :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ unit) a
  have self (a b : E) : ⟪a,K b⟫ = ⟪K a,b⟫ := by
    simpa only [right] using symm (K a) (K b)
  have dξ := dx.sub dm
  have dh := (dξ.inner ℝ ((inverse_rate C t V dC unit).clm_apply dξ)).div_const 2
  convert dh using 1
  change ⟪τ,v⟫ - ⟪τ,m⟫ - ⟪τ,V τ⟫ / 2 =
    (⟪x t - μ t,-(K (V τ)) + K (v-m)⟫ + ⟪v-m,τ⟫) / 2
  rw [inner_add_right, inner_neg_right,self (x t - μ t) (V τ),self (x t - μ t) (v-m),real_inner_comm (v-m) τ]
  change _ = (-⟪τ,V τ⟫ + ⟪v-m,τ⟫ + ⟪v-m,τ⟫) / 2
  rw [inner_sub_left,real_inner_comm v τ,real_inner_comm m τ]
  ring
end Motion
end TST.StatisticalChanges
