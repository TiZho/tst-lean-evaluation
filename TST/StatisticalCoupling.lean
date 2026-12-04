module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.StatisticalCoupling

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology

def interaction (joint marginalX marginalY : ℝ) : ℝ :=
  Real.log (joint / (marginalX * marginalY))

def potential (density offset : ℝ) : ℝ := -Real.log density + offset

/-- 15.2. Identité ponctuelle sur le domaine de positivité des densités. -/
theorem joint_potential {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (c cX cY : ℝ) :
    potential p c = potential a cX + potential b cY - interaction p a b + c - cX - cY := by
  simp only [potential, interaction, Real.log_div hp.ne' (mul_pos ha hb).ne',
    Real.log_mul ha.ne' hb.ne']
  ring

section Derivatives
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Dérivée partielle en x du bilan, sur un voisinage où les densités sont positives. -/
theorem first_partial (p : E → F → ℝ) (a : E → ℝ) (b : F → ℝ) (c cX : ℝ)
    {x : E} (y : F) (hp : ∀ᶠ u in 𝓝 x, 0 < p u y ∧ 0 < a u) (hb : 0 < b y)
    (ha : DifferentiableAt ℝ (fun u => potential (a u) cX) x)
    (hi : DifferentiableAt ℝ (fun u => interaction (p u y) (a u) (b y)) x) :
    fderiv ℝ (fun u => potential (p u y) c) x =
      fderiv ℝ (fun u => potential (a u) cX) x -
      fderiv ℝ (fun u => interaction (p u y) (a u) (b y)) x := by
  have eqn : (fun u => potential (p u y) c) =ᶠ[𝓝 x]
      (fun u => potential (a u) cX - interaction (p u y) (a u) (b y) +
        (potential (b y) 0 + c - cX)) := by
    filter_upwards [hp] with u hu
    rw [joint_potential hu.1 hu.2 hb c cX 0]
    ring
  rw [eqn.fderiv_eq]
  exact ((ha.hasFDerivAt.sub hi.hasFDerivAt).add_const _).fderiv

/-- La dérivée en y de l'effort marginal en x est nulle. -/
theorem mixed_partial (p : E → F → ℝ) (a : E → ℝ) (b : F → ℝ) (c cX : ℝ)
    {x : E} {y : F} (ha : DifferentiableAt ℝ (fun u => potential (a u) cX) x)
    (localData : ∀ᶠ v in 𝓝 y, (∀ᶠ u in 𝓝 x, 0 < p u v ∧ 0 < a u) ∧ 0 < b v ∧
      DifferentiableAt ℝ (fun u => interaction (p u v) (a u) (b v)) x)
    (hi : DifferentiableAt ℝ (fun v =>
      fderiv ℝ (fun u => interaction (p u v) (a u) (b v)) x) y) :
    fderiv ℝ (fun v => fderiv ℝ (fun u => potential (p u v) c) x) y =
      -fderiv ℝ (fun v => fderiv ℝ (fun u => interaction (p u v) (a u) (b v)) x) y := by
  have eqn : (fun v => fderiv ℝ (fun u => potential (p u v) c) x) =ᶠ[𝓝 y]
      (fun v => fderiv ℝ (fun u => potential (a u) cX) x -
        fderiv ℝ (fun u => interaction (p u v) (a u) (b v)) x) :=
    localData.mono fun v hv => first_partial p a b c cX v hv.1 hv.2.1 ha hv.2.2
  rw [eqn.fderiv_eq]
  simpa [Pi.sub_def] using ((hasFDerivAt_const _ _).sub hi.hasFDerivAt).fderiv
end Derivatives

section Information
variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace X'] [MeasurableSpace Y']

def mutualInformation (P : Measure (X × Y)) : ℝ≥0∞ :=
  klDiv P (P.fst.prod P.snd)

theorem information_zero_iff (P : Measure (X × Y)) [IsProbabilityMeasure P] :
    0 ≤ mutualInformation P ∧ (mutualInformation P = 0 ↔ P = P.fst.prod P.snd) :=
  ⟨bot_le, klDiv_eq_zero_iff⟩

theorem information_integral (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (hac : P ≪ P.fst.prod P.snd) (hint : Integrable (llr P (P.fst.prod P.snd)) P) :
    mutualInformation P ≠ ⊤ ∧ (mutualInformation P).toReal = ∫ z, llr P (P.fst.prod P.snd) z ∂P :=
  ⟨klDiv_ne_top hac hint, toReal_klDiv_of_measure_eq hac (by simp)⟩

/-- Le transport des deux coordonnées transporte aussi le produit des marginales. -/
theorem information_transport (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (e : X ≃ᵐ X') (f : Y ≃ᵐ Y') :
    mutualInformation (P.map (e.prodCongr f)) = mutualInformation P := by
  let g := e.prodCongr f
  have hfst : (P.map g).fst = P.fst.map e := by
    simp only [Measure.fst, Measure.map_map, measurable_fst, g.measurable, e.measurable]
    rfl
  have hsnd : (P.map g).snd = P.snd.map f := by
    simp only [Measure.snd, Measure.map_map, measurable_snd, g.measurable, f.measurable]
    rfl
  change klDiv (P.map g) ((P.map g).fst.prod (P.map g).snd) = _
  rw [hfst, hsnd, Measure.map_prod_map _ _ e.measurable f.measurable]
  change klDiv (P.map g) ((P.fst.prod P.snd).map g) = klDiv P (P.fst.prod P.snd)
  apply le_antisymm (klDiv_map_le _ _ g.measurable)
  simpa using klDiv_map_le (P.map g) ((P.fst.prod P.snd).map g) g.symm.measurable
end Information
end TST.StatisticalCoupling
