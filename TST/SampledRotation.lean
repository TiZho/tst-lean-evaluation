module

public import TST.InverseObservation
public import Mathlib.MeasureTheory.Constructions.Projective

@[expose] public section
noncomputable section
namespace TST.SampledRotation
open Matrix NormedSpace MeasureTheory ProbabilityTheory
open InverseObservation
open scoped Matrix.Norms.L2Operator MatrixOrder
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ
local notation "op" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 2)

/-- Action de la multiplication complexe dans les coordonnées réelles du plan. -/
private def plane : ℂ →+* M where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

private def exponent (r ω h : ℝ) : ℂ := ↑(-r*h) - ↑(ω*h) * Complex.I

/-- Exponentielle de la dérive transposée sous la représentation complexe. -/
private theorem dual_rotation (r ω h : ℝ) :
    GaussianFlow.dual (circulation ω - r • (1 : M)) h = op (plane (Complex.exp (exponent r ω h))) := by
  let f := (op).toAlgEquiv.toRingEquiv.toRingHom.comp plane
  have cp : Continuous plane := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [plane] <;> fun_prop
  have cf : Continuous f := (op).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional.comp cp
  have mapExp := map_exp_of_mem_ball (𝕂 := ℝ) f cf (exponent r ω h)
    (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)
  rw [← Complex.exp_eq_exp_ℂ] at mapExp
  have coords : plane (exponent r ω h) = h • (circulation ω - r • (1 : M))ᵀ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [plane,exponent,circulation] <;> ring
  change _ = f (Complex.exp (exponent r ω h))
  rw [mapExp]
  change _ = exp (op (plane (exponent r ω h)))
  rw [coords,map_smul]
  rfl

/-- Décalage de fréquence d'un nombre entier de tours par période d'échantillonnage. -/
theorem alias_dual (r ω : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (n : ℤ) :
    GaussianFlow.dual (circulation (ω + 2*Real.pi*n/Δ) - r • (1 : M)) Δ =
      GaussianFlow.dual (circulation ω - r • (1 : M)) Δ := by
  rw [dual_rotation,dual_rotation]
  have angle : (ω + 2*Real.pi*n/Δ)*Δ = ω*Δ + n*(2*Real.pi) := by
    field_simp
  have turns : exponent r (ω + 2*Real.pi*n/Δ) Δ =
      exponent r ω Δ + (↑(-n) : ℂ) * (2 * Real.pi * Complex.I) := by
    unfold exponent
    rw [angle]
    push_cast
    ring
  rw [turns,Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Le bruit accumulé en un pas dépend de l'amortissement, quelle que soit la fréquence. -/
theorem rotation_innovation (r ω h : ℝ) :
    GaussianFlow.innovation 1 (circulation ω - r • (1 : M)) h =
      (1-Real.exp (-2*r*h)) • (1 : M) := by
  let z := Complex.exp (exponent r ω h)
  have gram : (plane z)ᵀ * plane z = Complex.normSq z • (1 : M) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [plane,Matrix.mul_apply,Fin.sum_univ_two,Complex.normSq_apply] <;> ring
  have normsq : Complex.normSq z = Real.exp (-2*r*h) := by
    rw [Complex.normSq_eq_norm_sq,Complex.norm_exp,pow_two,← Real.exp_add]
    congr 1
    simp [exponent]
    ring
  simp only [GaussianFlow.innovation,dual_rotation,StarAlgEquiv.symm_apply_apply,mul_one]
  change 1 - (plane z)ᵀ * plane z = _
  rw [gram,normsq,sub_smul,one_smul]

/-- Même transition conditionnelle depuis tout point du plan. -/
theorem alias_transition (μ : E) (r ω : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (n : ℤ) (ν : Measure E) :
    GaussianFlow.evolve μ 1 (circulation (ω + 2*Real.pi*n/Δ) - r • (1 : M)) Δ ν =
      GaussianFlow.evolve μ 1 (circulation ω - r • (1 : M)) Δ ν := by
  simp only [GaussianFlow.evolve,GaussianFlow.innovation,alias_dual r ω hΔ n]

def appendStep (B : E →L[ℝ] E) (k : ℕ) (p : (Fin (k+1) → E) × E) : Fin (k+2) → E :=
  Fin.snoc p.1 (B (p.1 (Fin.last k)) + p.2)

private theorem measurable_append (B : E →L[ℝ] E) (k : ℕ) : Measurable (appendStep B k) := by
  apply Measurable.of_eval
  intro i
  cases i using Fin.lastCases with
  | last => simp only [appendStep, Fin.snoc_last]; fun_prop
  | cast i => simp only [appendStep, Fin.snoc_castSucc]; fun_prop

/-- Loi jointe de k+1 observations. Chaque pas ajoute une innovation indépendante
à la propagation du dernier état et conserve toutes les observations précédentes. -/
def pathLaw (P Q : Measure E) (B : E →L[ℝ] E) : (k : ℕ) → Measure (Fin (k+1) → E)
  | 0 => P.map fun x _ => x
  | k+1 => ((pathLaw P Q B k).prod Q).map (appendStep B k)

private theorem last_marginal (P Q : Measure E) [IsProbabilityMeasure Q] (B : E →L[ℝ] E)
    (fixed : (P.map B) ∗ Q = P) (k : ℕ) :
    (pathLaw P Q B k).map (fun p => p (Fin.last k)) = P := by
  induction k with
  | zero =>
    have hm : Measurable (fun (x : E) (_ : Fin 1) => x) := by fun_prop
    rw [pathLaw, Measure.map_map (measurable_pi_apply (Fin.last 0)) hm]
    exact Measure.map_id
  | succ k ih =>
    let H := pathLaw P Q B k
    let last := fun p : Fin (k+1) → E => p (Fin.last k)
    have hm : Measurable last := measurable_pi_apply _
    have maps := Measure.map_prod_map H Q (B.continuous.measurable.comp hm) measurable_id
    rw [← Measure.map_map B.continuous.measurable hm, ih, Measure.map_id] at maps
    change ((P.map B).prod Q).map (fun p : E × E => p.1 + p.2) = P at fixed
    rw [maps, Measure.map_map (by fun_prop) ((B.continuous.measurable.comp hm).prodMap measurable_id)] at fixed
    rw [pathLaw, Measure.map_map (measurable_pi_apply (Fin.last (k+1))) (measurable_append B k)]
    simpa only [Function.comp_def,appendStep,Fin.snoc_last,Prod.map_fst,Prod.map_snd,id_eq,last,H] using fixed

def sampled (μ : E) (A : M) (Δ : ℝ) :=
  let B := (GaussianFlow.dual A Δ).adjoint
  pathLaw (multivariateGaussian μ 1)
    (multivariateGaussian (μ - B μ) (GaussianFlow.innovation 1 A Δ)) B

/-- Chaque coordonnée terminale a la loi stationnaire du lot 12. -/
theorem sampled_marginal (μ : E) {r : ℝ} (hr : 0 < r) (ω : ℝ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (k : ℕ) :
    (sampled μ (circulation ω - r • (1 : M)) Δ k).map (fun p => p (Fin.last k)) =
      multivariateGaussian μ 1 :=
  last_marginal _ _ _ (rotating_stationary μ hr ω Δ hΔ) k

/-- 13.5. Égalité des lois jointes sur chaque préfixe de la trajectoire stationnaire. -/
theorem alias_sampled (μ : E) {r : ℝ} (hr : 0 < r) (ω : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (n : ℤ) :
    let A := circulation ω - r • (1 : M)
    let A' := circulation (ω + 2*Real.pi*n/Δ) - r • (1 : M)
    let P := multivariateGaussian μ (1 : M)
    GaussianFlow.evolve μ 1 A Δ P = P ∧ GaussianFlow.evolve μ 1 A' Δ P = P ∧
      ∀ k, sampled μ A' Δ k = sampled μ A Δ k := by
  refine ⟨rotating_stationary μ hr ω Δ hΔ.le,rotating_stationary μ hr _ Δ hΔ.le,?_⟩
  intro k
  simp only [sampled,GaussianFlow.innovation,alias_dual r ω hΔ n]

/-- Les lois sur la suite entière sont déterminées par les lois des préfixes. -/
theorem alias_process_law (μ : E) {r : ℝ} (hr : 0 < r) (ω : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (n : ℤ)
    (ρ σ : Measure (ℕ → E)) [IsProbabilityMeasure ρ]
    (initialSegmentρ : ∀ k, ρ.map (fun x (i : Fin (k+1)) => x i) =
      sampled μ (circulation ω - r • (1 : M)) Δ k)
    (initialSegmentσ : ∀ k, σ.map (fun x (i : Fin (k+1)) => x i) =
      sampled μ (circulation (ω + 2*Real.pi*n/Δ) - r • (1 : M)) Δ k) : σ = ρ := by
  apply IsProjectiveLimit.unique (P := fun I => ρ.map I.restrict) _ (fun _ => rfl)
  intro I
  let k := I.sup id
  let idx (i : I) : Fin (k+1) := ⟨i.val,Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)⟩
  let select := fun (x : Fin (k+1) → E) (i : I) => x (idx i)
  let initialSegment := fun (x : ℕ → E) (i : Fin (k+1)) => x i
  have ms : Measurable select := .of_eval fun i => measurable_pi_apply (idx i)
  have mp : Measurable initialSegment := .of_eval fun i => measurable_pi_apply i.val
  have eq := (initialSegmentσ k).trans (((alias_sampled μ hr ω hΔ n).2.2 k).trans (initialSegmentρ k).symm)
  change σ.map (select ∘ initialSegment) = ρ.map (select ∘ initialSegment)
  rw [← Measure.map_map ms mp,← Measure.map_map ms mp,eq]

/-- 14.5. À une demi-seconde, les deux opérateurs ont des signes opposés. -/
theorem half_step_distinct :
    GaussianFlow.dual (circulation (1 + 2*Real.pi) - (2/5 : ℝ) • (1 : M)) (1/2) ≠
      GaussianFlow.dual (circulation 1 - (2/5 : ℝ) • (1 : M)) (1/2) := by
  rw [dual_rotation, dual_rotation]
  let z := Complex.exp (exponent (2/5) 1 (1/2))
  have angle : exponent (2/5) (1+2*Real.pi) (1/2) =
      exponent (2/5) 1 (1/2) + -(Real.pi * Complex.I) := by
    unfold exponent
    push_cast
    ring
  rw [angle, Complex.exp_add, Complex.exp_neg_pi_mul_I, mul_neg_one]
  intro eq
  have matrices : plane (-z) = plane z := (op).injective eq
  have re := congrArg (fun A : M => A 0 0) matrices
  have im := congrArg (fun A : M => A 1 0) matrices
  change -z.re = z.re at re
  change -z.im = z.im at im
  have zero : z = 0 := Complex.ext (show z.re = 0 by linarith) (show z.im = 0 by linarith)
  exact Complex.exp_ne_zero _ zero

/-- À une seconde les lois jointes coïncident pour toute longueur d'historique. -/
theorem integer_samples (k : ℕ) :
    sampled 0 (circulation (1+2*Real.pi) - (2/5 : ℝ) • (1 : M)) 1 k =
    sampled 0 (circulation 1 - (2/5 : ℝ) • (1 : M)) 1 k := by
  simpa using (alias_sampled 0 (by norm_num : (0:ℝ) < 2/5) 1 (by norm_num : (0:ℝ) < 1)
    (1 : ℤ)).2.2 k

end TST.SampledRotation
