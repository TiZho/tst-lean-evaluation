module

public import TST.InverseObservation
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section
noncomputable section
namespace TST.LagIdentification
open Matrix NormedSpace MeasureTheory ProbabilityTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder Topology

variable {ι β Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
local notation "M" => Matrix ι ι ℝ
variable [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]

/-- Covariance orientée, indice de l'état futur en ligne et de l'état présent en colonne. -/
def cross (Y X : ι → Ω → ℝ) : M := fun i j => covariance (Y i) (X j) P

def flow (A : M) (h : ℝ) : M := exp (h • A)

def propagate (F : M) (X : ι → Ω → ℝ) (i : ι) : Ω → ℝ := ∑ j, F i j • X j

/-- Version centrée de la solution sur un pas, avec l'innovation future Z. -/
def future (A : M) (X : ι → Ω → ℝ) (Z : ℝ → ι → Ω → ℝ) (h : ℝ) :=
  propagate (flow A h) X + Z h

omit [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure P] in
private theorem flip (Y X : ι → Ω → ℝ) : (cross P Y X)ᵀ = cross P X Y := by
  ext i j
  exact covariance_comm _ _

omit [DecidableEq ι] in
private theorem weighted (F : M) (X Y : ι → Ω → ℝ)
    (hx : ∀ i, MemLp (X i) 2 P) (hy : ∀ i, MemLp (Y i) 2 P) :
    cross P (propagate F X) Y = F * cross P X Y := by
  ext i j
  simp only [cross,propagate,Matrix.mul_apply,covariance_sum_left (fun k => (hx k).const_smul (F i k)) (hy j),
    covariance_smul_left]

omit [DecidableEq ι] [IsProbabilityMeasure P] in
private theorem propagated_lp (F : M) (X : ι → Ω → ℝ)
    (hx : ∀ i, MemLp (X i) 2 P) (i : ι) : MemLp (propagate F X i) 2 P :=
  memLp_finsetSum' _ fun j _ => (hx j).const_smul (F i j)

omit [Fintype ι] [DecidableEq ι] in
private theorem add_left (X Y Z : ι → Ω → ℝ) (hx : ∀ i, MemLp (X i) 2 P)
    (hy : ∀ i, MemLp (Y i) 2 P) (hz : ∀ i, MemLp (Z i) 2 P) :
    cross P (X+Y) Z = cross P X Z + cross P Y Z := by
  ext i j
  exact covariance_add_left (hx i) (hy i) (hz j)

/-- 13.4. Covariance orientée et covariance marginale issues d'une innovation indépendante. -/
theorem step_covariances (A : M) (X : ι → Ω → ℝ) (Z : ℝ → ι → Ω → ℝ) (h : ℝ)
    (hx : ∀ i, MemLp (X i) 2 P) (hz : ∀ i, MemLp (Z h i) 2 P)
    (indep : ∀ i j, IndepFun (Z h i) (X j) P) :
    let F := flow A h
    let Y := future A X Z h
    cross P Y X = F * cross P X X ∧
      cross P Y Y = F * cross P X X * Fᵀ + cross P (Z h) (Z h) := by
  intro F Y
  have zero : cross P (Z h) X = 0 := by
    ext i j
    exact (indep i j).covariance_eq_zero (hz i) (hx j)
  have fy := propagated_lp P F X hx
  have hy i : MemLp (Y i) 2 P := (fy i).add (hz i)
  have lag : cross P Y X = F * cross P X X := by
    change cross P (propagate F X + Z h) _ = _
    rw [add_left P _ _ _ fy hz hx,weighted P _ _ _ hx hx,zero,add_zero]
  have noise : cross P Y (Z h) = cross P (Z h) (Z h) := by
    change cross P (propagate F X + Z h) _ = _
    rw [add_left P _ _ _ fy hz hz,weighted P _ _ _ hx hz,← flip P (Z h) X,
      zero,transpose_zero,mul_zero,zero_add]
  refine ⟨lag,?_⟩
  calc cross P Y Y = (cross P Y Y)ᵀ := (flip P Y Y).symm
       _ = (F * cross P X Y + cross P (Z h) Y)ᵀ := by
         exact congrArg transpose ((add_left P _ _ Y fy hz hy).trans
           (congrArg (· + cross P (Z h) Y) (weighted P F X Y hx hy)))
       _ = _ := by rw [transpose_add,transpose_mul,flip,flip,lag,noise]

@[simp] private theorem flow_zero (A : M) : flow A 0 = 1 :=
  (congrArg exp (zero_smul ℝ A)).trans NormedSpace.exp_zero

private theorem flow_derivative (A : M) : HasDerivAt (flow A) A 0 := by
  apply (hasDerivAt_exp_smul_const' A (0:ℝ)).congr_deriv
  change A * flow A 0 = A
  rw [flow_zero,mul_one]

private theorem flow_transpose (A : M) (h : ℝ) : (flow A h)ᵀ = flow Aᵀ h := by
  rw [flow, ← Matrix.exp_transpose, transpose_smul]
  rfl

/-- Les données de second ordre de la solution linéaire : stationnarité et covariance
de l'intégrale du bruit (forme de l'isométrie d'Itô pour un intégrande déterministe). -/
structure StationaryStep (A : M) (B : Matrix ι β ℝ) (X : ι → Ω → ℝ) (Z : ℝ → ι → Ω → ℝ) : Prop where
  current_lp : ∀ i, MemLp (X i) 2 P
  noise_lp : ∀ h ≥ 0, ∀ i, MemLp (Z h i) 2 P
  independent : ∀ h ≥ 0, ∀ i j, IndepFun (Z h i) (X j) P
  stationary : ∀ h ≥ 0, cross P (future A X Z h) (future A X Z h) = cross P X X
  innovation_cov : ∀ h ≥ 0, cross P (Z h) (Z h) =
    ∫ s in 0..h, flow A s * (B*Bᵀ) * (flow A s)ᵀ

/-- Le bilan de Lyapunov est déduit en dérivant à droite la covariance stationnaire. -/
theorem lyapunov_of_stationary (A : M) (B : Matrix ι β ℝ) (X : ι → Ω → ℝ)
    (Z : ℝ → ι → Ω → ℝ) (model : StationaryStep P A B X Z) :
    let C := cross P X X
    A*C + C*Aᵀ + B*Bᵀ = 0 := by
  intro C
  have d := flow_derivative A
  have dt : HasDerivAt (fun s => (flow A s)ᵀ) Aᵀ 0 := by
    simpa only [flow_transpose] using flow_derivative Aᵀ
  let g := fun s => flow A s * (B*Bᵀ) * (flow A s)ᵀ
  have cont (K : M) : Continuous (flow K) := continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_exp_smul_const' K s).continuousAt
  have cg : Continuous g := by
    simp only [g,flow_transpose]
    exact ((cont A).mul continuous_const).mul (cont Aᵀ)
  have di := intervalIntegral.integral_hasDerivAt_right (a := 0) (b := 0)
    (cg.intervalIntegrable _ _) cg.aestronglyMeasurable.stronglyMeasurableAtFilter cg.continuousAt
  have der := (((d.mul_const C).mul dt).add di).hasDerivWithinAt (s := Ici 0)
  have same (h : ℝ) (hh : h ∈ Ici 0) := (step_covariances P A X Z h model.current_lp
    (model.noise_lp h hh) (model.independent h hh)).2
  have const : HasDerivWithinAt (fun _ : ℝ => C) _ (Ici 0) 0 :=
    der.congr_of_mem (fun h hh => by
      simpa only [C,g,Pi.add_apply,Pi.mul_apply,model.stationary h hh,model.innovation_cov h hh] using same h hh) le_rfl
  have eq := (const.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans ((hasDerivWithinAt_const 0 (Ici 0) C).derivWithin (uniqueDiffWithinAt_Ici 0))
  simpa [g] using eq

/-- 13.4. Reconstruction de A, puis des parties dissipative et antisymétrique de AΣ. -/
theorem reconstruct (A : M) (B : Matrix ι β ℝ) (X : ι → Ω → ℝ) (Z : ℝ → ι → Ω → ℝ)
    (model : StationaryStep P A B X Z) (pos : (cross P X X).PosDef) :
    let C := cross P X X
    let lag := fun h => cross P (future A X Z h) X
    let R := (-(1/2:ℝ)) • (A*C+C*Aᵀ)
    let J := (1/2:ℝ) • (A*C-C*Aᵀ)
    (∀ h ≥ 0, lag h = flow A h * C) ∧ derivWithin lag (Ici 0) 0 * C⁻¹ = A ∧
      R = (1/2:ℝ) • (B*Bᵀ) ∧ R.PosSemidef ∧ Jᵀ = -J ∧ (J-R)*C⁻¹ = A := by
  intro C lag R J
  have moments h (hh : 0 ≤ h) := (step_covariances P A X Z h model.current_lp
    (model.noise_lp h hh) (model.independent h hh)).1
  have d := ((flow_derivative A).mul_const C).hasDerivWithinAt.congr_of_mem moments (show (0:ℝ) ∈ Ici 0 from le_rfl)
  have bal := lyapunov_of_stationary P A B X Z model
  change A*C + C*Aᵀ + B*Bᵀ = 0 at bal
  have dissip : R = (1/2:ℝ) • (B*Bᵀ) := by
    change (-(1/2:ℝ)) • (A*C+C*Aᵀ) = _
    rw [eq_neg_of_add_eq_zero_left bal,neg_smul,smul_neg,neg_neg]
  have sym : Cᵀ = C := flip P X X
  refine ⟨moments,?_,dissip,?_,?_,?_⟩
  · rw [d.derivWithin (uniqueDiffWithinAt_Ici 0),mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp pos.isUnit)]
  · rw [dissip]
    exact PosSemidef.smul (by simpa using posSemidef_self_mul_conjTranspose B) (by norm_num : (0:ℝ) ≤ 1/2)
  · simp only [J,transpose_smul,transpose_sub,transpose_mul,transpose_transpose,sym,← smul_neg,neg_sub]
  · have split : J-R = A*C := by
      dsimp only [J,R]
      module
    rw [split,mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp pos.isUnit)]

section GaussianTransition
local notation "E" => EuclideanSpace ℝ ι
local notation "op" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)

/-- Covariance accumulée par un bruit constant, y compris de rang déficient. -/
def gramian (A : M) (B : Matrix ι β ℝ) (h : ℝ) : M :=
  ∫ s in 0..h, flow A s * (B*Bᵀ) * (flow A s)ᵀ

theorem gramian_psd (A : M) (B : Matrix ι β ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (gramian A B h).PosSemidef := by
  rw [← nonneg_iff_posSemidef,gramian,intervalIntegral.integral_of_le hh]
  apply integral_nonneg
  intro s
  have pos : (B*Bᵀ).PosSemidef := by simpa using posSemidef_self_mul_conjTranspose B
  exact (show (flow A s * (B*Bᵀ) * (flow A s)ᵀ).PosSemidef by
    simpa using pos.mul_mul_conjTranspose_same (flow A s)).nonneg

def kick (A : M) (B : Matrix ι β ℝ) (h : ℝ) : E →L[ℝ] E :=
  op (CFC.sqrt (gramian A B h))

/-- Réalisation des observations de deux instants sur la loi produit de l'état
centré et d'un vecteur normal standard indépendant. -/
theorem gaussian_stationary_step (A : M) (B : Matrix ι β ℝ) (π : Measure E) [IsProbabilityMeasure π]
    (square : ∀ i, MemLp (fun x : E => x i) 2 π)
    (invariant : ∀ h ≥ 0, (π.prod (stdGaussian E)).map
      (fun p => op (flow A h) p.1 + kick A B h p.2) = π) :
    StationaryStep (π.prod (stdGaussian E)) A B (fun i (p : E × E) => p.1 i)
      (fun h i (p : E × E) => kick A B h p.2 i) := by
  let G := stdGaussian E
  let m := π.prod G
  let X := fun i (p : E × E) => p.1 i
  let Z := fun h i (p : E × E) => kick A B h p.2 i
  let Y := fun h (p : E × E) => op (flow A h) p.1 + kick A B h p.2
  have noiseLaw h : MeasurePreserving (fun p : E × E => kick A B h p.2) m
      (multivariateGaussian 0 (gramian A B h)) := by
    apply MeasurePreserving.comp _ (measurePreserving_snd (μ := π) (ν := G))
    exact ⟨(kick A B h).continuous.measurable,by simp [G,kick,multivariateGaussian]⟩
  have mapped {f : E × E → E} {η : Measure E} (law : MeasurePreserving f m η) (i j : ι) :
      covariance (fun p => f p i) (fun p => f p j) m =
        covariance (fun x : E => x i) (fun x : E => x j) η := by
    rw [← law.map_eq]
    exact (covariance_map_fun (μ := m) (X := fun x : E => x i) (Y := fun x : E => x j)
      (by fun_prop) (by fun_prop) law.measurable.aemeasurable).symm
  have rep (h i p) : future A X Z h i p = Y h p i := by
    change (∑ j, flow A h i j • X j) p + _ = _
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,X]
    rfl
  refine ⟨fun i => (square i).comp_fst G,?_,?_,?_,?_⟩
  · intro h hh i
    have mp := (measurePreserving_eval_multivariateGaussian (μ := (0:E)) (i := i)
      (gramian_psd A B hh)).comp (noiseLaw h)
    exact (memLp_id_gaussianReal 2).comp_measurePreserving mp
  · intro h _ i j
    exact (indepFun_prod (μ := π) (ν := G) (X := fun x : E => x j)
      (Y := fun z : E => kick A B h z i) (by fun_prop) (by fun_prop)).symm
  · intro h hh
    ext i j
    change covariance (future A X Z h i) (future A X Z h j) m = covariance (X i) (X j) m
    have law : MeasurePreserving (Y h) m π :=
      ⟨(by dsimp only [Y]; fun_prop),invariant h hh⟩
    rw [funext (rep h i),funext (rep h j),mapped law]
    exact (mapped (measurePreserving_fst (μ := π) (ν := G)) i j).symm
  · intro h hh
    ext i j
    exact (mapped (noiseLaw h) i j).trans (covariance_eval_multivariateGaussian (gramian_psd A B hh) i j)

end GaussianTransition
end TST.LagIdentification
