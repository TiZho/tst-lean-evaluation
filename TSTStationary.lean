module

public import TSTFinite
public import TST.LangevinBackward
public import TST.LangevinCompensation
public import TST.GaussianFlow
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

@[expose] public section
noncomputable section
namespace TST.GaussianRealization
open Matrix Finset MeasureTheory Set
open scoped NNReal MatrixOrder Matrix.Norms.L2Operator
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
local notation "V" => I → ℝ
def form (K : Matrix I I ℝ) := K.toBilin'.toContinuousBilinearMap
def energy (K : Matrix I I ℝ) (μ x : V) := form K (x-μ) (x-μ) / 2

private theorem form_sym (K : Matrix I I ℝ) (sym : Kᵀ = K) (u v : V) :
    form K u v = form K v u := by
  simpa only [form,LinearMap.toContinuousBilinearMap_apply,Matrix.toBilin'_apply',sym] using
    dotProduct_transpose_mulVec K u v

private theorem gradient (K : Matrix I I ℝ) (sym : Kᵀ = K) (μ x : V) :
    HasFDerivAt (energy K μ) (form K (x-μ)) x := by
  have du := (hasFDerivAt_id (𝕜 := ℝ) x).sub_const μ
  have dg := (((form K).hasFDerivAt.comp x du).clm_apply du).const_mul (1/2:ℝ)
  convert dg using 1
  · funext y
    change form K (y-μ) (y-μ) / 2 = 1/2 * form K (y-μ) (y-μ)
    ring
  · ext1 v
    change form K (x-μ) v = (1/2) * (form K (x-μ) v + form K v (x-μ))
    rw [form_sym K sym v]; ring

theorem smooth (K : Matrix I I ℝ) (μ : V) : ContDiff ℝ 2 (energy K μ) := by
  unfold energy
  fun_prop

theorem port_balance (K J R : Matrix I I ℝ) (sym : Kᵀ = K) (skew : Jᵀ = -J)
    (μ : V) (x : ℝ → V) (t : ℝ) (port : V)
    (motion : HasDerivAt x ((J-R) *ᵥ (K *ᵥ (x t-μ)) + port) t) :
    let τ := K *ᵥ (x t-μ)
    HasDerivAt (fun s => energy K μ (x s)) (τ ⬝ᵥ port - τ ⬝ᵥ (R *ᵥ τ)) t := by
  intro τ
  have skewPower : τ ⬝ᵥ (J *ᵥ τ) = 0 := by
    have e := dotProduct_transpose_mulVec J τ τ
    rw [skew,neg_mulVec,dotProduct_neg] at e
    linarith
  have e := (gradient K sym μ (x t)).comp_hasDerivAt t motion
  convert e using 1 <;> try rfl
  rw [form_sym K sym]
  simp only [form,LinearMap.toContinuousBilinearMap_apply,Matrix.toBilin'_apply']
  change _ = (((J-R) *ᵥ τ + port) ⬝ᵥ τ)
  rw [dotProduct_comm ((J-R) *ᵥ τ + port), dotProduct_add,sub_mulVec,dotProduct_sub,skewPower]
  ring


omit [DecidableEq J] in
theorem port_output (K A R : Matrix I I ℝ) (G : Matrix I J ℝ) (sym : Kᵀ = K)
    (skew : Aᵀ = -A) (μ : V) (x : ℝ → V) (t : ℝ) (u : J → ℝ)
    (motion : HasDerivAt x ((A-R) *ᵥ (K *ᵥ (x t-μ)) + G *ᵥ u) t) :
    let τ := K *ᵥ (x t-μ)
    HasDerivAt (fun s => energy K μ (x s)) ((Gᵀ *ᵥ τ) ⬝ᵥ u - τ ⬝ᵥ (R *ᵥ τ)) t := by
  intro τ
  rw [dotProduct_comm (Gᵀ *ᵥ τ),dotProduct_transpose_mulVec]
  exact port_balance K A R sym skew μ x t _ motion

theorem unforced_decay [Nonempty I] (K A R : Matrix I I ℝ) (hK : K.PosDef)
    (hR : R.PosDef) (skew : Aᵀ = -A) (μ : V) (x : ℝ → V) :
    ∃ l > 0, IsLeast (spectrum ℝ (CFC.sqrt K * R * CFC.sqrt K)) l ∧
      ∀ T : ℝ, 0 ≤ T → (∀ s ∈ Set.Icc 0 T, HasDerivAt x ((A-R) *ᵥ (K *ᵥ (x s-μ))) s) →
        energy K μ (x T) ≤ Real.exp (-2*l*T)*energy K μ (x 0) := by
  obtain ⟨l,hl,min,bound⟩ := GaussianFlow.spectral_dissipation K R hK hR
  refine ⟨l,hl,min,?_⟩
  intro T ht motion
  apply GaussianDynamics.decay (h := fun s => energy K μ (x s)) ht (d := fun s => (K *ᵥ (x s-μ)) ⬝ᵥ (R *ᵥ (K *ᵥ (x s-μ))))
  · intro s hs
    simpa using port_balance K A R (by simpa using hK.isHermitian.eq) skew μ x s 0
      (by simpa using motion s hs)
  · intro s _
    simp only [energy,form,LinearMap.toContinuousBilinearMap_apply,Matrix.toBilin'_apply']
    linarith [bound (x s-μ)]

open MathFin.FilteredIto.CommonIto
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
private theorem effort (K : Matrix I I ℝ) (μ x : V) (sym : Kᵀ = K) (i : I) :
    pd (energy K μ) i x = (K *ᵥ (x-μ)) i := by
  unfold pd
  rw [(gradient K sym μ x).fderiv,form_sym K sym]
  simp [form,Matrix.toBilin'_apply']

omit [Fintype J] [DecidableEq J] in
theorem noise_integrand (K : Matrix I I ℝ) (μ x : V) (sym : Kᵀ = K)
    (S : Matrix I J ℝ) (j : J) :
    (∑ i, pd (energy K μ) i x * S i j) = (Sᵀ *ᵥ (K *ᵥ (x-μ))) j := by
  simp only [effort K μ x sym]
  exact sum_congr rfl fun _ _ => mul_comm _ _

omit [DecidableEq J] in
theorem ou_generator (D : FiniteIto.Diffusion I J ℱ P T) (K A R : Matrix I I ℝ)
    (μ : V) (sym : Kᵀ = K) (skew : Aᵀ = -A) (t : ℝ≥0) (ω : Ω)
    (S : Matrix I J ℝ) (factor : S * Sᵀ = R+R)
    (drift : (fun i => D.a i t ω) = (A-R) *ᵥ (K *ᵥ (FiniteIto.state D t ω-μ)))
    (amplitude : (fun i j => D.b i j t ω) = S) :
    let τ := K *ᵥ (FiniteIto.state D t ω-μ)
    FiniteIto.generator D (energy K μ) t ω = (R*K).trace - τ ⬝ᵥ (R *ᵥ τ) := by
  intro τ
  have der : fderiv ℝ (energy K μ) = fun x => form K (x-μ) := funext fun x => (gradient K sym μ x).fderiv
  have hes x : fderiv ℝ (fderiv ℝ (energy K μ)) x = form K := by
    rw [der]
    exact ((form K).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const μ)).fderiv
  have p i : FiniteIto.first D (energy K μ) i t ω = τ i :=
    effort K μ _ sym i
  have q : (fun i k => FiniteIto.second D (energy K μ) i k t ω) = K := by
    funext i k
    simp [FiniteIto.second,pd2,hes,form]
  have z : τ ⬝ᵥ (A *ᵥ τ) = 0 := by
    have e := dotProduct_transpose_mulVec A τ τ
    rw [skew,neg_mulVec,dotProduct_neg] at e
    linarith
  unfold FiniteIto.generator
  simp only [p,amplitude,q,factor,add_mul,trace_add]
  change τ ⬝ᵥ (fun i => D.a i t ω) + _ = _
  rw [drift,sub_mulVec,dotProduct_sub,z]
  ring
/-- Bilan intégré presque sûr avec le bruit localisé du théorème d'Itô fini. -/
theorem ou_balance (D : FiniteIto.Diffusion I J ℱ P T) (K A R : Matrix I I ℝ)
    (μ : V) (sym : Kᵀ = K) (skew : Aᵀ = -A)
    (S : Matrix I J ℝ) (factor : S * Sᵀ = R+R)
    (drift : ∀ t ω, (fun i => D.a i t ω) = (A-R) *ᵥ (K *ᵥ (FiniteIto.state D t ω-μ)))
    (amplitude : ∀ t ω, (fun i j => D.b i j t ω) = S) :
    let τ := fun t ω => K *ᵥ (FiniteIto.state D t ω-μ)
    ∀ᵐ ω ∂P, energy K μ (FiniteIto.state D T ω) = energy K μ D.x +
      (∫ s in (0:ℝ)..(T:ℝ), (R*K).trace - τ s.toNNReal ω ⬝ᵥ (R *ᵥ τ s.toNNReal ω)) +
      FiniteIto.localNoise D (smooth K μ) ω := by
  intro τ
  filter_upwards [FiniteIto.finite_ito D (smooth K μ),FiniteIto.compensator_eq D (smooth K μ)]
    with ω h c
  simpa only [c,ou_generator D K A R μ sym skew _ _ S factor (drift _ _) (amplitude _ _)] using h
/-- Bilan en espérance à l'horizon T, sous les conditions de Fubini et de centrage du bruit. -/
theorem expected_balance (D : FiniteIto.Diffusion I J ℱ P T) (K A R : Matrix I I ℝ)
    (μ : V) (sym : Kᵀ = K) (skew : Aᵀ = -A)
    (S : Matrix I J ℝ) (factor : S * Sᵀ = R+R)
    (drift : ∀ t ω, (fun i => D.a i t ω) = (A-R) *ᵥ (K *ᵥ (FiniteIto.state D t ω-μ)))
    (amplitude : ∀ t ω, (fun i j => D.b i j t ω) = S) :
    let τ := fun (s : ℝ) ω => K *ᵥ (FiniteIto.state D s.toNNReal ω-μ)
    let power := fun s ω => τ s ω ⬝ᵥ (R *ᵥ τ s ω)
    let noise := FiniteIto.localNoise D (smooth K μ)
    Integrable (Function.uncurry power) ((volume.restrict (Set.Ioc 0 (T:ℝ))).prod P) →
    Integrable noise P → (∫ ω, noise ω ∂P) = 0 →
    (∫ ω, energy K μ (FiniteIto.state D T ω) ∂P) - energy K μ D.x =
      (T:ℝ)*(R*K).trace - ∫ s in 0..(T:ℝ), ∫ ω, power s ω ∂P := by
  intro τ power noise hi hn hz
  let m := volume.restrict (Set.Ioc 0 (T:ℝ))
  have hs : ∀ᵐ ω ∂P, Integrable (fun s => power s ω) m := hi.prod_left_ae
  have bal := ou_balance D K A R μ sym skew S factor drift amplitude
  have eq : ∀ᵐ ω ∂P, energy K μ (FiniteIto.state D T ω) =
      energy K μ D.x + ((T:ℝ)*(R*K).trace - ∫ s, power s ω ∂m) + noise ω := by
    filter_upwards [bal,hs] with ω hb hω
    rw [hb]
    congr 1
    congr 1
    change (∫ s in 0..(T:ℝ), (R*K).trace - power s ω) = _
    have ht := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mpr hω
    rw [intervalIntegral.integral_sub intervalIntegrable_const ht,intervalIntegral.integral_const,
      intervalIntegral.integral_of_le T.coe_nonneg,sub_zero,smul_eq_mul]
  have ir : Integrable (fun ω => ∫ s, power s ω ∂m) P := hi.integral_prod_right
  have delta : Integrable (fun ω => (T:ℝ)*(R*K).trace - ∫ s, power s ω ∂m) P :=
    (integrable_const _).sub ir
  have en : Integrable (fun ω => energy K μ D.x + ((T:ℝ)*(R*K).trace - ∫ s, power s ω ∂m)) P :=
    (integrable_const _).add delta
  rw [integral_congr_ae eq,integral_add en hn,hz,add_zero,
    integral_add (integrable_const _) delta,integral_sub (integrable_const _) ir,
    ← integral_integral_swap hi,intervalIntegral.integral_of_le T.coe_nonneg]
  simp

end TST.GaussianRealization

namespace TST.Langevin
open GaussianModel MeasureTheory ProbabilityTheory Matrix MathFin.FilteredIto.CommonNoise
open scoped NNReal Matrix.Norms.L2Operator

variable {d : ℕ} {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Centered Itô residual in the coordinates of the Euclidean Langevin path. -/
def coordinateResidual (b : Space d → Space d) (S : Matrix (Fin d) (Fin d) ℝ)
    (X : Ω → C(ℝ, Space d)) (ξ : Ω → Space d) (f : (Fin d → ℝ) → ℝ) :=
  FiniteIto.additiveResidual (fun t ω i => X ω (t : ℝ) i) (fun ω i => ξ ω i)
    (fun i t ω => b (X ω (t : ℝ)) i) S f

/-- Conditional Itô compensation for a specified additive solution. -/
theorem coordinate_ito_of_dynamics (fil : Filtration ℝ≥0 m)
    {b : Space d → Space d} (cb : Continuous b) (S : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Ω → Space d) (init : Measurable[fil 0] ξ)
    (W : ℝ≥0 → Ω → Space d) (cw : ∀ ω, Continuous (fun t => W t ω))
    (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i : Fin d, IsFilteredPreBrownian (fun s ω => W s ω i) fil P)
    (pair : ∀ i j : Fin d, i ≠ j →
      IndependentPair fil (fun t ω => W t ω i) (fun t ω => W t ω j) P)
    (X : Ω → C(ℝ, Space d)) (ax : Adapted fil (fun t ω => X ω (t : ℝ)))
    (eq : ∀ ω (t : ℝ≥0), X ω t =
      (ξ ω + ∫ s in 0..(t : ℝ), b (X ω s)) + Matrix.toEuclideanCLM (𝕜 := ℝ) S (W t ω)) :
    ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → ∀ s t : ℝ≥0, s ≤ t →
      (Integrable (coordinateResidual b S X ξ f t) P ∧
      P[coordinateResidual b S X ξ f t | fil s] =ᵐ[P] coordinateResidual b S X ξ f s) ∧
      FiniteIto.RepresentsIto fil P t (fun j u ω => W u ω j) bm S
        (fun u ω => (X ω (u : ℝ)).ofLp) f t (coordinateResidual b S X ξ f t) := by
  intro f hf cf s t hst
  let p (i : Fin d) : Space d →L[ℝ] ℝ := PiLp.proj _ _ i
  apply FiniteIto.additive_compact_ito (T := t) (fun j u ω => W u ω j) bm
    (fun j ω => (p j).continuous.comp (cw ω)) pair
    (fun u ω i => X ω (u : ℝ) i) (fun ω i => ξ ω i) (fun i u ω => b (X ω (u : ℝ)) i) S
    (fun i u => (p i).continuous.measurable.comp (ax u))
    (fun i => (p i).continuous.measurable.comp init)
    (fun i ω => (p i).continuous.comp ((X ω).continuous.comp NNReal.continuous_coe))
    (ae_of_all _ fun ω i => ((p i).continuous.comp
      (cb.comp ((X ω).continuous.comp NNReal.continuous_coe))).continuousOn) _ hf cf hst le_rfl
  refine ae_of_all _ fun ω i u _ => ?_
  have hi := (p i).intervalIntegral_comp_comm ((cb.comp (X ω).continuous).intervalIntegrable
    (μ := volume) 0 (u : ℝ))
  have clock := FiniteIto.real_time (fun v : ℝ≥0 => b (X ω (v : ℝ)) i) u
  have ci : (∫ r in (0 : ℝ)..(u : ℝ), b (X ω (r.toNNReal : ℝ)) i) =
      ∫ r in (0 : ℝ)..(u : ℝ), p i (b (X ω r)) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le u.coe_nonneg] at hr
    change b (X ω (r.toNNReal : ℝ)) i = b (X ω r) i
    rw [Real.coe_toNNReal r hr.1]
  rw [clock.trans (ci.trans hi)]
  have he := congrArg (p i) (eq ω u)
  rw [map_add, map_add] at he
  apply he.trans
  congr 1
  change WithLp.ofLp ((Matrix.toEuclideanCLM (𝕜 := ℝ) S) (W u ω)) i = _
  rw [ofLp_toEuclideanCLM, w₀]
  simp [mulVec, dotProduct]

/-- Conditional Itô compensation for a specified additive solution. -/
theorem coordinate_compensation_of_dynamics (fil : Filtration ℝ≥0 m)
    {b : Space d → Space d} (cb : Continuous b) (S : Matrix (Fin d) (Fin d) ℝ)
    (ξ : Ω → Space d) (init : Measurable[fil 0] ξ)
    (W : ℝ≥0 → Ω → Space d) (cw : ∀ ω, Continuous (fun t => W t ω))
    (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i : Fin d, IsFilteredPreBrownian (fun s ω => W s ω i) fil P)
    (pair : ∀ i j : Fin d, i ≠ j →
      IndependentPair fil (fun t ω => W t ω i) (fun t ω => W t ω j) P)
    (X : Ω → C(ℝ, Space d)) (ax : Adapted fil (fun t ω => X ω (t : ℝ)))
    (eq : ∀ ω (t : ℝ≥0), X ω t =
      (ξ ω + ∫ s in 0..(t : ℝ), b (X ω s)) + Matrix.toEuclideanCLM (𝕜 := ℝ) S (W t ω)) :
    ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → ∀ s t : ℝ≥0, s ≤ t →
      Integrable (coordinateResidual b S X ξ f t) P ∧
      P[coordinateResidual b S X ξ f t | fil s] =ᵐ[P] coordinateResidual b S X ξ f s := by
  intro f hf hc s t hst
  exact (coordinate_ito_of_dynamics fil cb S ξ init W cw w₀ bm pair X ax eq f hf hc s t hst).1

/-- The same Gibbs-started solution has finite second moments and satisfies
the conditional Itô identity for every compact C² coordinate test. -/
theorem exists_gibbs_started_compensation (fil : Filtration ℝ≥0 m)
    (J R : Space d →L[ℝ] Space d) (S : Matrix (Fin d) (Fin d) ℝ)
    {H : Space d → ℝ} {K : ℝ≥0} (reg : Continuous H) (lip : LipschitzWith K (gradient H))
    {Z : ℝ} (hz : 0 < Z) (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x)))
    (ξ : Ω → Space d) (init : Measurable[fil 0] ξ) (law : P.map ξ = gibbs H Z)
    (W : ℝ≥0 → Ω → Space d) (ad : Adapted fil W) (cw : ∀ ω, Continuous (fun t => W t ω))
    (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i : Fin d, IsFilteredPreBrownian (fun s ω => W s ω i) fil P)
    (pair : ∀ i j : Fin d, i ≠ j →
      IndependentPair fil (fun t ω => W t ω i) (fun t ω => W t ω j) P) :
    let b := fun x => (J - R) (gradient H x)
    ∃ X : Ω → C(ℝ, Space d), Adapted fil (fun t ω => X ω (t : ℝ)) ∧
      (∀ ω, X ω 0 = ξ ω) ∧ (∀ ω (t : ℝ≥0), X ω t =
        (ξ ω + ∫ s in 0..(t : ℝ), b (X ω s)) + (Matrix.toEuclideanCLM (𝕜 := ℝ) S) (W t ω)) ∧
      Measurable (fun z : ℝ × Ω => X z.2 (z.1.toNNReal : ℝ)) ∧
      (∀ t : ℝ≥0, Integrable (fun ω => ‖X ω (t : ℝ)‖^2) P) ∧
      ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → ∀ s t : ℝ≥0, s ≤ t →
        Integrable (coordinateResidual b S X ξ f t) P ∧
        P[coordinateResidual b S X ξ f t | fil s] =ᵐ[P] coordinateResidual b S X ξ f s := by
  intro b
  obtain ⟨X, ax, atZero, eq, joint, moments⟩ := exists_gibbs_started_langevin fil J R
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S) reg lip hz moment ξ init law W ad cw w₀ (fun i => (bm i).toIsPreBrownianReal)
  refine ⟨X, ax, atZero, eq, joint, moments, ?_⟩
  exact coordinate_compensation_of_dynamics fil ((J-R).continuous.comp lip.continuous) S
    ξ init W cw w₀ bm pair X ax eq

open Finset MathFin.FilteredIto.CommonIto

abbrev euclideanCoords (d : ℕ) : (Fin d → ℝ) ≃L[ℝ] Space d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm

theorem pd_coords {f : Space d → ℝ} (hf : Differentiable ℝ f) (i : Fin d) (y : Fin d → ℝ) :
    pd (f ∘ euclideanCoords d) i y = partialD i f (euclideanCoords d y) := by
  unfold pd partialD
  rw [fderiv_comp _ (hf _) (euclideanCoords d).differentiableAt, (euclideanCoords d).fderiv]
  rfl

private theorem pd2_coords {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) (i k : Fin d) (y : Fin d → ℝ) :
    pd2 (f ∘ euclideanCoords d) i k y = partialD i (partialD k f) (euclideanCoords d y) := by
  let g := f ∘ euclideanCoords d
  have hg : ContDiff ℝ 2 g := hf.comp (euclideanCoords d).contDiff
  have dg := (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
  have hk : pd g k = partialD k f ∘ euclideanCoords d :=
    funext (pd_coords (hf.differentiable (by norm_num)) k)
  have dp : Differentiable ℝ (partialD k f) :=
    ((hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      one_ne_zero).clm_apply (differentiable_const _)
  rw [← pd_coords dp, ← hk]
  unfold pd2 pd
  rw [fderiv_clm_apply (dg y) (differentiableAt_const (c := Pi.single k 1))]
  simp [g]

/-- Euclidean drift determined by the interconnection, dissipation and energy. -/
abbrev matrixDrift (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ) (x : Space d) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (J - R) (gradient H x)

/-- Identification of the coordinate Itô drift with the Euclidean Langevin generator. -/
theorem coordinate_ito_generator (J R S : Matrix (Fin d) (Fin d) ℝ)
    (cov : S * S.transpose = (2 : ℝ) • R) (H f : Space d → ℝ)
    (hf : ContDiff ℝ 2 f) (x : Space d) :
    (∑ i, pd (f ∘ WithLp.toLp 2) i x.ofLp * matrixDrift J R H x i) +
      (1/2 : ℝ) * ∑ i, ∑ k, ∑ j, pd2 (f ∘ WithLp.toLp 2) i k x.ofLp * S i j * S k j =
      langevinGenerator J R H f x := by
  have drift (i : Fin d) : matrixDrift J R H x i =
      ∑ j, (J i j - R i j) * partialD j H x := by
    simp [matrixDrift, ofLp_toEuclideanCLM, mulVec, dotProduct, gradient_coordinate,
      sub_mul, sum_sub_distrib]
  have first (i) : pd (f ∘ WithLp.toLp 2) i x.ofLp = partialD i f x :=
    pd_coords (hf.differentiable (by norm_num)) i x.ofLp
  have second (i k) : pd2 (f ∘ WithLp.toLp 2) i k x.ofLp = partialD i (partialD k f) x :=
    pd2_coords hf i k x.ofLp
  have contract (i k : Fin d) : (∑ j, pd2 (f ∘ WithLp.toLp 2) i k x.ofLp * S i j * S k j) =
      partialD i (partialD k f) x * (2 * R k i) := by
    have e : ∑ j, S k j * S i j = 2 * R k i := congrFun (congrFun cov k) i
    rw [second, ← e, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [contract, first, drift]
  rw [sum_comm (f := fun i k => partialD i (partialD k f) x * (2 * R k i)),
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

omit m in
/-- The compensator obtained by coordinate Itô is the time integral of the generator. -/
theorem coordinate_residual_eq (J R S : Matrix (Fin d) (Fin d) ℝ)
    (cov : S * S.transpose = (2 : ℝ) • R) {H f : Space d → ℝ}
    (cg : Continuous (gradient H)) (hf : ContDiff ℝ 2 f)
    (X : Ω → C(ℝ, Space d)) (ξ : Ω → Space d) (t : ℝ≥0) (ω : Ω) :
    coordinateResidual (matrixDrift J R H) S X ξ (f ∘ WithLp.toLp 2) t ω =
      compensated (langevinGenerator J R H) f (fun s z => X z (s.toNNReal : ℝ)) t ω -
        f (ξ ω) := by
  let g : (Fin d → ℝ) → ℝ := f ∘ WithLp.toLp 2
  let x (s : ℝ≥0) := X ω (s : ℝ)
  let a (i : Fin d) (s : ℝ≥0) := pd g i (x s).ofLp * matrixDrift J R H (x s) i
  let q (i k j : Fin d) (s : ℝ≥0) := pd2 g i k (x s).ofLp * S i j * S k j
  have cx : Continuous x := (X ω).continuous.comp NNReal.continuous_coe
  have cy : Continuous (fun s => (x s).ofLp) := (euclideanCoords d).symm.continuous.comp cx
  have hg : ContDiff ℝ 2 g := hf.comp (euclideanCoords d).contDiff
  have df := hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have bd : Continuous (matrixDrift J R H) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (J-R)).continuous.comp cg
  have ia (i) : IntegrableOn (a i) (Set.Ioc 0 t) MathFin.ItoIntegralL2.timeMeasure :=
    integrableOn_of_continuousOn (((df.continuous.comp cy).clm_apply continuous_const).mul
      ((PiLp.proj 2 (fun _ : Fin d => ℝ) i : Space d →L[ℝ] ℝ).continuous.comp (bd.comp cx))).continuousOn
  have iq (i k j) : IntegrableOn (q i k j) (Set.Ioc 0 t) MathFin.ItoIntegralL2.timeMeasure :=
    integrableOn_of_continuousOn (((((df.continuous_fderiv (by norm_num)).comp cy).clm_apply
      continuous_const).clm_apply continuous_const).mul_const _ |>.mul_const _).continuousOn
  have iq₁ i k := integrable_finsetSum univ (fun j _ => iq i k j)
  have iq₂ i := integrable_finsetSum univ (fun k _ => iq₁ i k)
  have integ : (∫ s in Set.Ioc 0 t, langevinGenerator J R H f (x s) ∂MathFin.ItoIntegralL2.timeMeasure) =
      (∑ i, ∫ s in Set.Ioc 0 t, a i s ∂MathFin.ItoIntegralL2.timeMeasure) +
      (1/2 : ℝ) * ∑ i, ∑ k, ∑ j, ∫ s in Set.Ioc 0 t, q i k j s ∂MathFin.ItoIntegralL2.timeMeasure := by
    have e (s) : langevinGenerator J R H f (x s) =
        (∑ i, a i s) + (1/2 : ℝ) * ∑ i, ∑ k, ∑ j, q i k j s :=
      (coordinate_ito_generator J R S cov H f hf (x s)).symm
    simp_rw [e]
    rw [integral_add (integrable_finsetSum _ fun i _ => ia i)
      ((integrable_finsetSum _ fun i _ => iq₂ i).const_mul _), integral_const_mul,
      integral_finsetSum _ (fun i _ => ia i), integral_finsetSum _ (fun i _ => iq₂ i)]
    congr 2
    exact sum_congr rfl fun i _ => by
      rw [integral_finsetSum _ (fun k _ => iq₁ i k)]
      exact sum_congr rfl fun k _ => integral_finsetSum _ (fun j _ => iq i k j)
  unfold coordinateResidual FiniteIto.additiveResidual compensated
  simp only [Function.comp_apply, Real.toNNReal_coe]
  rw [← FiniteIto.real_time (fun s : ℝ≥0 => langevinGenerator J R H f (x s)) t, integ]
  change f (x t) - f (ξ ω) - _ = f (x t) - _ - f (ξ ω)
  ring

private theorem weakForward_congr {T : ℝ} {L : (Space d → ℝ) → Space d → ℝ}
    {ρ ν : ℝ → Measure (Space d)} (h : Set.EqOn ρ ν (Set.Icc 0 T))
    (forward : WeakForward L T ρ) : WeakForward L T ν := by
  intro t ht
  obtain ⟨prob, moment, tests⟩ := forward t ht
  rw [← h ht]
  refine ⟨prob, moment, ?_⟩
  intro f hf cf
  obtain ⟨hi, eq⟩ := tests f hf cf
  have rate : Set.EqOn (fun s => ∫ x, L f x ∂ρ s) (fun s => ∫ x, L f x ∂ν s)
      (Set.uIcc 0 t) := by
    rw [Set.uIcc_of_le ht.1]
    intro s hs
    simp only [h ⟨hs.1, hs.2.trans ht.2⟩]
  exact ⟨hi.congr (rate.mono Set.uIoc_subset_uIcc), by
    rw [eq, h ⟨le_rfl, ht.1.trans ht.2⟩, intervalIntegral.integral_congr rate]⟩

/-- The compensated identities imply the weak forward equation for the same process. -/
theorem weak_forward_of_coordinate_compensation (fil : Filtration ℝ≥0 m)
    (J R S : Matrix (Fin d) (Fin d) ℝ) (cov : S * S.transpose = (2 : ℝ) • R)
    {H : Space d → ℝ} {K : ℝ≥0} (reg : ContDiff ℝ 1 H) (lip : LipschitzWith K (gradient H))
    (ξ : Ω → Space d) (init : Measurable[fil 0] ξ)
    (X : Ω → C(ℝ, Space d)) (ax : Adapted fil (fun t ω => X ω (t : ℝ)))
    (joint : Measurable (fun z : ℝ × Ω => X z.2 (z.1.toNNReal : ℝ)))
    (moments : ∀ t : ℝ≥0, Integrable (fun ω => ‖X ω (t : ℝ)‖^2) P)
    (tests : ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → ∀ s t : ℝ≥0, s ≤ t →
      Integrable (coordinateResidual (matrixDrift J R H) S X ξ f t) P ∧
      P[coordinateResidual (matrixDrift J R H) S X ξ f t | fil s] =ᵐ[P]
        coordinateResidual (matrixDrift J R H) S X ξ f s) :
    ∀ T : ℝ, WeakForward (langevinGenerator J R H) T (fun t => P.map (fun ω => X ω t)) := by
  let Y (s : ℝ) (ω : Ω) := X ω (s.toNNReal : ℝ)
  have ay : Adapted fil (fun t ω => Y t ω) := by simpa [Y] using ax
  have cy (ω) : Continuous (fun s => Y s ω) :=
    (X ω).continuous.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)
  intro T
  apply weakForward_congr (ρ := fun s => P.map (Y s))
  · intro s hs
    change P.map (fun ω => X ω (s.toNNReal : ℝ)) = P.map (fun ω => X ω s)
    rw [Real.coe_toNNReal s hs.1]
  apply langevin_marginals_weak_forward P fil Y joint T (fun t _ => moments t.toNNReal) J R reg
  intro f hf cf
  let g : (Fin d → ℝ) → ℝ := f ∘ WithLp.toLp 2
  have hg : ContDiff ℝ 2 g := hf.comp (euclideanCoords d).contDiff
  have cg : HasCompactSupport g := cf.comp_homeomorph (euclideanCoords d).toHomeomorph
  let N := coordinateResidual (matrixDrift J R H) S X ξ g
  let F : Ω → ℝ := f ∘ ξ
  let M := compensated (langevinGenerator J R H) f Y
  have identity (u : ℝ≥0) : M u = N u + F := by
    funext ω
    have e := coordinate_residual_eq J R S cov lip.continuous hf X ξ u ω
    change M u ω = N u ω + F ω
    change N u ω = M u ω - F ω at e
    linarith
  have mf : Measurable[fil 0] F := hf.continuous.measurable.comp init
  obtain ⟨C,hC⟩ := cf.exists_bound_of_continuous hf.continuous
  have intF : Integrable F P := Integrable.of_bound
    (mf.mono (fil.le 0) le_rfl).aestronglyMeasurable C (ae_of_all _ fun ω => hC (ξ ω))
  refine ⟨compensated_adapted ay cy hf.continuous (generator_test J R reg hf cf).1, ?_⟩
  intro s t hst
  obtain ⟨intN, condN⟩ := tests g hg cg s t hst
  change P[M t | fil s] =ᵐ[P] M s
  rw [identity t, identity s]
  apply (condExp_add intN intF (fil s)).trans
  rw [condExp_of_stronglyMeasurable (fil.le s)
    ((mf.mono (fil.mono (zero_le : 0 ≤ s)) le_rfl).stronglyMeasurable) intF]
  exact condN.add (Filter.EventuallyEq.rfl : F =ᵐ[P] F)

/-- The probability marginals of the Gibbs-started solution solve the weak forward
equation on every finite horizon for a noise factor with covariance 2R. -/
theorem exists_gibbs_started_weak_forward (fil : Filtration ℝ≥0 m)
    (J R S : Matrix (Fin d) (Fin d) ℝ) (cov : S * S.transpose = (2 : ℝ) • R)
    {H : Space d → ℝ} {K : ℝ≥0} (reg : ContDiff ℝ 1 H) (lip : LipschitzWith K (gradient H))
    {Z : ℝ} (hz : 0 < Z) (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x)))
    (ξ : Ω → Space d) (init : Measurable[fil 0] ξ) (law : P.map ξ = gibbs H Z)
    (W : ℝ≥0 → Ω → Space d) (ad : Adapted fil W) (cw : ∀ ω, Continuous (fun t => W t ω))
    (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i : Fin d, IsFilteredPreBrownian (fun s ω => W s ω i) fil P)
    (pair : ∀ i j : Fin d, i ≠ j →
      IndependentPair fil (fun t ω => W t ω i) (fun t ω => W t ω j) P) :
    ∃ X : Ω → C(ℝ, Space d), Adapted fil (fun t ω => X ω (t : ℝ)) ∧
      (∀ ω, X ω 0 = ξ ω) ∧ (∀ ω (t : ℝ≥0), X ω t =
        (ξ ω + ∫ s in 0..(t : ℝ), matrixDrift J R H (X ω s)) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) S (W t ω)) ∧
      ∀ T : ℝ, WeakForward (langevinGenerator J R H) T
        (fun t => P.map (fun ω => X ω t)) := by
  obtain ⟨X, ax, atZero, eq, joint, moments, tests⟩ := exists_gibbs_started_compensation fil
    (Matrix.toEuclideanCLM (𝕜 := ℝ) J) (Matrix.toEuclideanCLM (𝕜 := ℝ) R) S
    reg.continuous lip hz moment ξ init law W ad cw w₀ bm pair
  simp only [← map_sub] at eq tests
  refine ⟨X, ax, atZero, eq, ?_⟩
  exact weak_forward_of_coordinate_compensation fil J R S cov reg lip ξ init X ax joint moments tests

/-- The factor S applied to a continuous Brownian driver, extended constantly before zero. -/
def factoredDriver (S : Matrix (Fin d) (Fin d) ℝ) (W : ℝ≥0 → Ω → Space d)
    (cw : ∀ ω, Continuous (fun t => W t ω)) (ω : Ω) : C(ℝ, Space d) :=
  ⟨fun s => Matrix.toEuclideanCLM (𝕜 := ℝ) S (W s.toNNReal ω),
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.comp ((cw ω).comp continuous_real_toNNReal)⟩

theorem factoredDriver_adapted (fil : Filtration ℝ≥0 m) (S : Matrix (Fin d) (Fin d) ℝ)
    (W : ℝ≥0 → Ω → Space d) (ad : Adapted fil W) (cw : ∀ ω, Continuous (fun t => W t ω)) :
    Adapted fil (fun t ω => factoredDriver S W cw ω (t : ℝ)) := by
  intro t
  simpa [factoredDriver, Function.comp_def] using
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.measurable.comp (ad t)

/-- Weak forward equation for the actual transition path from each deterministic point. -/
theorem drivenPath_weak_forward (fil : Filtration ℝ≥0 m)
    (J R S : Matrix (Fin d) (Fin d) ℝ) (cov : S * S.transpose = (2 : ℝ) • R)
    {H : Space d → ℝ} {K B : ℝ≥0} (reg : ContDiff ℝ 1 H) (lip : LipschitzWith K (gradient H))
    (hb : LipschitzWith B (matrixDrift J R H))
    (W : ℝ≥0 → Ω → Space d) (ad : Adapted fil W) (cw : ∀ ω, Continuous (fun t => W t ω))
    (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i : Fin d, IsFilteredPreBrownian (fun s ω => W s ω i) fil P)
    (pair : ∀ i j : Fin d, i ≠ j →
      IndependentPair fil (fun t ω => W t ω i) (fun t ω => W t ω j) P)
    (x : Space d) (T : ℝ) :
    WeakForward (langevinGenerator J R H) T
      (fun t => P.map (fun ω => drivenPath hb (factoredDriver S W cw ω) x t)) := by
  let z := factoredDriver S W cw
  let X (ω : Ω) : C(ℝ, Space d) := ⟨drivenPath hb (z ω) x, (drivenPath_spec hb (z ω) x).1⟩
  have az := factoredDriver_adapted fil S W ad cw
  have ax : Adapted fil (fun t ω => X ω (t : ℝ)) := driven_adapted hb z az x
  have eq (ω : Ω) (t : ℝ≥0) : X ω t =
      (x + ∫ s in 0..(t : ℝ), matrixDrift J R H (X ω s)) + Matrix.toEuclideanCLM (𝕜 := ℝ) S (W t ω) := by
    have e := (drivenPath_spec hb (z ω) x).2 t t.coe_nonneg
    simpa [X, z, factoredDriver, w₀, add_comm, add_left_comm, add_assoc] using e
  have tests := coordinate_compensation_of_dynamics fil hb.continuous S (fun _ => x) measurable_const
    W cw w₀ bm pair X ax eq
  have eq' := eq
  simp only [matrixDrift, map_sub] at eq'
  obtain ⟨joint, moments⟩ := langevin_process_bounds fil (Matrix.toEuclideanCLM (𝕜 := ℝ) J)
    (Matrix.toEuclideanCLM (𝕜 := ℝ) R) (Matrix.toEuclideanCLM (𝕜 := ℝ) S) lip
    (fun _ => x) (memLp_const x) W ad cw (fun i => (bm i).toIsPreBrownianReal) X ax eq'
  exact weak_forward_of_coordinate_compensation fil J R S cov reg lip (fun _ => x) measurable_const
    X ax joint moments tests T

section BrownianDerivative
variable (fil : Filtration ℝ≥0 m)
    (J R S : Matrix (Fin d) (Fin d) ℝ) (cov : S * S.transpose = (2 : ℝ) • R)
    {H : Space d → ℝ} {K B : ℝ≥0} (reg : ContDiff ℝ 1 H) (lip : LipschitzWith K (gradient H))
    (hb : LipschitzWith B (matrixDrift J R H))
    (W : ℝ≥0 → Ω → Space d) (ad : Adapted fil W) (cw : ∀ ω, Continuous (fun t => W t ω))
    (w₀ : ∀ ω, W 0 ω = 0)
    (bm : ∀ i : Fin d, IsFilteredPreBrownian (fun s ω => W s ω i) fil P)
    (pair : ∀ i j : Fin d, i ≠ j →
      IndependentPair fil (fun t ω => W t ω i) (fun t ω => W t ω j) P)
    {f : Space d → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f)
    {t T : ℝ} (ht : t ∈ Set.Icc 0 T)

include cov lip w₀ bm pair ht in
/-- Dynkin's time derivative in the uniform norm on any compact family of starting points. -/
theorem brownian_compactTransition_derivative {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (a : C(D, Space d)) :
    let az := factoredDriver_adapted fil S W ad cw
    let cg := generator_test J R reg hf hc
    HasDerivWithinAt (compactTransition hb P (factoredDriver S W cw) az a hf.continuous hc)
      (compactTransition hb P (factoredDriver S W cw) az a cg.1 cg.2 t) (Set.Icc 0 T) t := by
  have cg := generator_test J R reg hf hc
  exact compactTransition_derivative hb P (factoredDriver S W cw) (factoredDriver_adapted fil S W ad cw) a
    (fun y => drivenPath_weak_forward fil J R S cov reg lip hb W ad cw w₀ bm pair (a y) T)
    hf hc cg.1 cg.2 ht

include cov reg lip ad w₀ bm pair hf hc ht in
/-- Scalar transition derivative from a specified initial state, including the endpoints. -/
theorem expectedTest_brownian_derivative (x : Space d) :
    let z := factoredDriver S W cw
    HasDerivWithinAt (fun s : ℝ => expectedTest P hb z f s.toNNReal x)
      (expectedTest P hb z (langevinGenerator J R H f) t.toNNReal x) (Set.Icc 0 T) t := by
  exact (ContinuousMap.evalCLM ℝ ()).hasFDerivAt.comp_hasDerivWithinAt t
    (brownian_compactTransition_derivative fil J R S cov reg lip hb W ad cw w₀ bm pair hf hc ht
      (ContinuousMap.const Unit x))

include cov lip w₀ bm pair ht in
/-- Derivative of the backward candidate on a compact family, in the time variable s. -/
theorem brownian_backward_compact_derivative {D : Type*} [TopologicalSpace D] [CompactSpace D]
    (a : C(D, Space d)) :
    let az := factoredDriver_adapted fil S W ad cw
    let cg := generator_test J R reg hf hc
    let U := compactTransition hb P (factoredDriver S W cw) az a hf.continuous hc
    let V := compactTransition hb P (factoredDriver S W cw) az a cg.1 cg.2
    HasDerivWithinAt (fun s => U (T-s)) (-(V (T-t))) (Set.Icc 0 T) t := by
  have maps : Set.MapsTo (T - ·) (Set.Icc 0 T) (Set.Icc 0 T) :=
    fun s hs => ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
  have rev : HasDerivWithinAt (fun s : ℝ => T-s) (-1) (Set.Icc 0 T) t := by
    simpa [Pi.sub_def, id_def] using ((hasDerivAt_const t T).sub (hasDerivAt_id t)).hasDerivWithinAt (s := Set.Icc 0 T)
  have der := brownian_compactTransition_derivative fil J R S cov reg lip hb W ad cw w₀ bm pair hf hc (maps ht) a
  simpa only [neg_smul, one_smul, Function.comp_def] using der.scomp t rev maps

include cov reg lip ad w₀ bm pair in
/-- Gibbs invariance at every fixed horizon under the joint future-increment
independence and stationarity assumptions on the factored driver. -/
theorem gibbs_invariant_of_joint_increments (skew : J.transpose = -J)
    {Z : ℝ} (hz : 0 < Z) (mass : ∫ x, Real.exp (-H x) = Z)
    (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x))) (τ : ℝ≥0)
    (indep : ∀ (h : ℝ≥0) (x : Space d), IndepFun
      (fun ω => drivenPath hb (factoredDriver S W cw ω) x h)
      (fun ω => incrementPath h (factoredDriver S W cw ω)) P)
    (stationary : ∀ h : ℝ≥0, P.map (fun ω => incrementPath h (factoredDriver S W cw ω)) =
      P.map (factoredDriver S W cw))
    {ρ : ℝ → Measure (Space d)} (forward : WeakForward (langevinGenerator J R H) τ ρ)
    (initial : ρ 0 = gibbs H Z) : ρ τ = gibbs H Z := by
  let z := factoredDriver S W cw
  have az := factoredDriver_adapted fil S W ad cw
  have mz : Measurable z := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro s
    exact (Matrix.toEuclideanCLM (𝕜 := ℝ) S).continuous.measurable.comp (ad.measurable (i := s.toNNReal))
  apply gibbs_invariant_of_backward_approximation J R skew reg hz mass moment τ.coe_nonneg forward initial
  apply backward_approximation_of_transitions P hb z az J R reg lip
    (fun T x => drivenPath_weak_forward fil J R S cov reg lip hb W ad cw w₀ bm pair x T)
  intro f hf hc q _ h
  obtain ⟨M, bound⟩ := hc.exists_bound_of_continuous hf.continuous
  funext x
  rw [add_comm q h]
  exact expectedTest_compose P hb z mz h q x (indep h x) (stationary h) hf.continuous bound

include cov reg lip ad w₀ bm pair in
/-- The adapted Gibbs-started solution has the Gibbs law at every nonnegative time
when the driver's future increments are stationary and independent of the past filtration. -/
theorem exists_gibbs_invariant_langevin (skew : J.transpose = -J)
    {Z : ℝ} (hz : 0 < Z) (mass : ∫ x, Real.exp (-H x) = Z)
    (moment : Integrable (fun x => ‖x‖^2 * Real.exp (-H x)))
    (ξ : Ω → Space d) (init : Measurable[fil 0] ξ) (law : P.map ξ = gibbs H Z)
    (future : ∀ h : ℝ≥0, Indep (fil h)
      (MeasurableSpace.comap (fun ω => incrementPath h (factoredDriver S W cw ω)) inferInstance) P)
    (stationary : ∀ h : ℝ≥0, P.map (fun ω => incrementPath h (factoredDriver S W cw ω)) =
      P.map (factoredDriver S W cw)) :
    ∃ X : Ω → C(ℝ, Space d), Adapted fil (fun t ω => X ω (t : ℝ)) ∧
      (∀ ω, X ω 0 = ξ ω) ∧ (∀ ω (t : ℝ≥0), X ω t =
        (ξ ω + ∫ s in 0..(t : ℝ), matrixDrift J R H (X ω s)) +
          Matrix.toEuclideanCLM (𝕜 := ℝ) S (W t ω)) ∧
      ∀ t : ℝ≥0, P.map (fun ω => X ω (t : ℝ)) = gibbs H Z := by
  obtain ⟨X, ax, start, dynamics, forward⟩ := exists_gibbs_started_weak_forward fil J R S cov
    reg lip hz moment ξ init law W ad cw w₀ bm pair
  refine ⟨X, ax, start, dynamics, fun t => ?_⟩
  let hb := (Matrix.toEuclideanCLM (𝕜 := ℝ) (J-R)).lipschitzWith.comp lip
  have az := factoredDriver_adapted fil S W ad cw
  apply gibbs_invariant_of_joint_increments fil J R S cov reg lip hb W ad cw w₀ bm pair skew hz mass moment t
    _ stationary (forward _) (by simpa only [start] using law)
  intro h x
  apply (IndepFun_iff _ _ _).mpr
  intro u v hu hv
  exact (Indep_iff _ _ _).mp (future h) u v ((driven_adapted hb _ az x h).comap_le u hu) hv

end BrownianDerivative
end TST.Langevin
