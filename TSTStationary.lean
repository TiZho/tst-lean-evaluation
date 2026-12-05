module

public import TSTFinite
public import TST.LangevinMoments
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
  intro f hf cf s t hst
  let p (i : Fin d) : Space d →L[ℝ] ℝ := PiLp.proj _ _ i
  have cb : Continuous b := (J-R).continuous.comp lip.continuous
  apply FiniteIto.additive_compact_compensation (T := t) (fun j u ω => W u ω j) bm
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

end TST.Langevin
