module

public import TST.GaussianFlow
public import TST.StockAccounting
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section
noncomputable section
namespace TST.InverseObservation
open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

local notation "E₁" => EuclideanSpace ℝ (Fin 1)
local notation "M₁" => Matrix (Fin 1) (Fin 1) ℝ
local notation "E₂" => EuclideanSpace ℝ (Fin 2)
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℝ

private theorem scalar_drift (v k : ℝ) (hv : 0 < v) :
    ((0 : M₁) - k • (v • (1 : M₁))) * (v • (1 : M₁))⁻¹ = (-k) • (1 : M₁) := by
  have pos : (v • (1 : M₁)).PosDef := PosDef.one.smul hv
  rw [zero_sub, neg_mul, smul_mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp pos.isUnit),
    neg_smul]

/-- 13.2. La même variance v est stationnaire pour chaque taux de relaxation positif. -/
theorem scalar_stationary (μ : E₁) {v k : ℝ} (hv : 0 < v) (hk : 0 < k) :
    let C := v • (1 : M₁)
    ∀ h ≥ 0, GaussianFlow.evolve μ C ((-k) • (1 : M₁)) h (multivariateGaussian μ C) =
      multivariateGaussian μ C := by
  intro C
  have pos : C.PosDef := PosDef.one.smul hv
  have inv := (GaussianFlow.invariant_iff μ C 0 (k • C) pos (pos.smul hk) (by simp)
    (multivariateGaussian μ C)).2 rfl
  simpa only [C,scalar_drift v k hv] using inv

private theorem scalar_flow (k h : ℝ) :
    (GaussianFlow.dual ((-k) • (1 : M₁)) h).adjoint =
      Real.exp (-k*h) • (1 : E₁ →L[ℝ] E₁) := by
  let L := E₁ →L[ℝ] E₁
  have eq := NormedSpace.algebraMap_exp_comm_of_mem_ball (𝔸 := L) (-k*h)
    (by rw [NormedSpace.expSeries_radius_eq_top]; exact edist_lt_top _ _)
  rw [← Real.exp_eq_exp_ℝ] at eq
  have dual : GaussianFlow.dual ((-k) • (1 : M₁)) h =
      Real.exp (-k*h) • (1 : L) := by
    simpa [GaussianFlow.dual, Algebra.algebraMap_eq_smul_one,smul_smul,mul_comm h] using eq.symm
  rw [dual]
  simp [← ContinuousLinearMap.star_eq_adjoint]

/-- 13.2. Loi jointe sur un pas : l'état stationnaire et l'innovation sont tirés
indépendamment comme dans la convolution définissant la transition du lot 11c. -/
theorem scalar_lag (μ : E₁) {v k h : ℝ} (hv : 0 < v) (hk : 0 < k) (hh : 0 ≤ h) :
    let C := v • (1 : M₁)
    let A := (-k) • (1 : M₁)
    let B := (GaussianFlow.dual A h).adjoint
    let P := multivariateGaussian μ C
    let Q := multivariateGaussian (μ - B μ) (GaussianFlow.innovation C A h)
    (P.prod Q).map (fun p : E₁ × E₁ => B p.1 + p.2) = P ∧
    covariance (fun p : E₁ × E₁ => (B p.1 + p.2) 0) (fun p => p.1 0) (P.prod Q) =
      v * Real.exp (-k*h) := by
  intro C A B P Q
  constructor
  · have maps := Measure.map_prod_map P Q B.continuous.measurable measurable_id
    rw [Measure.map_id] at maps
    have same := scalar_stationary μ hv hk h hh
    change ((P.map B).prod Q).map (fun z : E₁ × E₁ => z.1 + z.2) = P at same
    rw [maps, Measure.map_map (by fun_prop) (B.continuous.measurable.prodMap measurable_id)] at same
    exact same
  have pos : C.PosDef := PosDef.one.smul hv
  have lyap := GaussianDynamics.lyapunov C 0 (k • C) pos (by simp)
    (by simp [C])
  rw [scalar_drift v k hv] at lyap
  have innov := GaussianFlow.innovation_psd A C (k • C) pos (pos.smul hk) lyap hh
  let coord := fun x : E₁ => x 0
  have p := measurePreserving_eval_multivariateGaussian (μ := μ) (i := (0 : Fin 1)) pos.posSemidef
  have q := measurePreserving_eval_multivariateGaussian (μ := μ-B μ) (i := (0 : Fin 1)) innov
  have hp : MemLp coord 2 P := (memLp_id_gaussianReal 2).comp_measurePreserving p
  have hq : MemLp coord 2 Q := (memLp_id_gaussianReal 2).comp_measurePreserving q
  let X := fun z : E₁ × E₁ => coord z.1
  let Z := fun z : E₁ × E₁ => coord z.2
  have hX : MemLp X 2 (P.prod Q) := hp.comp_fst Q
  have orth : covariance Z X (P.prod Q) = 0 := (covariance_comm ..).trans (covariance_fst_snd_prod hp hq)
  have law := p.comp (measurePreserving_fst (μ := P) (ν := Q))
  have varX : variance X (P.prod Q) = v := by
    have e := variance_id_map (μ := P.prod Q) law.measurable.aemeasurable
    rw [law.map_eq,variance_id_gaussianReal] at e
    simpa [X,coord,Function.comp_def,C,Real.toNNReal_of_nonneg hv.le] using e.symm
  have next : (fun z : E₁ × E₁ => (B z.1 + z.2) 0) = (Real.exp (-k*h) • X) + Z := by
    funext z
    dsimp only [B,A]
    rw [scalar_flow]
    rfl
  rw [next,covariance_add_left (hX.const_smul _) (hq.comp_snd P) hX,covariance_smul_left,
    orth,add_zero,covariance_self hX.aemeasurable,varX,mul_comm]

/-- À tout retard strictement positif, deux taux distincts ont des covariances distinctes. -/
theorem lag_injective {v h : ℝ} (hv : 0 < v) (hh : 0 < h) :
    Function.Injective (fun k : ℝ => v * Real.exp (-k*h)) := by
  intro k l he
  have eq := Real.exp_injective (mul_left_cancel₀ hv.ne' he)
  exact neg_injective (mul_right_cancel₀ hh.ne' eq)

def circulation (ω : ℝ) : M₂ := !![0, -ω; ω, 0]

theorem rotating_stationary (μ : E₂) {r : ℝ} (hr : 0 < r) (ω : ℝ) :
    ∀ h ≥ 0, GaussianFlow.evolve μ 1 (circulation ω - r • (1 : M₂)) h
      (multivariateGaussian μ 1) = multivariateGaussian μ 1 := by
  have skew : (circulation ω)ᵀ = -circulation ω := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [circulation]
  simpa using (GaussianFlow.invariant_iff μ 1 (circulation ω) (r • (1 : M₂)) PosDef.one
    (PosDef.one.smul hr) skew (multivariateGaussian μ 1)).2 rfl

/-- Spectre complexe de la dérive réelle, y compris au taux de rotation nul. -/
theorem rotating_spectrum (r ω : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((circulation ω - r • (1 : M₂)).map Complex.ofReal) ↔
      z = -r + ω * Complex.I ∨ z = -r - ω * Complex.I := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.charpoly_fin_two]
  simp [circulation,trace,Fin.sum_univ_two,det_fin_two]
  have factor : (z - (-r + ω * Complex.I)) * (z - (-r - ω * Complex.I)) =
      z^2 - (-r + -r)*z + ((-r)*(-r) - (-ω)*ω) := by
    linear_combination -(ω:ℂ)^2 * Complex.I_sq
  rw [← sub_eq_zero (a := z) (b := -r + ω * Complex.I),
    ← sub_eq_zero (a := z) (b := -r - ω * Complex.I), ← mul_eq_zero, factor]
  ring_nf

/-- 13.3. Ajouter le même transit positif conserve le bilan. L'égalité des deux
ratios finis caractérise exactement le bilan nul. -/
theorem gross_flows (w : Balance.Window) {c : ℝ} (hc : 0 < c) (hr : 0 < w.resolved) :
    (StockAccounting.transit w c hc.le).delta = w.delta ∧
    ((StockAccounting.transit w c hc.le).ratio = w.ratio ↔ w.delta = 0) := by
  have h := StockAccounting.transit_ratio w hc.le (add_pos hr hc)
  refine ⟨h.1, ?_⟩
  rw [h.2.1, Balance.finite_ratio w hr, Balance.Ratio.finite.injEq, w.balance,
    sub_eq_zero, div_eq_div_iff (add_pos hr hc).ne' hr.ne']
  constructor
  · intro eq
    have : c * (w.input - w.resolved) = 0 := by nlinarith only [eq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc.ne')
  · intro eq
    rw [eq, mul_comm]

/-- 13.3. Sur la trajectoire observée, tous les seuils supérieurs à la borne
suivent la même dynamique ordinaire, quel que soit le comportement après rupture. -/
theorem unseen_thresholds {T X V : Type*} (x : T → X) (record : T → V) (load : X → ℝ)
    (normal rupture : T → X → V) (bound : ℝ)
    (below : ∀ t, load (x t) ≤ bound) (path : ∀ t, record t = normal t (x t)) :
    ∀ θ > bound, ∀ t, record t =
      (if θ ≤ load (x t) then rupture t (x t) else normal t (x t)) := by
  intro θ hθ t
  simpa only [ite_eq_right (not_le.mpr ((below t).trans_lt hθ))] using path t

end TST.InverseObservation
