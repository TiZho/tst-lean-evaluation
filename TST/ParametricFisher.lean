module

public import TST.Experiment
public import TST.Generator
public import TST.LangevinCompensation

@[expose] public section
noncomputable section
namespace TST.ParametricFisher
open GaussianModel Langevin Filter Set Asymptotics Finset Matrix
open scoped Topology RealInnerProductSpace

variable {d : ℕ} {I : Type*} [Fintype I]

/-- On the open parameter set, every outcome has positive mass.
No regularity or normalization is required outside this set. -/
structure Regular (p : Space d → I → ℝ) (U : Set (Space d)) : Prop where
  isOpen : IsOpen U
  pos : ∀ x ∈ U, ∀ i, 0 < p x i
  mass : ∀ x ∈ U, ∑ i, p x i = 1
  smooth : ∀ i, ContDiffOn ℝ 3 (fun x => p x i) U

def logMass (p : Space d → I → ℝ) (i : I) (x : Space d) := Real.log (p x i)

/-- The score as a covector, evaluated on parameter increments. -/
def score (p : Space d → I → ℝ) (x : Space d) (i : I) :=
  fderiv ℝ (logMass p i) x

def hessian (p : Space d → I → ℝ) (x : Space d) (i : I) :=
  fderiv ℝ (fderiv ℝ (logMass p i)) x

def metric (p : Space d → I → ℝ) (x u v : Space d) :=
  ∑ i, p x i * (score p x i u * score p x i v)

def fisher (p : Space d → I → ℝ) (x : Space d) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => metric p x (coord j) (coord k)

variable {p : Space d → I → ℝ} {U : Set (Space d)} {x : Space d}

private theorem diff (r : Regular p U) (hx : x ∈ U) (i : I) :
    DifferentiableAt ℝ (fun y => p y i) x :=
  ((r.smooth i).contDiffAt (r.isOpen.mem_nhds hx)).differentiableAt (by decide)

theorem log_smooth (r : Regular p U) (hx : x ∈ U) (i : I) :
    ContDiffAt ℝ 3 (logMass p i) x :=
  ((r.smooth i).contDiffAt (r.isOpen.mem_nhds hx)).log (r.pos x hx i).ne'

theorem score_eq (r : Regular p U) (hx : x ∈ U) (i : I) (v : Space d) :
    p x i * score p x i v = fderiv ℝ (fun y => p y i) x v := by
  unfold score logMass
  rw [fderiv.log (diff r hx i) (r.pos x hx i).ne']
  simp only [smul_apply, smul_eq_mul]
  field_simp [(r.pos x hx i).ne']

/-- First derivative of total mass. -/
theorem centered (r : Regular p U) (hx : x ∈ U) (v : Space d) :
    ∑ i, p x i * score p x i v = 0 := by
  have mass : (fun y => ∑ i, p y i) =ᶠ[𝓝 x] fun _ => 1 :=
    Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ U from r.isOpen.mem_nhds hx) r.mass
  have eq := mass.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum (u := univ) (fun i _ => diff r hx i)] at eq
  simp only [score_eq r hx, ← sum_apply, eq, fderiv_fun_const, Pi.zero_apply, zero_apply]

/-- Differentiating the centered score gives the information identity
in arbitrary directions, including distinct directions. -/
theorem negative_hessian (r : Regular p U) (hx : x ∈ U) (u v : Space d) :
    metric p x u v = -(∑ i, p x i * hessian p x i u v) := by
  let A (i : I) (y : Space d) := p y i * score p y i v
  have zero : (fun y => ∑ i, A i y) =ᶠ[𝓝 x] fun _ => 0 :=
    Eventually.mono (show ∀ᶠ y in 𝓝 x, y ∈ U from r.isOpen.mem_nhds hx) (fun _ hy => centered r hy v)
  have ds (i : I) : DifferentiableAt ℝ (fderiv ℝ (logMass p i)) x :=
    ((log_smooth r hx i).fderiv_right
      (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiableAt (by decide)
  have da (i : I) := (diff r hx i).hasFDerivAt.mul
    ((ds i).hasFDerivAt.clm_apply (hasFDerivAt_const v x (𝕜 := ℝ)))
  have term (i : I) : fderiv ℝ (A i) x u =
      p x i * hessian p x i u v + p x i * (score p x i u * score p x i v) := by
    have e := (da i).fderiv
    change fderiv ℝ (A i) x = _ at e
    rw [e]
    simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_zero,
      zero_add, ContinuousLinearMap.flip_apply, ← score_eq r hx, hessian, score]
    ring
  have eq := zero.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_fun_sum (u := univ) (A := A) (fun i _ => (da i).differentiableAt)] at eq
  have ev := DFunLike.congr_fun eq u
  simp only [sum_apply, term, sum_add_distrib, fderiv_fun_const, Pi.zero_apply, zero_apply] at ev
  unfold metric
  linarith

theorem metric_symm (p : Space d → I → ℝ) (x u v : Space d) :
    metric p x u v = metric p x v u := by
  exact sum_congr rfl fun _ _ => congrArg (_ * ·) (mul_comm _ _)

private theorem expand_metric (p : Space d → I → ℝ) (x u v : Space d) :
    metric p x u v = ∑ j, v j * metric p x u (coord j) := by
  simp only [metric, mul_sum]
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [expand_linear (score p x i) v]
  simp only [smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem matrix_form (p : Space d → I → ℝ) (x u v : Space d) :
    u.ofLp ⬝ᵥ (fisher p x *ᵥ v.ofLp) = metric p x u v := by
  rw [metric_symm p x u v, expand_metric p x v u]
  unfold dotProduct
  refine sum_congr rfl fun i _ => congrArg (u i * ·) ?_
  rw [metric_symm p x v, expand_metric p x (coord i) v]
  unfold mulVec dotProduct
  exact sum_congr rfl fun j _ => mul_comm (fisher p x i j) (v j)

theorem posSemidef (r : Regular p U) (hx : x ∈ U) : (fisher p x).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    simp only [conjTranspose_apply, star_trivial]
    exact metric_symm p x _ _
  · intro v
    rw [star_trivial]
    let w : Space d := WithLp.toLp 2 v
    rw [show v ⬝ᵥ (fisher p x *ᵥ v) = metric p x w w from matrix_form p x w w]
    exact sum_nonneg fun i _ => mul_nonneg (r.pos x hx i).le (mul_self_nonneg _)

/-- The null directions are exactly those invisible to every mass at first order. -/
theorem kernel (r : Regular p U) (hx : x ∈ U) (v : Space d) :
    fisher p x *ᵥ v.ofLp = 0 ↔ ∀ i, fderiv ℝ (fun y => p y i) x v = 0 := by
  rw [← (posSemidef r hx).dotProduct_mulVec_zero_iff, star_trivial, matrix_form, metric,
    sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (r.pos x hx i).le (mul_self_nonneg _))]
  simp only [Finset.mem_univ, forall_const, ← score_eq r hx, mul_eq_zero, or_self]

/-- Local second-order Taylor expansion with cubic remainder. The bound
holds uniformly in the direction of the increment. -/
theorem cubic_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {a : E} (hf : ContDiffAt ℝ 3 f a) :
    (fun v => f (a + v) - f a - fderiv ℝ f a v -
      fderiv ℝ (fderiv ℝ f) a v v / 2) =O[𝓝 0] (fun v => ‖v‖^3) := by
  let D := fderiv ℝ f
  let H := fderiv ℝ D
  have smooth {y : E} (hy : ContDiffAt ℝ 3 f y) : ContDiffAt ℝ 2 D y :=
    hy.fderiv_right (by norm_num)
  have dh : DifferentiableAt ℝ H a :=
    ((smooth hf).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt
      (by decide)
  have growth := DifferentiableAt.isBigO_sub (𝕜 := ℝ) (f := H) (x₀ := a) dh
  obtain ⟨C, hC, bound⟩ := growth.exists_pos
  obtain ⟨δ, hδ, near⟩ := Metric.eventually_nhds_iff.mp
    ((hf.eventually (by decide)).and bound.bound)
  apply IsBigO.of_bound C
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ, hδ, fun v hv => ?_⟩
  rw [dist_zero_right] at hv
  let path (t : ℝ) := a + t • v
  have dp (t : ℝ) : HasDerivAt path v t := by
    simpa [path] using ((hasDerivAt_id t).smul_const v).const_add a
  have close (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖path t - a‖ ≤ ‖v‖ := by
    rw [show path t - a = t • v by simp [path], norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have local_bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    near (y := path t) (by rw [dist_eq_norm]; exact (close t ht).trans_lt hv)
  have est := Generator.chord (fun t => f (path t)) (fun t => D (path t) v)
    (fun t => H (path t) v v) (C * ‖v‖^3)
    (fun t ht => ((local_bound t ht).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      t (dp t)) (by
        intro t ht
        have d := ((smooth (local_bound t ht).1).differentiableAt (by decide)).hasFDerivAt
        simpa [H] using (d.comp_hasDerivAt t (dp t)).clm_apply (hasDerivAt_const t v))
    (by
      intro t ht
      rw [show path 0 = a by simp [path]]
      let B := H (path t) - H a
      have bn : ‖B‖ ≤ C * ‖v‖ :=
        (local_bound t ht).2.trans (mul_le_mul_of_nonneg_left (close t ht) hC.le)
      change ‖B v v‖ ≤ _
      calc
        ‖B v v‖ ≤ ‖B v‖ * ‖v‖ := (B v).le_opNorm _
        _ ≤ ‖B‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
        _ ≤ C * ‖v‖ * ‖v‖ * ‖v‖ := by gcongr
        _ = _ := by ring)
  simpa [path, H, D, Real.norm_eq_abs] using est

theorem centered_gradient (r : Regular p U) (hx : x ∈ U) :
    ∑ i, p x i • gradient (logMass p i) x = 0 := by
  apply ext_inner_right ℝ
  intro v
  simp only [sum_inner, real_inner_smul_left, inner_gradient_left, inner_zero_left]
  exact centered r hx v

theorem fisher_entry (p : Space d → I → ℝ) (x : Space d) (j k : Fin d) :
    fisher p x j k =
      ∑ i, p x i * (gradient (logMass p i) x j * gradient (logMass p i) x k) := by
  simp only [gradient_coordinate]
  rfl

theorem hessian_entry (r : Regular p U) (hx : x ∈ U) (j k : Fin d) :
    fisher p x j k = -(∑ i, p x i * hessian p x i (coord j) (coord k)) :=
  negative_hessian r hx _ _

/-- Theorem 23.1. The first law is held fixed and the second is perturbed.
The remainder estimate is for arbitrary small parameter vectors. -/
theorem kl_expansion (r : Regular p U) (hx : x ∈ U) :
    (fun v : Space d => Experiment.klSum (p x) (p (x + v)) -
      (v.ofLp ⬝ᵥ (fisher p x *ᵥ v.ofLp)) / 2) =O[𝓝 0] (fun v => ‖v‖^3) := by
  let R (i : I) (v : Space d) := -p x i * (logMass p i (x+v) - logMass p i x -
    score p x i v - hessian p x i v v / 2)
  have est (i : I) : R i =O[𝓝 0] (fun v => ‖v‖^3) :=
    (cubic_remainder (log_smooth r hx i)).const_mul_left (-p x i)
  have all := IsBigO.fun_sum (s := Finset.univ) (A := R) (fun i _ => est i)
  apply all.congr' _ EventuallyEq.rfl
  have shift : Tendsto (fun v : Space d => x + v) (𝓝 0) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (tendsto_id (x := 𝓝 (0 : Space d)))
  filter_upwards [shift.eventually (r.isOpen.mem_nhds hx : ∀ᶠ y in 𝓝 x, y ∈ U)] with v hv
  rw [matrix_form, negative_hessian r hx, Experiment.klSum]
  calc
    ∑ i, R i v = ∑ i, (p x i * Real.log (p x i / p (x+v) i) + p x i * score p x i v +
        p x i * hessian p x i v v / 2) := by
      refine sum_congr rfl fun i _ => ?_
      rw [Real.log_div (r.pos x hx i).ne' (r.pos _ hv i).ne']
      unfold R logMass
      ring
    _ = _ := by rw [sum_add_distrib, sum_add_distrib, centered r hx, ← sum_div]; ring

end TST.ParametricFisher
