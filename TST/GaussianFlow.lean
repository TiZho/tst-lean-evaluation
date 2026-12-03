module

public import TST.GaussianDynamics
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section
noncomputable section
namespace TST.GaussianFlow
open Matrix MeasureTheory ProbabilityTheory Filter NormedSpace
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "E" => EuclideanSpace ℝ ι
local notation "M" => Matrix ι ι ℝ
local notation "op" => Matrix.toEuclideanCLM (𝕜 := ℝ) (n := ι)

def quad (C : M) (u : E) := ⟪u,op C u⟫
def dual (A : M) (t : ℝ) := exp (t • op Aᵀ)
private theorem dual_zero (A : M) : dual A 0 = 1 :=
  (congrArg exp (zero_smul ℝ (op Aᵀ))).trans NormedSpace.exp_zero

def innovation (C A : M) (t : ℝ) : M :=
  let U := (op).symm (dual A t)
  C - Uᵀ*C*U

private theorem trans (B : M) : op Bᵀ = (op B).adjoint := by
  simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial,ContinuousLinearMap.star_eq_adjoint] using map_star (op) B

private theorem sandwich (C B : M) (u : E) :
    quad (Bᵀ*C*B) u = quad C (op B u) := by
  simp only [quad,map_mul,mul_apply_eq_comp,trans,
    ContinuousLinearMap.adjoint_inner_right]

theorem innovation_quad (C A : M) (t : ℝ) (u : E) :
    quad (innovation C A t) u = quad C u - quad C (dual A t u) := by
  unfold innovation
  rw [show ∀ X Y : M, quad (X-Y) u = quad X u - quad Y u by
    intro X Y; simp [quad,inner_sub_right],sandwich,(op).apply_symm_apply]

private theorem quad_mono {C R : M} (h : C ≤ R) (u : E) : quad C u ≤ quad R u := by
  have p := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (WithLp.ofLp u)
  simpa [quad,inner_toEuclideanCLM,sub_mulVec,dotProduct_sub] using p

private theorem quad_scalar (r : ℝ) (u : E) :
    quad (algebraMap ℝ M r) u = r * ‖u‖^2 := by
  simp [quad,Algebra.algebraMap_eq_smul_one,real_inner_smul_right]

private theorem minorant [Nonempty ι] {R : M} (hR : R.PosDef) :
    ∃ c > 0, ∀ u : E, c * ‖u‖^2 ≤ quad R u := by
  obtain ⟨c,hc,hle⟩ := (CFC.exists_pos_algebraMap_le_iff R hR.isHermitian).2
    (fun _ hx => hR.isStrictlyPositive.spectrum_pos hx)
  exact ⟨c,hc, fun u => quad_scalar c u ▸ quad_mono hle u⟩

private theorem evolution (A C R : M) (lyap : A*C+C*Aᵀ+(R+R) = 0) (u : E) (t : ℝ) :
    HasDerivAt (fun s => quad C (dual A s u)) (-2*quad R (dual A t u)) t := by
  let v := dual A t u
  have dv : HasDerivAt (fun s => dual A s u) (op Aᵀ v) t :=
    (hasDerivAt_exp_smul_const' (op Aᵀ) t).clm_apply (hasDerivAt_const t u)
      |>.congr_deriv (by simp [v,dual])
  have d := dv.inner ℝ ((op C).hasFDerivAt.comp_hasDerivAt t dv)
  apply d.congr_deriv
  rw [add_comm]
  change ⟪op Aᵀ v,op C v⟫ + ⟪v,op C (op Aᵀ v)⟫ = _
  rw [trans,ContinuousLinearMap.adjoint_inner_left]
  have e := congrArg (fun B : M => quad B v) lyap
  simp only [quad,map_add,map_mul,map_zero,add_apply,
    mul_apply_eq_comp,zero_apply,inner_add_right,
    inner_zero_right] at e
  change _ = -2 * ⟪v,op R v⟫
  rw [← trans]
  linarith

theorem stability [Nonempty ι] (A C R : M) (hC : C.PosDef) (hR : R.PosDef)
    (lyap : A*C+C*Aᵀ+(R+R) = 0) (u : E) :
    (∀ t ≥ 0, quad C (dual A t u) ≤ quad C u) ∧
    Tendsto (fun t => dual A t u) atTop (𝓝 0) := by
  obtain ⟨c,hc,lower⟩ := minorant hC
  obtain ⟨r,hr,diss⟩ := minorant hR
  let k := r / (‖op C‖+1)
  have hk : 0 < k := div_pos hr (by positivity)
  have upper (v : E) : quad C v ≤ ‖op C‖ * ‖v‖^2 := by
    calc quad C v ≤ ‖v‖ * ‖op C v‖ := real_inner_le_norm _ _
         _ ≤ ‖v‖ * (‖op C‖ * ‖v‖) := mul_le_mul_of_nonneg_left ((op C).le_opNorm v) (norm_nonneg _)
         _ = _ := by ring
  have bound t (ht : 0 ≤ t) : quad C (dual A t u) ≤ Real.exp (-2*k*t) * quad C u := by
    have e := GaussianDynamics.decay (l := k) (h := fun s => quad C (dual A s u))
      (d := fun s => 2 * quad R (dual A s u)) ht
      (fun s _ => by simpa only [neg_mul] using evolution A C R lyap u s)
    rw [dual_zero A] at e
    simp only [one_apply_eq_self] at e
    apply e
    intro s _
    let v := dual A s u
    have up := upper v
    have hk' : k * (‖op C‖+1) = r := div_mul_cancel₀ _ (by positivity)
    have h := mul_le_mul_of_nonneg_left up hk.le
    have dr := diss v
    change 2*k*quad C v ≤ 2*quad R v
    nlinarith [mul_nonneg hk.le (sq_nonneg ‖v‖),congrArg (· * ‖v‖^2) hk']
  have nonneg (v : E) : 0 ≤ quad C v := (mul_nonneg hc.le (sq_nonneg _)).trans (lower v)
  constructor
  · intro t ht
    apply (bound t ht).trans
    exact mul_le_of_le_one_left (nonneg u) (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hk.le ht]))
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have ht : Tendsto (fun t : ℝ => Real.exp (-2*k*t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith : -2*k < 0))
    have endpt := ((ht.mul_const (quad C u)).div_const c).sqrt
    simp only [zero_mul,zero_div,Real.sqrt_zero] at endpt
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ endpt
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
    apply Real.le_sqrt_of_sq_le
    exact (le_div_iff₀ hc).mpr (by simpa only [mul_comm c] using (lower _).trans (bound t ht'))

theorem innovation_psd [Nonempty ι] (A C R : M) (hC : C.PosDef) (hR : R.PosDef)
    (lyap : A*C+C*Aᵀ+(R+R) = 0) {t : ℝ} (ht : 0 ≤ t) : (innovation C A t).PosSemidef := by
  let U := (op).symm (dual A t)
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · exact hC.isHermitian.sub (by simpa [U, conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul U hC.isHermitian)
  · intro x
    have e := (stability A C R hC hR lyap (WithLp.toLp 2 x)).1 t ht
    have pos := sub_nonneg.mpr e
    rw [← innovation_quad] at pos
    rw [quad,inner_toEuclideanCLM] at pos
    simpa using pos
/-- Variance directionnelle accumulée par le bruit transporté depuis le temps zéro. -/
theorem innovation_integral (A C R : M) (lyap : A*C+C*Aᵀ+(R+R) = 0) (t : ℝ) (u : E) :
    quad (innovation C A t) u = ∫ s in 0..t, 2 * quad R (dual A s u) := by
  let f := fun s => quad C u - quad C (dual A s u)
  have d s : HasDerivAt f (2*quad R (dual A s u)) s := by
    simpa [f] using (evolution A C R lyap u s).const_sub (quad C u)
  have cv : Continuous (fun s => 2 * quad R (dual A s u)) := by
    have hu : Continuous (fun s => dual A s u) := continuous_iff_continuousAt.mpr fun s =>
      ((hasDerivAt_exp_smul_const' (op Aᵀ) s).clm_apply (hasDerivAt_const s u)).continuousAt
    exact continuous_const.mul (hu.inner ((op R).continuous.comp hu))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => d s) (cv.intervalIntegrable 0 t)
  simpa [f,dual_zero,innovation_quad] using e.symm

/-- Le plus petit élément du spectre blanchi fournit le taux de dissipation. -/
theorem spectral_dissipation [Nonempty ι] (K R : M) (hK : K.PosDef) (hR : R.PosDef) :
    let S := CFC.sqrt K
    ∃ l > 0, IsLeast (spectrum ℝ (S*R*S)) l ∧
      ∀ x : ι → ℝ, l * (x ⬝ᵥ (K *ᵥ x)) ≤ (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) := by
  intro S
  have sq : S*S = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hs : Sᴴ = S := (CFC.sqrt_nonneg K).isSelfAdjoint
  have tr : Sᵀ = S := by simpa using hs
  have unit := (CFC.isUnit_sqrt_iff K hK.posSemidef.nonneg).mpr hK.isUnit
  have pos : (S*R*S).PosDef := by
    simpa only [hs] using hR.conjTranspose_mul_mul_same (B := S) (mulVec_injective_of_isUnit unit)
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ pos.isHermitian.eigenvalues Finset.univ_nonempty
  let l := pos.isHermitian.eigenvalues j
  have least : IsLeast (spectrum ℝ (S*R*S)) l := by
    rw [pos.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact ⟨⟨j,rfl⟩,fun _ ⟨i,hi⟩ => hi ▸ hj i (Finset.mem_univ _)⟩
  refine ⟨l,pos.eigenvalues_pos j,least,?_⟩
  intro x
  let u := WithLp.toLp 2 x
  have b := quad_mono ((algebraMap_le_iff_le_spectrum (R := ℝ) pos.isHermitian).2 least.2) (op S u)
  rw [quad_scalar,show S*R*S = Sᵀ*R*S by rw [tr],sandwich] at b
  have normsq : ‖op S u‖^2 = quad K u := by
    rw [← real_inner_self_eq_norm_sq,← sq]
    change ⟪op S u,op S u⟫ = ⟪u,op (S*S) u⟫
    rw [map_mul,mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_right,← trans,tr]
  rw [normsq,← mul_apply_eq_comp,← map_mul,sq] at b
  simp only [quad,inner_toEuclideanCLM,ofLp_toEuclideanCLM] at b
  exact b

/-- Action de la transition d'Ornstein–Uhlenbeck sur une loi initiale quelconque. -/
def evolve (μ : E) (C A : M) (t : ℝ) (ν : Measure E) : Measure E :=
  let B := (dual A t).adjoint
  (ν.map B) ∗ multivariateGaussian (μ - B μ) (innovation C A t)

instance (μ : E) (C A : M) (t : ℝ) (ν : Measure E) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (evolve μ C A t ν) := by unfold evolve; infer_instance

omit [DecidableEq ι] in
private theorem transformed (B : E →L[ℝ] E) (ν : Measure E) (u : E) :
    charFun (ν.map B) u = charFun ν (B.adjoint u) := by
  unfold charFun
  rw [integral_map B.continuous.measurable.aemeasurable (by fun_prop)]
  simp only [ContinuousLinearMap.adjoint_inner_right]

/-- Moyenne issue du point x, avec retour vers le centre μ. -/
def meanAt (μ : E) (A : M) (x : E) (t : ℝ) := μ + (dual A t).adjoint (x-μ)

theorem from_point (μ x : E) (C A : M) (t : ℝ) (h : (innovation C A t).PosSemidef) :
    evolve μ C A t (Measure.dirac x) = multivariateGaussian (meanAt μ A x t) (innovation C A t) := by
  apply Measure.ext_of_charFun
  funext u
  simp only [evolve,charFun_conv,transformed,ContinuousLinearMap.adjoint_adjoint,charFun_dirac,
    charFun_multivariateGaussian h,← Complex.exp_add,meanAt,map_sub,inner_add_right,inner_sub_right,
    ContinuousLinearMap.adjoint_inner_right]
  rw [real_inner_comm x (dual A t u)]
  push_cast
  ring_nf

/-- Dérivées à temps nul de la moyenne directionnelle et de la variance de la transition. -/
theorem infinitesimal_moments (μ x u : E) (A C R : M) (lyap : A*C+C*Aᵀ+(R+R) = 0) :
    HasDerivAt (fun t => ⟪meanAt μ A x t,u⟫) ⟪op A (x-μ),u⟫ 0 ∧
    HasDerivAt (fun t => quad (innovation C A t) u) (2*quad R u) 0 := by
  have v := (hasDerivAt_exp_smul_const' (op Aᵀ) (0:ℝ)).clm_apply (hasDerivAt_const (0:ℝ) u)
  have dv : HasDerivAt (fun s => dual A s u) (op Aᵀ u) 0 := by
    apply v.congr_deriv
    change (op Aᵀ * dual A 0) u + (dual A 0) 0 = _
    rw [dual_zero,mul_one,map_zero,add_zero]
  constructor
  · simp only [meanAt,inner_add_left,ContinuousLinearMap.adjoint_inner_left]
    have d := ((hasDerivAt_const (0:ℝ) (x-μ)).inner ℝ dv).const_add ⟪μ,u⟫
    apply d.congr_deriv
    simp [trans,ContinuousLinearMap.adjoint_inner_right]
  · simp_rw [innovation_quad]
    have d := (evolution A C R lyap u 0).const_sub (quad C u)
    simpa [dual_zero] using d

private theorem nonzero (μ u : E) {C : M} (hC : C.PosSemidef) :
    charFun (multivariateGaussian μ C) u ≠ 0 := by
  rw [charFun_multivariateGaussian hC]
  exact Complex.exp_ne_zero _

theorem fourier (μ : E) (A C : M) (hC : C.PosSemidef) (t : ℝ)
    (ht : (innovation C A t).PosSemidef) (ν : Measure E) [IsProbabilityMeasure ν] (u : E) :
    let π := multivariateGaussian μ C
    let v := dual A t u
    charFun (evolve μ C A t ν) u = charFun ν v * (charFun π u / charFun π v) := by
  intro π v
  simp only [evolve,charFun_conv,transformed,ContinuousLinearMap.adjoint_adjoint]
  congr 1
  simp only [π,charFun_multivariateGaussian ht,charFun_multivariateGaussian hC,← Complex.exp_sub]
  congr 1
  have q := innovation_quad C A t u
  simp only [quad,inner_toEuclideanCLM] at q
  rw [q,inner_sub_right,ContinuousLinearMap.adjoint_inner_right]
  push_cast
  dsimp only [v]
  ring

/-- La loi gaussienne est l'unique point fixe commun des transitions pour tous les temps positifs. -/
theorem invariant_iff (μ : E) (C J R : M) (hC : C.PosDef)
    (hR : R.PosDef) (skew : Jᵀ = -J) (ν : Measure E) [IsProbabilityMeasure ν] :
    let A := (J-R)*C⁻¹
    (∀ t ≥ 0, evolve μ C A t ν = ν) ↔ ν = multivariateGaussian μ C := by
  intro A
  rcases isEmpty_or_nonempty ι with empty | nonempty
  · have same (ρ η : Measure E) [IsProbabilityMeasure ρ] [IsProbabilityMeasure η] : ρ = η := by
      apply Measure.ext_of_charFun
      funext u
      rw [Subsingleton.elim u 0]
      simp
    exact ⟨fun _ => same _ _,fun _ _ _ => same _ _⟩
  have lyap := GaussianDynamics.lyapunov C J R hC skew (by simpa using hR.isHermitian.eq)
  let π := multivariateGaussian μ C
  have law (t : ℝ) (ht : 0 ≤ t) (ρ : Measure E) [IsProbabilityMeasure ρ] :=
    fourier μ A C hC.posSemidef t (innovation_psd A C R hC hR lyap ht) ρ
  constructor
  · intro hinv
    apply Measure.ext_of_charFun
    funext u
    have stable := (stability A C R hC hR lyap u).2
    have n : Tendsto (fun t => charFun ν (dual A t u)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (continuous_charFun (μ := ν)).continuousAt.tendsto.comp stable
    have p : Tendsto (fun t => charFun π (dual A t u)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (continuous_charFun (μ := π)).continuousAt.tendsto.comp stable
    have lim := n.mul (tendsto_const_nhds (x := charFun π u) |>.div p one_ne_zero)
    simp only [div_one,one_mul] at lim
    apply tendsto_nhds_unique (l := atTop (α := ℝ)) tendsto_const_nhds
    apply lim.congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
    simpa only [hinv t ht,Pi.div_apply,π] using (law t ht ν u).symm
  · rintro rfl t ht
    apply Measure.ext_of_charFun
    funext u
    rw [law t ht]
    field_simp [nonzero μ _ hC.posSemidef]

theorem evolve_zero (μ : E) (C A : M) (hC : C.PosSemidef)
    (ν : Measure E) [IsProbabilityMeasure ν] : evolve μ C A 0 ν = ν := by
  have cov : innovation C A 0 = 0 := by simp [innovation,dual_zero]
  apply Measure.ext_of_charFun
  funext u
  rw [fourier μ A C hC 0 (cov ▸ PosSemidef.zero) ν u,dual_zero,one_apply_eq_self,
    div_self (nonzero μ _ hC),mul_one]

theorem semigroup [Nonempty ι] (μ : E) (A C R : M) (hC : C.PosDef) (hR : R.PosDef)
    (lyap : A*C+C*Aᵀ+(R+R) = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (ν : Measure E) [IsProbabilityMeasure ν] :
    evolve μ C A t (evolve μ C A s ν) = evolve μ C A (s+t) ν := by
  have law (r : ℝ) (hr : 0 ≤ r) (ρ : Measure E) [IsProbabilityMeasure ρ] :=
    fourier μ A C hC.posSemidef r (innovation_psd A C R hC hR lyap hr) ρ
  have comp : dual A (s+t) = dual A s * dual A t := by
    unfold dual
    have comm : Commute (s • op Aᵀ) (t • op Aᵀ) := by
      change (s • op Aᵀ) * (t • op Aᵀ) = (t • op Aᵀ) * (s • op Aᵀ)
      ext1 y
      change s • op Aᵀ (t • op Aᵀ y) = t • op Aᵀ (s • op Aᵀ y)
      rw [map_smul,map_smul,smul_comm]
    exact (congrArg exp (add_smul s t (op Aᵀ))).trans
      (NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) comm
        (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _)
        (by rw [expSeries_radius_eq_top]; exact edist_lt_top _ _))
  apply Measure.ext_of_charFun
  funext u
  rw [law t ht,law s hs,law (s+t) (add_nonneg hs ht),comp,mul_apply_eq_comp]
  field_simp [nonzero μ _ hC.posSemidef]

end TST.GaussianFlow
