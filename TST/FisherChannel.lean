module

public import TST.ParametricFisher

@[expose] public section
noncomputable section
namespace TST.FisherChannel
open GaussianModel Langevin ParametricFisher Finset Matrix
open scoped RealInnerProductSpace MatrixOrder

variable {d : ℕ} {I Y : Type*} [Fintype I] [Fintype Y]

/-- A fixed finite channel. Its transition probabilities do not depend
on the parameter. Impossible output columns are allowed. -/
structure Channel (I Y : Type*) [Fintype Y] where
  prob : I → Y → ℝ
  nonneg : ∀ i y, 0 ≤ prob i y
  total : ∀ i, ∑ y, prob i y = 1

variable (T : Channel I Y) {p : Space d → I → ℝ} {U : Set (Space d)} {x : Space d}

def joint (p : Space d → I → ℝ) (x : Space d) (i : I) (y : Y) :=
  p x i * T.prob i y

def observed (p : Space d → I → ℝ) (x : Space d) (y : Y) := ∑ i, joint T p x i y

def experiment (r : Regular p U) (hx : x ∈ U) : Experiment I Y :=
  ⟨p x, T.prob, fun i => (r.pos x hx i).le, r.mass x hx, T.nonneg, T.total⟩

theorem observed_sum (r : Regular p U) (hx : x ∈ U) :
    ∑ y, observed T p x y = 1 := (experiment T r hx).predictive_sum

/-- At a zero-mass output, strict positivity of the prior forces the
whole column to vanish, including at every other parameter. -/
theorem impossible (r : Regular p U) (hx : x ∈ U) {y : Y}
    (hy : observed T p x y = 0) : ∀ z, observed T p z y = 0 := by
  have col (i : I) : T.prob i y = 0 := by
    have e : observed T p x y * (experiment T r hx).posterior y i = p x i * T.prob i y :=
      (experiment T r hx).bayes y i
    rw [hy, zero_mul] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (r.pos x hx i).ne'
  simp [observed, joint, col]

/-- After removing empty columns, the observed family again meets
the regularity assumptions of 23.1. -/
theorem observed_regular (r : Regular p U) (active : ∀ y, ∃ i, 0 < T.prob i y) :
    Regular (observed T p) U := by
  refine ⟨r.isOpen, ?_, fun _ hx => observed_sum T r hx, ?_⟩
  · intro z hz y
    obtain ⟨i, hi⟩ := active y
    exact (mul_pos (r.pos z hz i) hi).trans_le
      (single_le_sum (f := fun j => joint T p z j y)
        (fun j _ => (experiment T r hz).joint_nonneg j y) (Finset.mem_univ _))
  · intro y
    exact ContDiffOn.sum (s := univ) (f := fun i z => joint T p z i y)
      (fun i _ => (r.smooth i).mul contDiffOn_const)

theorem weighted_score (r : Regular p U) (hx : x ∈ U) (y : Y) (v : Space d) :
    observed T p x y * score (observed T p) x y v =
      ∑ i, joint T p x i y * score p x i v := by
  by_cases hy : observed T p x y = 0
  · have zero (i : I) : joint T p x i y = 0 := by
      exact ((experiment T r hx).bayes y i).symm.trans
        (mul_eq_zero_of_left hy _)
    simp [hy, zero]
  have dp (i : I) : DifferentiableAt ℝ (fun z => p z i) x :=
    ((r.smooth i).contDiffAt (r.isOpen.mem_nhds hx)).differentiableAt (by decide)
  have dj (i : I) := (dp i).hasFDerivAt.mul_const (T.prob i y)
  have dq : DifferentiableAt ℝ (fun z => observed T p z y) x :=
    DifferentiableAt.fun_sum (u := univ) (A := fun i z => joint T p z i y)
      (fun i _ => (dj i).differentiableAt)
  have eq : observed T p x y * score (observed T p) x y v =
      fderiv ℝ (fun z => observed T p z y) x v := by
    unfold score logMass
    rw [fderiv.log dq hy]
    simp only [smul_apply, smul_eq_mul]
    field_simp
  rw [eq]
  unfold observed joint
  rw [fderiv_fun_sum (u := univ) (A := fun i z => p z i * T.prob i y)
    (fun i _ => (dj i).differentiableAt), sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [(dj i).fderiv]
  simp only [smul_apply, smul_eq_mul, ← score_eq r hx]
  ring

/-- The score is a covector. For possible observations its weights
are the posterior probabilities from the finite experiment. -/
theorem observed_score (r : Regular p U) (hx : x ∈ U) (y : Y) :
    score (observed T p) x y =
      ∑ i, (experiment T r hx).posterior y i • score p x i := by
  by_cases hy : observed T p x y = 0
  · have hz : (experiment T r hx).predictive y = 0 := hy
    have e : logMass (observed T p) y = fun _ => 0 := by
      funext z
      simp [logMass, impossible T r hx hy z]
    simp [score, e, Experiment.posterior, hz]
  ext v
  apply mul_left_cancel₀ hy
  rw [weighted_score T r hx, sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change (experiment T r hx).joint i y * _ = (experiment T r hx).predictive y *
    ((experiment T r hx).posterior y i * score p x i v)
  rw [← mul_assoc, Experiment.bayes]

def residual (p : Space d → I → ℝ) (x : Space d) (i : I) (y : Y) :=
  score p x i - score (observed T p) x y

/-- Covariance under the posterior at y. The centering is justified by
observed_score, and impossible observations receive zero weight. -/
def conditionalCov (r : Regular p U) (hx : x ∈ U) (y : Y) : Matrix (Fin d) (Fin d) ℝ :=
  fun j k => ∑ i, (experiment T r hx).posterior y i *
    (residual T p x i y (coord j) * residual T p x i y (coord k))

private theorem row (r : Regular p U) (hx : x ∈ U) (y : Y) (u v : Space d) :
    (∑ i, joint T p x i y * (score p x i u * score p x i v)) -
      observed T p x y * (score (observed T p) x y u * score (observed T p) x y v) =
    ∑ i, joint T p x i y * (residual T p x i y u * residual T p x i y v) := by
  let a := score (observed T p) x y u
  let b := score (observed T p) x y v
  have term (i : I) :
      joint T p x i y * (residual T p x i y u * residual T p x i y v) =
      joint T p x i y * (score p x i u * score p x i v) -
        joint T p x i y * score p x i u * b -
        joint T p x i y * score p x i v * a + joint T p x i y * (a*b) := by
    simp only [residual, sub_apply, a, b]
    ring
  simp_rw [term]
  rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, ← sum_mul,
    ← weighted_score T r hx y u, ← weighted_score T r hx y v]
  unfold a b observed
  ring

/-- Conditional variance identity in two arbitrary parameter directions. -/
theorem metric_loss (r : Regular p U) (hx : x ∈ U) (u v : Space d) :
    metric p x u v - metric (observed T p) x u v =
      ∑ y, ∑ i, joint T p x i y * (residual T p x i y u * residual T p x i y v) := by
  simp_rw [← row T r hx]
  rw [sum_sub_distrib, sum_comm]
  unfold metric
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul]
  simp only [joint, ← mul_sum, T.total, mul_one]

/-- Theorem 23.6, matrix identity. -/
theorem covariance_identity (r : Regular p U) (hx : x ∈ U) :
    fisher p x - fisher (observed T p) x =
      ∑ y, observed T p x y • conditionalCov T r hx y := by
  ext j k
  rw [Matrix.sub_apply, fisher, fisher, metric_loss T r hx, Matrix.sum_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, conditionalCov, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have eq : observed T p x y * (experiment T r hx).posterior y i = joint T p x i y :=
    (experiment T r hx).bayes y i
  rw [← eq, mul_assoc (observed T p x y)]

theorem directional_loss (r : Regular p U) (hx : x ∈ U) (v : Space d) :
    v.ofLp ⬝ᵥ ((fisher p x - fisher (observed T p) x) *ᵥ v.ofLp) =
      ∑ y, ∑ i, joint T p x i y * (residual T p x i y v)^2 := by
  rw [sub_mulVec, dotProduct_sub, matrix_form, matrix_form, metric_loss T r hx]
  simp only [sq]

theorem contraction (r : Regular p U) (hx : x ∈ U) :
    (fisher p x - fisher (observed T p) x).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext j k
    simp only [conjTranspose_apply, star_trivial, Matrix.sub_apply, fisher]
    rw [metric_symm p x (coord k) (coord j),
        metric_symm (observed T p) x (coord k) (coord j)]
  · intro w
    rw [star_trivial]
    have eq := directional_loss T r hx (WithLp.toLp 2 w)
    exact eq.ge.trans' (sum_nonneg fun y _ => sum_nonneg fun i _ =>
      mul_nonneg ((experiment T r hx).joint_nonneg i y) (sq_nonneg _))

/-- Almost sure factorization on a finite alphabet is equality on all
pairs of positive joint mass. -/
def recoverable (p : Space d → I → ℝ) (x : Space d) :=
  ∃ g : Y → Space d →L[ℝ] ℝ, ∀ i y, 0 < joint T p x i y → score p x i = g y

theorem equality_iff_scores (r : Regular p U) (hx : x ∈ U) :
    fisher p x = fisher (observed T p) x ↔
      ∀ i y, 0 < joint T p x i y → score p x i = score (observed T p) x y := by
  constructor
  · intro eq i y hp
    ext v
    have loss := directional_loss T r hx v
    rw [eq, sub_self, zero_mulVec, dotProduct_zero] at loss
    have nn (z : Y) (j : I) :
        0 ≤ joint T p x j z * (residual T p x j z v)^2 :=
      mul_nonneg ((experiment T r hx).joint_nonneg j z) (sq_nonneg _)
    have col := (sum_eq_zero_iff_of_nonneg
      (fun z _ => sum_nonneg fun j _ => nn z j)).mp loss.symm y (Finset.mem_univ _)
    have term := (sum_eq_zero_iff_of_nonneg (fun j _ => nn y j)).mp col i (Finset.mem_univ _)
    have zero := (mul_eq_zero.mp term).resolve_left hp.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp zero)
  · intro same
    apply sub_eq_zero.mp
    ext j k
    rw [Matrix.sub_apply, fisher, fisher, metric_loss T r hx, Matrix.zero_apply]
    apply sum_eq_zero
    intro y _
    apply sum_eq_zero
    intro i _
    rcases (show 0 ≤ joint T p x i y from (experiment T r hx).joint_nonneg i y).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · simp [residual, same i y h]

/-- Theorem 23.6. A channel retains the whole Fisher matrix exactly
when its output determines the full score almost surely. -/
theorem equality_iff (r : Regular p U) (hx : x ∈ U) :
    fisher p x = fisher (observed T p) x ↔ recoverable T p x := by
  rw [equality_iff_scores T r hx]
  constructor
  · exact fun h => ⟨score (observed T p) x, h⟩
  · rintro ⟨g, hg⟩ i y hi
    have hy : 0 < observed T p x y := hi.trans_le
      (single_le_sum (f := fun j => joint T p x j y)
        (fun j _ => (experiment T r hx).joint_nonneg j y) (Finset.mem_univ _))
    rw [hg i y hi]
    ext v
    apply mul_left_cancel₀ hy.ne'
    rw [weighted_score T r hx, observed, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rcases (show 0 ≤ joint T p x j y from (experiment T r hx).joint_nonneg j y).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [hg j y h]

/-- An observation independent of the input has zero Fisher information.
This includes the constant channel. -/
theorem independent_zero (r : Regular p U) (hx : x ∈ U) (w : Y → ℝ)
    (indep : ∀ i y, T.prob i y = w y) : fisher (observed T p) x = 0 := by
  have zero (y : Y) (v : Space d) :
      observed T p x y * score (observed T p) x y v = 0 := by
    rw [weighted_score T r hx]
    simp only [joint, indep, mul_right_comm (p x _) (w y), ← sum_mul, centered r hx, zero_mul]
  ext j k
  simp only [fisher, metric, ← mul_assoc, zero, zero_mul, sum_const_zero, Matrix.zero_apply]

theorem observed_gradient (r : Regular p U) (hx : x ∈ U) (y : Y) :
    gradient (logMass (observed T p) y) x =
      ∑ i, (experiment T r hx).posterior y i • gradient (logMass p i) x := by
  apply ext_inner_right ℝ
  intro v
  have eq := DFunLike.congr_fun (observed_score T r hx y) v
  simp only [sum_inner, real_inner_smul_left, inner_gradient_left]
  simpa only [score, sum_apply, smul_apply, smul_eq_mul] using eq

def constantChannel (I : Type*) : Channel I Unit where
  prob _ _ := 1
  nonneg _ _ := zero_le_one
  total _ := by simp

theorem constant_zero (r : Regular p U) (hx : x ∈ U) :
    fisher (observed (constantChannel I) p) x = 0 :=
  independent_zero (constantChannel I) r hx (fun _ => 1) (fun _ _ => rfl)

section Bernoulli

def bernoulli (x : Space 1) (i : Fin 2) : ℝ := if i = 0 then 1 - x 0 else x 0

def pairLaw (x : Space 1) (i : Fin 2 × Fin 2) := bernoulli x i.1 * bernoulli x i.2

def count (i : Fin 2 × Fin 2) : Fin 3 := ⟨i.1.val + i.2.val, by omega⟩

def sumChannel : Channel (Fin 2 × Fin 2) (Fin 3) where
  prob i y := if count i = y then 1 else 0
  nonneg _ _ := by split <;> simp
  total _ := by simp

def interiorParams : Set (Space 1) := {x | 0 < x 0 ∧ x 0 < 1}

theorem pair_regular : Regular pairLaw interiorParams := by
  have proj : ContDiff ℝ 3 (fun x : Space 1 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have pos (x : Space 1) (hx : x ∈ interiorParams) (i : Fin 2) : 0 < bernoulli x i := by
    unfold bernoulli
    split
    · exact sub_pos.mpr hx.2
    · exact hx.1
  have smooth (i : Fin 2) : ContDiff ℝ 3 (fun x => bernoulli x i) := by
    by_cases h : i = 0
    · simp only [bernoulli, ite_eq_left h]
      exact contDiff_const.sub proj
    · simp only [bernoulli, ite_eq_right h]
      exact proj
  refine ⟨isOpen_Ioo.preimage proj.continuous, fun x hx i =>
    mul_pos (pos x hx i.1) (pos x hx i.2), ?_, fun i =>
    ((smooth i.1).mul (smooth i.2)).contDiffOn⟩
  intro x _
  simp [pairLaw, bernoulli, Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

/-- Two independent Bernoulli trials with a common parameter have equal
scores for the outcomes (0,1) and (1,0), so the count suffices. -/
theorem sum_preserves {θ : Space 1} (hθ : θ ∈ interiorParams) :
    fisher pairLaw θ = fisher (observed sumChannel pairLaw) θ := by
  apply (equality_iff sumChannel pair_regular hθ).mpr
  refine ⟨fun y => ![score pairLaw θ (0,0), score pairLaw θ (0,1),
    score pairLaw θ (1,1)] y, ?_⟩
  rintro ⟨a,b⟩ y hp
  have eq : count (a,b) = y := by
    by_contra ne
    simp [joint, sumChannel, ne] at hp
  subst y
  have swapped : logMass pairLaw (1,0) = logMass pairLaw (0,1) := by
    ext x
    simp [logMass, pairLaw, mul_comm]
  have same : score pairLaw θ (1,0) = score pairLaw θ (0,1) := by
    unfold score
    rw [swapped]
  fin_cases a <;> fin_cases b <;> first | rfl | exact same

/-- The first trial still cannot be recovered from the count. -/
theorem first_lost {θ : Space 1} (hθ : θ ∈ interiorParams) :
    ¬ ∃ g : Fin 3 → Fin 2, ∀ i, 0 < pairLaw θ i → i.1 = g (count i) := by
  rintro ⟨g, hg⟩
  have e₀ : (0 : Fin 2) = g 1 := hg (0,1) (pair_regular.pos _ hθ _)
  have e₁ : (1 : Fin 2) = g 1 := hg (1,0) (pair_regular.pos _ hθ _)
  exact zero_ne_one (e₀.trans e₁.symm)

private theorem bernoulli_diff (θ : Space 1) (i : Fin 2) :
    DifferentiableAt ℝ (fun x => bernoulli x i) θ ∧
    fderiv ℝ (fun x => bernoulli x i) θ (coord 0) = if i = 0 then -1 else 1 := by
  let P := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have dp : HasFDerivAt (fun x : Space 1 => x 0) P θ := P.hasFDerivAt
  have one : P (coord 0) = 1 := by simp [P, coord]
  by_cases h : i = 0
  · simp only [bernoulli, ite_eq_left h]
    exact ⟨(dp.const_sub 1).differentiableAt, by rw [(dp.const_sub 1).fderiv, neg_apply, one]⟩
  · simp only [bernoulli, ite_eq_right h]
    exact ⟨dp.differentiableAt, by rw [dp.fderiv, one]⟩

/-- Section 24.6. Closed form for the score of the pair. -/
theorem pair_score {θ : Space 1} (hθ : θ ∈ interiorParams) (i : Fin 2 × Fin 2) :
    score pairLaw θ i (coord 0) =
      ((count i).val - 2*θ 0) / (θ 0 * (1-θ 0)) := by
  obtain ⟨a,b⟩ := i
  obtain ⟨da, ea⟩ := bernoulli_diff θ a
  obtain ⟨db, eb⟩ := bernoulli_diff θ b
  apply mul_left_cancel₀ (pair_regular.pos _ hθ (a,b)).ne'
  rw [score_eq pair_regular hθ]
  have e := (da.hasFDerivAt.mul db.hasFDerivAt).fderiv
  change fderiv ℝ (fun x => pairLaw x (a,b)) θ = _ at e
  rw [e, add_apply, smul_apply, smul_apply, ea, eb, smul_eq_mul, smul_eq_mul]
  have hp := hθ.1
  have hn := sub_pos.mpr hθ.2
  fin_cases a <;> fin_cases b <;> norm_num [pairLaw, bernoulli, count] <;> field_simp <;> ring

theorem pair_fisher {θ : Space 1} (hθ : θ ∈ interiorParams) :
    fisher pairLaw θ 0 0 = 2 / (θ 0 * (1-θ 0)) := by
  have hp := hθ.1
  have hn := sub_pos.mpr hθ.2
  simp only [fisher, metric, pair_score hθ, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [pairLaw, bernoulli, count]
  field_simp
  ring

theorem count_fisher {θ : Space 1} (hθ : θ ∈ interiorParams) :
    fisher (observed sumChannel pairLaw) θ 0 0 = 2 / (θ 0 * (1-θ 0)) := by
  rw [← sum_preserves hθ, pair_fisher hθ]

theorem guard_lost {θ : Space 1} (hθ : θ ∈ interiorParams) :
    ∃ i j, 0 < pairLaw θ i ∧ 0 < pairLaw θ j ∧ count i = 1 ∧ count j = 1 ∧
      i.1 = 0 ∧ j.1 ≠ 0 :=
  ⟨(0,1), (1,0), pair_regular.pos _ hθ _, pair_regular.pos _ hθ _, rfl, rfl, rfl, one_ne_zero⟩

end Bernoulli
end TST.FisherChannel
