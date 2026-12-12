module

public import TST.Participations
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST
open Finset InformationTheory

/-- Finite experiment at a fixed history. The model and observation spaces
may contain points of zero probability. -/
structure Experiment (M Y : Type*) [Fintype M] [Fintype Y] where
  prior : M → ℝ
  likelihood : M → Y → ℝ
  prior_nonneg : ∀ m, 0 ≤ prior m
  prior_sum : ∑ m, prior m = 1
  likelihood_nonneg : ∀ m y, 0 ≤ likelihood m y
  likelihood_sum : ∀ m, ∑ y, likelihood m y = 1

namespace Experiment
variable {M Y : Type*} [Fintype M] [Fintype Y]

def entropy (p : M → ℝ) : ℝ := ∑ m, -(p m * Real.log (p m))

/-- Finite KL sum, used only when p is supported on the support of q. -/
def klSum (p q : M → ℝ) : ℝ := ∑ m, p m * Real.log (p m / q m)

/-- Gibbs inequality including the equality case. At q m = 0 the
support condition gives p m = 0 as well. -/
theorem gibbs (p q : M → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) (ac : ∀ i, q i = 0 → p i = 0) :
    0 ≤ klSum p q ∧ (klSum p q = 0 ↔ p = q) := by
  have term (i : M) : q i * klFun (p i / q i) =
      p i * Real.log (p i / q i) + q i - p i := by
    by_cases h : q i = 0
    · simp [h, ac i h]
    rw [klFun_apply, mul_sub, mul_add, ← mul_assoc, mul_div_cancel₀ _ h, mul_one]
  have eq : klSum p q = ∑ i, q i * klFun (p i / q i) := by
    simp_rw [term]
    rw [sum_sub_distrib, sum_add_distrib, sp, sq, add_sub_cancel_right]
    rfl
  have nn (i : M) (_ : i ∈ univ) : 0 ≤ q i * klFun (p i / q i) :=
    mul_nonneg (hq i) (klFun_nonneg (div_nonneg (hp i) (hq i)))
  rw [eq]
  refine ⟨sum_nonneg nn, ?_⟩
  rw [sum_eq_zero_iff_of_nonneg nn]
  constructor
  · intro h
    funext i
    by_cases z : q i = 0
    · exact (ac i z).trans z.symm
    have one := (klFun_eq_zero_iff (div_nonneg (hp i) (hq i))).mp
      ((mul_eq_zero.mp (h i (mem_univ i))).resolve_left z)
    exact (div_eq_one_iff_eq z).mp one
  · rintro rfl i _
    by_cases z : p i = 0
    · simp [z]
    rw [div_self z, klFun_one, mul_zero]

variable (e : Experiment M Y)

def joint (m : M) (y : Y) := e.prior m * e.likelihood m y

def predictive (y : Y) := ∑ m, e.joint m y

/-- At an impossible observation this gives the zero vector, which is
never used as a probability law. -/
def posterior (y : Y) (m : M) := e.joint m y / e.predictive y

theorem joint_nonneg (m : M) (y : Y) : 0 ≤ e.joint m y :=
  mul_nonneg (e.prior_nonneg m) (e.likelihood_nonneg m y)

theorem predictive_nonneg (y : Y) : 0 ≤ e.predictive y :=
  sum_nonneg fun m _ => e.joint_nonneg m y

theorem posterior_nonneg (y : Y) (m : M) : 0 ≤ e.posterior y m :=
  div_nonneg (e.joint_nonneg m y) (e.predictive_nonneg y)

theorem predictive_sum : ∑ y, e.predictive y = 1 := by
  unfold predictive joint
  rw [sum_comm]
  simp_rw [← mul_sum, e.likelihood_sum, mul_one]
  exact e.prior_sum

theorem posterior_sum {y : Y} (hy : 0 < e.predictive y) :
    ∑ m, e.posterior y m = 1 := by
  unfold posterior
  rw [← sum_div]
  exact div_self hy.ne'

theorem posterior_support (y : Y) (m : M) (hm : e.prior m = 0) :
    e.posterior y m = 0 := by simp [posterior, joint, hm]

/-- Bayes' identity, also valid when both sides vanish. -/
theorem bayes (y : Y) (m : M) :
    e.predictive y * e.posterior y m = e.joint m y :=
  ((Participations.entropy_row (fun i => e.joint i y) (fun i => e.joint_nonneg i y)).1 m).symm

theorem posterior_average (m : M) :
    ∑ y, e.predictive y * e.posterior y m = e.prior m := by
  simp_rw [e.bayes, joint]
  rw [← mul_sum, e.likelihood_sum, mul_one]

def information : ℝ := ∑ y, e.predictive y * klSum (e.posterior y) e.prior

/-- The expected KL sum can be restricted to possible observations. -/
theorem information_support : e.information =
    ∑ y ∈ univ.filter (fun y => 0 < e.predictive y),
      e.predictive y * klSum (e.posterior y) e.prior := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro y _ h
  have hy : e.predictive y = 0 := le_antisymm
    (le_of_not_gt fun hpos => h (mem_filter.mpr ⟨mem_univ _, hpos⟩)) (e.predictive_nonneg y)
  rw [hy, zero_mul]

theorem information_likelihood : e.information =
    ∑ m, ∑ y, e.joint m y * Real.log (e.likelihood m y / e.predictive y) := by
  simp only [information, klSum, mul_sum, ← mul_assoc, e.bayes]
  rw [sum_comm]
  refine sum_congr rfl fun m _ => sum_congr rfl fun y _ => ?_
  by_cases hm : e.prior m = 0
  · simp [joint, hm]
  rw [posterior, div_right_comm, joint, mul_div_cancel_left₀ _ hm]

private theorem klSum_entropy (p q : M → ℝ) (ac : ∀ i, q i = 0 → p i = 0) :
    klSum p q = (∑ i, -(p i * Real.log (q i))) - entropy p := by
  rw [klSum, entropy, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : p i = 0
  · simp [hp]
  rw [Real.log_div hp (fun h => hp (ac i h))]
  ring

/-- Average ambiguity reduction, using the prior as the mean posterior. -/
theorem information_entropy : e.information =
    entropy e.prior - ∑ y, e.predictive y * entropy (e.posterior y) := by
  have avg (m : M) : (∑ y, e.predictive y * -(e.posterior y m * Real.log (e.prior m))) =
      -(e.prior m * Real.log (e.prior m)) := by
    simp only [mul_neg, ← mul_assoc, sum_neg_distrib, ← sum_mul, e.posterior_average]
  have row (y : Y) := klSum_entropy _ _ (e.posterior_support y)
  simp_rw [information, row, mul_sub, mul_sum]
  rw [sum_sub_distrib, sum_comm]
  simp_rw [avg]
  rfl

theorem posterior_gibbs {y : Y} (hy : 0 < e.predictive y) :
    0 ≤ klSum (e.posterior y) e.prior ∧
      (klSum (e.posterior y) e.prior = 0 ↔ e.posterior y = e.prior) :=
  gibbs _ _ (e.posterior_nonneg y) e.prior_nonneg (e.posterior_sum hy)
    e.prior_sum (e.posterior_support y)

private theorem term_nonneg (y : Y) :
    0 ≤ e.predictive y * klSum (e.posterior y) e.prior := by
  rcases (e.predictive_nonneg y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul]
  · exact mul_nonneg hp.le (e.posterior_gibbs hp).1

theorem information_nonneg : 0 ≤ e.information :=
  sum_nonneg fun y _ => e.term_nonneg y

theorem information_zero_iff_posterior :
    e.information = 0 ↔ ∀ y, 0 < e.predictive y → e.posterior y = e.prior := by
  rw [information, sum_eq_zero_iff_of_nonneg (fun y _ => e.term_nonneg y)]
  constructor
  · intro h y hy
    exact (e.posterior_gibbs hy).2.mp ((mul_eq_zero.mp (h y (mem_univ y))).resolve_left hy.ne')
  · intro h y _
    rcases (e.predictive_nonneg y).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
    · rw [(e.posterior_gibbs hp).2.mpr (h y hp), mul_zero]

/-- Proposition 21.1. Zero information is exactly independence of the
model and observation, expressed by factorization of their joint mass. -/
theorem information_zero_iff :
    e.information = 0 ↔ ∀ m y, e.joint m y = e.prior m * e.predictive y := by
  rw [e.information_zero_iff_posterior]
  constructor
  · intro h m y
    rw [← e.bayes]
    rcases (e.predictive_nonneg y).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, mul_zero]
    · rw [h y hp, mul_comm]
  · intro h y hy
    funext m
    rw [posterior, h, mul_div_cancel_right₀ _ hy.ne']

/-- The expected posterior entropy is at most the prior entropy.
Equality holds precisely for an uninformative experiment. -/
theorem expected_entropy :
    (∑ y, e.predictive y * entropy (e.posterior y)) ≤ entropy e.prior ∧
    ((∑ y, e.predictive y * entropy (e.posterior y)) = entropy e.prior ↔
      ∀ m y, e.joint m y = e.prior m * e.predictive y) := by
  rw [← e.information_zero_iff, e.information_entropy, sub_eq_zero, eq_comm]
  exact ⟨sub_nonneg.mp (e.information_entropy ▸ e.information_nonneg), Iff.rfl⟩

/-- The binary example after 21.1. The rarer model always produces true. -/
def surprise : Experiment Bool Bool where
  prior m := if m then 1 / 10 else 9 / 10
  likelihood m y := if m then (if y then 1 else 0) else (if y then 1 / 9 else 8 / 9)
  prior_nonneg := by intro m; cases m <;> norm_num
  prior_sum := by norm_num [Fintype.sum_bool]
  likelihood_nonneg := by intro m y; cases m <;> cases y <;> norm_num
  likelihood_sum := by intro m; cases m <;> norm_num [Fintype.sum_bool]

/-- Entropy can strictly increase for one observation even though it
strictly decreases on average. No numerical approximation to log is used. -/
theorem surprise_entropy :
    surprise.predictive true = 1 / 5 ∧
    surprise.posterior true = (fun _ => 1 / 2) ∧
    entropy surprise.prior < entropy (surprise.posterior true) ∧
    (∑ y, surprise.predictive y * entropy (surprise.posterior y)) < entropy surprise.prior := by
  have mass : surprise.predictive true = 1 / 5 := by
    norm_num [predictive, joint, surprise, Fintype.sum_bool]
  have post : surprise.posterior true = (fun _ => 1 / 2) := by
    funext m
    rw [posterior, mass]
    cases m <;> norm_num [joint, surprise]
  have diff : surprise.posterior true ≠ surprise.prior := by
    intro eq
    have := congrFun eq true
    rw [post] at this
    norm_num [surprise] at this
  have pos : 0 < surprise.predictive true := by rw [mass]; norm_num
  refine ⟨mass, post, ?_, ?_⟩
  · let u := surprise.posterior true
    have ac (i : Bool) : u i = 0 → surprise.prior i = 0 := by
      simp [u, post]
    have g := gibbs surprise.prior u surprise.prior_nonneg (surprise.posterior_nonneg _)
      surprise.prior_sum (surprise.posterior_sum pos) ac
    have strict := lt_of_le_of_ne g.1 (Ne.symm (mt g.2.mp (Ne.symm diff)))
    have uniform (p : Bool → ℝ) (hp : ∑ i, p i = 1) :
        (∑ i, -(p i * Real.log (u i))) = -Real.log (1/2) := by
      simp only [u, post, sum_neg_distrib, ← sum_mul, hp, one_mul]
    rw [klSum_entropy _ _ ac, uniform _ surprise.prior_sum] at strict
    have eq : entropy u = -Real.log (1/2) := uniform _ (surprise.posterior_sum pos)
    exact (sub_pos.mp strict).trans_eq eq.symm
  · have ne : surprise.information ≠ 0 :=
      fun hz => diff (surprise.information_zero_iff_posterior.mp hz true pos)
    have strict := lt_of_le_of_ne surprise.information_nonneg ne.symm
    rw [surprise.information_entropy] at strict
    exact sub_pos.mp strict

section Adaptive
variable {Z : Type*} [Fintype Z] (branch : Y → Experiment M Z)

/-- After seeing y, run the experiment selected by that history.
The first prior and the two successive likelihoods specify the joint experiment. -/
def follow : Experiment M (Y × Z) where
  prior := e.prior
  likelihood m yz := e.likelihood m yz.1 * (branch yz.1).likelihood m yz.2
  prior_nonneg := e.prior_nonneg
  prior_sum := e.prior_sum
  likelihood_nonneg m yz :=
    mul_nonneg (e.likelihood_nonneg m yz.1) ((branch yz.1).likelihood_nonneg m yz.2)
  likelihood_sum m := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, likelihood_sum, mul_one]

variable (update : ∀ y, 0 < e.predictive y → (branch y).prior = e.posterior y)
include update

theorem follow_joint (m : M) (y : Y) (z : Z) :
    (e.follow branch).joint m (y,z) = e.predictive y * (branch y).joint m z := by
  change e.prior m * (e.likelihood m y * (branch y).likelihood m z) = _
  rw [← mul_assoc, ← show e.predictive y * e.posterior y m =
    e.prior m * e.likelihood m y from e.bayes y m]
  rcases (e.predictive_nonneg y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul, zero_mul]
  · rw [joint, update y hp, mul_assoc]

theorem follow_predictive (y : Y) (z : Z) :
    (e.follow branch).predictive (y,z) = e.predictive y * (branch y).predictive z := by
  unfold predictive
  simp_rw [e.follow_joint branch update, ← mul_sum]
  rfl

theorem follow_posterior {y : Y} (hy : 0 < e.predictive y) (z : Z) :
    (e.follow branch).posterior (y,z) = (branch y).posterior z := by
  funext m
  rw [posterior, e.follow_joint branch update, e.follow_predictive branch update,
    mul_div_mul_left _ _ hy.ne']
  rfl

/-- Chain rule for an adaptive second experiment. The prior in each
reachable branch must be the posterior after the first observation. -/
theorem information_chain :
    (e.follow branch).information =
      e.information + ∑ y, e.predictive y * (branch y).information := by
  rw [information_entropy, Fintype.sum_prod_type, e.information_entropy, sub_add,
    ← sum_sub_distrib]
  change entropy e.prior - _ = entropy e.prior - _
  congr 1
  refine sum_congr rfl fun y _ => ?_
  simp_rw [e.follow_predictive branch update]
  rcases (e.predictive_nonneg y).eq_or_lt with hz | hp
  · simp [← hz]
  · simp_rw [e.follow_posterior branch update hp, (branch y).information_entropy, update y hp,
      mul_assoc, ← mul_sum]
    ring

end Adaptive

end Experiment
end TST
