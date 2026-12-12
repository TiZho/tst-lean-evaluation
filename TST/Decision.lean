module

public import TST.Experiment
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.Decision
open Finset

variable {M Y A : Type*} (L : M → A → ℝ)

section Bayes
variable [Fintype M] [Fintype Y]

/-- Terminal risk. The same actions and losses are available before and
after a pure observation. Losses need not be nonnegative. -/
def risk (p : M → ℝ) (a : A) := ∑ m, p m * L m a

variable [Fintype A] [Nonempty A]

def value (p : M → ℝ) := univ.inf' univ_nonempty (risk L p)

def oracle (p : M → ℝ) := ∑ m, p m * univ.inf' univ_nonempty (L m)

def voi (e : Experiment M Y) :=
  value L e.prior - ∑ y, e.predictive y * value L (e.posterior y)

theorem value_le (p : M → ℝ) (a : A) : value L p ≤ risk L p a :=
  inf'_le _ (mem_univ a)

theorem value_attained (p : M → ℝ) : ∃ a, value L p = risk L p a := by
  obtain ⟨a, _, h⟩ := exists_mem_eq_inf' univ_nonempty (risk L p)
  exact ⟨a, h⟩

theorem oracle_le_value (p : M → ℝ) (hp : ∀ m, 0 ≤ p m) :
    oracle L p ≤ value L p := by
  refine le_inf' _ _ fun a _ => sum_le_sum fun m _ => ?_
  exact mul_le_mul_of_nonneg_left (inf'_le _ (mem_univ a)) (hp m)

variable (e : Experiment M Y)

/-- Iterated expectation, including zero-probability observations. -/
theorem posterior_average (f : M → ℝ) :
    ∑ y, e.predictive y * ∑ m, e.posterior y m * f m = ∑ m, e.prior m * f m := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, e.posterior_average]

/-- The gap to keeping a fixed action is its expected posterior regret. -/
theorem expected_regret (a : A) :
    ∑ y, e.predictive y * (risk L (e.posterior y) a - value L (e.posterior y)) =
      risk L e.prior a - ∑ y, e.predictive y * value L (e.posterior y) := by
  simp_rw [mul_sub, sum_sub_distrib, risk, posterior_average e (fun m => L m a)]

/-- Theorem 21.2. The option to ignore the observation gives the lower
bound, and exact knowledge of the model gives the upper bound. -/
theorem voi_bounds :
    0 ≤ voi L e ∧ voi L e ≤ value L e.prior - oracle L e.prior := by
  constructor
  · obtain ⟨a, ha⟩ := value_attained L e.prior
    rw [voi, ha, ← expected_regret]
    exact sum_nonneg fun y _ =>
      mul_nonneg (e.predictive_nonneg y) (sub_nonneg.mpr (value_le L _ a))
  · unfold voi
    apply sub_le_sub_left
    calc
      oracle L e.prior = ∑ y, e.predictive y * oracle L (e.posterior y) :=
        (posterior_average e (fun m => univ.inf' univ_nonempty (L m))).symm
      _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (oracle_le_value L _ (e.posterior_nonneg y)) (e.predictive_nonneg y)

/-- Only models of positive prior probability need have a common optimum. -/
theorem voi_zero_of_common (a : A)
    (h : ∀ m, 0 < e.prior m → ∀ b, L m a ≤ L m b) : voi L e = 0 := by
  have bound : risk L e.prior a ≤ oracle L e.prior := by
    refine sum_le_sum fun m _ => ?_
    rcases (e.prior_nonneg m).eq_or_lt with hz | hp
    · simp [← hz]
    exact mul_le_mul_of_nonneg_left (le_inf' _ _ fun b _ => h m hp b) hp.le
  exact le_antisymm ((voi_bounds L e).2.trans
    (sub_nonpos.mpr ((value_le L _ a).trans bound))) (voi_bounds L e).1

/-- Exact criterion for a fixed experiment. Ties are allowed and
impossible observations impose no constraint. -/
theorem voi_zero_iff :
    voi L e = 0 ↔ ∃ a, ∀ y, 0 < e.predictive y →
      value L (e.posterior y) = risk L (e.posterior y) a := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := value_attained L e.prior
    refine ⟨a, fun y hy => ?_⟩
    rw [voi, ha, ← expected_regret] at h
    have term := (sum_eq_zero_iff_of_nonneg (fun z _ =>
      mul_nonneg (e.predictive_nonneg z) (sub_nonneg.mpr (value_le L (e.posterior z) a)))).mp
      h y (mem_univ y)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp term).resolve_left hy.ne')).symm
  · rintro ⟨a, ha⟩
    have avg : ∑ y, e.predictive y * value L (e.posterior y) = risk L e.prior a := by
      rw [risk, ← posterior_average e (fun m => L m a)]
      refine sum_congr rfl fun y _ => ?_
      rcases (e.predictive_nonneg y).eq_or_lt with hz | hp
      · simp [← hz]
      rw [ha y hp]
      rfl
    refine le_antisymm ?_ (voi_bounds L e).1
    rw [voi, avg]
    exact sub_nonpos.mpr (value_le L _ a)

end Bayes

/-- Definition 21.3 also allows us to compare models before restricting
to a common admissible action set. -/
def best (s : Set A) (cost : A → ℝ) : Set A :=
  {a | a ∈ s ∧ ∀ b ∈ s, cost a ≤ cost b}

def weakEquiv (s : M → Set A) (m n : M) : Prop :=
  s m = s n ∧ best (s m) (L m) = best (s n) (L n)

def costEquiv (s : M → Set A) (m n : M) : Prop :=
  s m = s n ∧ L m = L n

theorem weak_equivalence (s : M → Set A) : Equivalence (weakEquiv L s) where
  refl _ := ⟨rfl, rfl⟩
  symm h := ⟨h.1.symm, h.2.symm⟩
  trans h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem cost_equivalence (s : M → Set A) : Equivalence (costEquiv L s) where
  refl _ := ⟨rfl, rfl⟩
  symm h := ⟨h.1.symm, h.2.symm⟩
  trans h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem cost_implies_weak {s : M → Set A} {m n : M} (h : costEquiv L s m n) :
    weakEquiv L s m n := ⟨h.1, by rw [h.1, h.2]⟩

section Quotient
variable {Z : Type*} (z : M → Z)

/-- Equal costs on each fiber suffice, even when some classes are empty. -/
theorem exists_class_loss (h : ∀ m n, z m = z n → L m = L n) :
    ∃ ℓ : Z → A → ℝ, ∀ m, L m = ℓ (z m) := by
  classical
  refine ⟨fun k => if hk : ∃ m, z m = k then L hk.choose else 0, fun m => ?_⟩
  have hm : ∃ n, z n = z m := ⟨m, rfl⟩
  simp only [dite_eq_left hm]
  exact h _ _ hm.choose_spec.symm

variable [Fintype M] [Fintype Z] [DecidableEq Z]

/-- Push forward a prior or posterior along the class map. -/
def classLaw (p : M → ℝ) (k : Z) := ∑ m with z m = k, p m

variable (ℓ : Z → A → ℝ) (factor : ∀ m, L m = ℓ (z m))
include factor

theorem risk_by_class (p : M → ℝ) :
    risk L p = risk ℓ (classLaw z p) := by
  funext a
  unfold risk classLaw
  rw [← sum_fiberwise univ z (fun m => p m * L m a)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun m hm => ?_
  rw [factor m, (mem_filter.mp hm).2]

variable [Fintype A] [Nonempty A]

/-- Proposition 21.4. This holds for any posterior, with the entire set
of minimizers retained in the event of ties. -/
theorem terminal_quotient (p : M → ℝ) :
    value L p = value ℓ (classLaw z p) ∧
    best Set.univ (risk L p) = best Set.univ (risk ℓ (classLaw z p)) := by
  unfold value
  rw [risk_by_class L z ℓ factor p]
  exact ⟨rfl, rfl⟩

variable [Fintype Y] (e : Experiment M Y)

/-- Apply at a fixed history, in particular after learning the class:
additional information within it cannot improve the terminal decision. -/
theorem voi_zero_of_class_law
    (same : ∀ y, 0 < e.predictive y → classLaw z (e.posterior y) = classLaw z e.prior) :
    voi L e = 0 := by
  obtain ⟨a, ha⟩ := value_attained ℓ (classLaw z e.prior)
  refine (voi_zero_iff L e).mpr ⟨a, fun y hy => ?_⟩
  rw [(terminal_quotient L z ℓ factor _).1, risk_by_class L z ℓ factor, same y hy, ha]

end Quotient

/-- Uniform loss approximation gives the 2ε regret bound following 21.4. -/
theorem regret_le_twice [Fintype A] [Nonempty A] {ε : ℝ} (approx : A → ℝ)
    (err : ∀ m a, |L m a - approx a| ≤ ε) (a : A) (opt : ∀ b, approx a ≤ approx b)
    (m : M) : L m a - univ.inf' univ_nonempty (L m) ≤ 2 * ε := by
  obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' univ_nonempty (L m)
  rw [hb]
  linarith [(abs_le.mp (err m a)).2, (abs_le.mp (err m b)).1, opt b]

/-- The two representatives in 21.3 have the same unique optimum but
mixing them with the same third model gives opposite strict preferences. -/
def mixedLoss (c : ℝ) (m a : Bool) : ℝ :=
  if m then (if a then 0 else 20) else (if a then c else 0)

theorem weak_equivalence_counterexample :
    best Set.univ (mixedLoss 1 false) = {false} ∧
    best Set.univ (mixedLoss 100 false) = {false} ∧
    risk (mixedLoss 1) Experiment.surprise.prior true <
      risk (mixedLoss 1) Experiment.surprise.prior false ∧
    risk (mixedLoss 100) Experiment.surprise.prior false <
      risk (mixedLoss 100) Experiment.surprise.prior true := by
  norm_num [Set.ext_iff, best, Bool.forall_bool, mixedLoss, risk, Fintype.sum_bool,
    Experiment.surprise]

/-- A genuinely informative observation need not improve classification.
The posterior on the surprising branch is a tie. -/
def errorLoss (m a : Bool) : ℝ := if m = a then 0 else 1

theorem information_without_value :
    0 < Experiment.surprise.information ∧ voi errorLoss Experiment.surprise = 0 := by
  constructor
  · rw [Experiment.information_entropy]
    exact sub_pos.mpr Experiment.surprise_entropy.2.2.2
  · refine (voi_zero_iff _ _).mpr ⟨false, fun y _ => ?_⟩
    refine le_antisymm (value_le _ _ _) (le_inf' _ _ fun a _ => ?_)
    cases y <;> cases a <;>
      norm_num [risk, errorLoss, Experiment.posterior, Experiment.predictive,
        Experiment.joint, Experiment.surprise, Fintype.sum_bool]

end TST.Decision
