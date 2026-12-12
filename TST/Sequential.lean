module

public import TST.Decision
public import TST.Simulation

@[expose] public section
noncomputable section
namespace TST.Sequential
open Finset PartialObservation

/-- A normalized belief, including beliefs with a proper support. -/
structure Belief (X : Type*) [Fintype X] where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

/-- The kernels declare the possible endpoints and observations by positive
mass. The contract lists all states visited on any authorized path between
samples, including intermediate states that the kernels need not describe. -/
structure Model (X A Y : Type*) [Fintype X] [Fintype Y] where
  transition : X → A → Belief X
  sensor : A → X → Belief Y
  allowed : X → A → Prop
  visits : X → A → X → Prop
  safe : X → Prop
  cost : X → A → ℝ
  terminal : Belief X → Prop
  finalCost : Belief X → ℝ

namespace Model
variable {X A Y : Type*} [Fintype X] [Fintype Y] (d : Model X A Y)
    (b : Belief X) (a : A)

/-- Predict the latent state before incorporating the new observation. -/
def experiment : Experiment X Y where
  prior z := ∑ x, b.mass x * (d.transition x a).mass z
  likelihood z := (d.sensor a z).mass
  prior_nonneg z := sum_nonneg fun x _ =>
    mul_nonneg (b.nonneg x) ((d.transition x a).nonneg z)
  prior_sum := by
    rw [sum_comm]
    simp_rw [← mul_sum, Belief.total, mul_one]
    exact b.total
  likelihood_nonneg z := (d.sensor a z).nonneg
  likelihood_sum z := (d.sensor a z).total

def prob (y : Y) := (d.experiment b a).predictive y

/-- A total extension at impossible observations. Neither admissibility
nor the expected cost depends on the choice made there. -/
def update (y : Y) : Belief X :=
  if h : 0 < d.prob b a y then
    ⟨(d.experiment b a).posterior y, (d.experiment b a).posterior_nonneg y,
      (d.experiment b a).posterior_sum h⟩
  else b

theorem prob_nonneg (y : Y) : 0 ≤ d.prob b a y :=
  (d.experiment b a).predictive_nonneg y

theorem prob_sum : ∑ y, d.prob b a y = 1 := (d.experiment b a).predictive_sum

theorem observation_law (y : Y) :
    d.prob b a y = ∑ x, ∑ z, b.mass x * (d.transition x a).mass z *
      (d.sensor a z).mass y := by
  unfold prob Experiment.predictive Experiment.joint
  simp only [experiment, sum_mul]
  rw [sum_comm]

theorem bayes (y : Y) (z : X) :
    d.prob b a y * (d.update b a y).mass z =
      (d.experiment b a).prior z * (d.sensor a z).mass y := by
  have eq := (d.experiment b a).bayes y z
  change d.prob b a y * (d.experiment b a).posterior y z = _ at eq
  change _ = (d.experiment b a).joint z y
  rw [← eq]
  rcases (d.prob_nonneg b a y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · simp [update, hp]

private theorem positive_product {r s : ℝ} (hr : 0 ≤ r) :
    0 < r * s ↔ 0 < r ∧ 0 < s := by
  rcases hr.eq_or_lt with hz | hp
  · simp [← hz]
  · simp [mul_pos_iff_of_pos_left hp, hp]

/-- Every possible latent path contributes to the updated support and
every element of that support comes from such a path. -/
theorem support (y : Y) (z : X) :
    0 < d.prob b a y ∧ 0 < (d.update b a y).mass z ↔
      (∃ x, 0 < b.mass x ∧ 0 < (d.transition x a).mass z) ∧
        0 < (d.sensor a z).mass y := by
  rw [← positive_product (d.prob_nonneg b a y), d.bayes,
    positive_product ((d.experiment b a).prior_nonneg z)]
  have nn (x : X) (_ : x ∈ univ) : 0 ≤ b.mass x * (d.transition x a).mass z :=
    mul_nonneg (b.nonneg x) ((d.transition x a).nonneg z)
  simp only [experiment, sum_pos_iff_of_nonneg nn, positive_product (b.nonneg _),
    mem_univ, true_and]

def contract (x : X) (u : A) : Prop :=
  d.allowed x u ∧ d.safe x ∧
    ∀ z, d.visits x u z ∨ 0 < (d.transition x u).mass z → d.safe z

def admissible : Prop := ∀ x, 0 < b.mass x → d.contract x a

/-- Check each physical path, starting from one actual latent state.
Only observations, never the hidden state, select the next subtree. -/
def honors (d : Model X A Y) (b : Belief X) {n : ℕ} (p : Policy Y A n) (x : X) : Prop :=
  match p with
  | .stop => d.terminal b
  | .act u branch => d.contract x u ∧
      ∀ z, 0 < (d.transition x u).mass z → ∀ y, 0 < (d.sensor u z).mass y →
        honors d (d.update b u y) (branch y) z

def feasible {n : ℕ} (p : Policy Y A n) : Prop :=
  ∀ x, 0 < b.mass x → d.honors b p x

theorem feasible_stop : d.feasible b .stop ↔ d.terminal b := by
  have pos : 0 < ∑ x, b.mass x := by rw [b.total]; exact zero_lt_one
  obtain ⟨x, _, hx⟩ := (sum_pos_iff_of_nonneg (fun x _ => b.nonneg x)).mp pos
  exact ⟨fun h => h x hx, fun h _ _ => h⟩

theorem feasible_act {n : ℕ} (branch : Y → Policy Y A n) :
    d.feasible b (.act a branch) ↔ d.admissible b a ∧
      ∀ y, 0 < d.prob b a y → d.feasible (d.update b a y) (branch y) := by
  constructor
  · intro h
    refine ⟨fun x hx => (h x hx).1, fun y hy z hz => ?_⟩
    obtain ⟨⟨x, hx, ht⟩, ho⟩ := (d.support b a y z).mp ⟨hy, hz⟩
    exact (h x hx).2 z ht y ho
  · rintro ⟨safe, cont⟩ x hx
    refine ⟨safe x hx, fun z ht y ho => ?_⟩
    obtain ⟨hy, hz⟩ := (d.support b a y z).mpr ⟨⟨x, hx, ht⟩, ho⟩
    exact cont y hy z hz

/-- Evaluate a fixed policy in the latent model. Terminal losses are
used only on feasible policies. This evaluation does not use Bellman values. -/
def pathCost (d : Model X A Y) (b : Belief X) {n : ℕ} (p : Policy Y A n) (x : X) : ℝ :=
  match p with
  | .stop => d.finalCost b
  | .act u branch => d.cost x u + ∑ y, ∑ z,
      (d.transition x u).mass z * (d.sensor u z).mass y *
        pathCost d (d.update b u y) (branch y) z

def expected {n : ℕ} (p : Policy Y A n) : ℝ := ∑ x, b.mass x * d.pathCost b p x

theorem expected_stop : d.expected b .stop = d.finalCost b := by
  simp only [expected, pathCost, ← sum_mul, b.total, one_mul]

/-- Condition the path expectation on the first observation. -/
theorem expected_act {n : ℕ} (branch : Y → Policy Y A n) :
    d.expected b (.act a branch) = Decision.risk d.cost b.mass a +
      ∑ y, d.prob b a y * d.expected (d.update b a y) (branch y) := by
  simp only [expected, pathCost, mul_add, sum_add_distrib, Decision.risk]
  congr 1
  simp only [mul_sum, ← mul_assoc, d.bayes]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp only [experiment, sum_mul]

open Classical in
def actions [Fintype A] := univ.filter (d.admissible b)

open Classical in
/-- A positive-probability branch with infinite cost makes the action
infeasible. Values at null observations are multiplied by zero. -/
def step (v : Belief X → WithTop ℝ) : WithTop ℝ :=
  if ∀ y, 0 < d.prob b a y → v (d.update b a y) ≠ ⊤ then
    ↑(Decision.risk d.cost b.mass a +
      ∑ y, d.prob b a y * (v (d.update b a y)).untopD 0)
  else ⊤

variable [Fintype A]

open Classical in
/-- Bellman recursion, including the empty minimum. -/
def value (d : Model X A Y) : ℕ → Belief X → WithTop ℝ
  | 0, b => if d.terminal b then ↑(d.finalCost b) else ⊤
  | n+1, b => (d.actions b).inf fun u => d.step b u (d.value n)

theorem mem_actions : a ∈ d.actions b ↔ d.admissible b a := by
  classical
  simp [actions]

theorem empty_actions (n : ℕ) (h : d.actions b = ∅) : d.value (n+1) b = ⊤ := by
  rw [value, h, inf_empty]

omit [Fintype A] in
theorem step_finite (v : Belief X → WithTop ℝ) :
    d.step b a v ≠ ⊤ ↔ ∀ y, 0 < d.prob b a y → v (d.update b a y) ≠ ⊤ := by
  classical
  unfold step
  split <;> rename_i h
  · exact iff_of_true WithTop.coe_ne_top h
  · exact iff_of_false (fun ne => ne rfl) h

omit [Fintype A] in
theorem step_eq (v : Belief X → WithTop ℝ) (f : Y → ℝ)
    (h : ∀ y, 0 < d.prob b a y → v (d.update b a y) = ↑(f y)) :
    d.step b a v = ↑(Decision.risk d.cost b.mass a + ∑ y, d.prob b a y * f y) := by
  have fin (y : Y) (hy : 0 < d.prob b a y) : v (d.update b a y) ≠ ⊤ := by
    rw [h y hy]
    exact WithTop.coe_ne_top
  rw [step, ite_eq_left fin, WithTop.coe_eq_coe]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rcases (d.prob_nonneg b a y).eq_or_lt with hz | hp
  · rw [← hz, zero_mul, zero_mul]
  · rw [h y hp, WithTop.untopD_coe]

/-- Every robust feasible causal policy costs at least the Bellman value. -/
theorem value_le_expected {n : ℕ} (p : Policy Y A n) (h : d.feasible b p) :
    d.value n b ≤ ↑(d.expected b p) := by
  induction p generalizing b with
  | stop =>
    rw [value, ite_eq_left ((d.feasible_stop b).mp h), expected_stop]
  | @act n u branch ih =>
    obtain ⟨safe, cont⟩ := (d.feasible_act b u branch).mp h
    rw [value, expected_act]
    refine le_trans (inf_le ((d.mem_actions b u).mpr safe)) ?_
    have bound (y : Y) (hy : 0 < d.prob b u y) :=
      ih y (d.update b u y) (cont y hy)
    have fin (y : Y) (hy : 0 < d.prob b u y) : d.value n (d.update b u y) ≠ ⊤ :=
      ((bound y hy).trans_lt (WithTop.coe_lt_top _)).ne
    rw [step, ite_eq_left fin, WithTop.coe_le_coe]
    refine add_le_add le_rfl (sum_le_sum fun y _ => ?_)
    rcases (d.prob_nonneg b u y).eq_or_lt with hz | hp
    · simp [← hz]
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (fin y hp)
    have le := bound y hp
    rw [← hr, WithTop.coe_le_coe] at le
    rw [← hr, WithTop.untopD_coe]
    exact mul_le_mul_of_nonneg_left le hp.le

/-- A certificate that the first action and all reachable continuations
were chosen by minimizing the Bellman expression. -/
def greedy (d : Model X A Y) (b : Belief X) {n : ℕ} (p : Policy Y A n) : Prop :=
  match p with
  | .stop => d.terminal b
  | .act (n := k) u branch => d.admissible b u ∧
      d.value (k+1) b = d.step b u (d.value k) ∧
      ∀ y, 0 < d.prob b u y → greedy d (d.update b u y) (branch y)

private def fill (u : A) : (n : ℕ) → Policy Y A n
  | 0 => .stop
  | n+1 => .act u (fun _ => fill u n)

theorem exists_greedy (n : ℕ) (fin : d.value n b ≠ ⊤) :
    ∃ p : Policy Y A n, d.greedy b p := by
  classical
  induction n generalizing b with
  | zero =>
    refine ⟨.stop, ?_⟩
    change d.terminal b
    by_contra ht
    exact fin (by rw [value, ite_eq_right ht])
  | succ n ih =>
    have ne : (d.actions b).Nonempty :=
      nonempty_iff_ne_empty.mpr fun he => fin (d.empty_actions b n he)
    obtain ⟨u, hu, eq⟩ := (d.actions b).exists_mem_eq_inf ne (fun u => d.step b u (d.value n))
    have opt : d.value (n+1) b = d.step b u (d.value n) := by rw [value]; exact eq
    rw [opt, step_finite] at fin
    have plans (y : Y) (hy : 0 < d.prob b u y) :=
      ih (d.update b u y) (fin y hy)
    let branch (y : Y) : Policy Y A n :=
      if hy : 0 < d.prob b u y then (plans y hy).choose else fill u n
    refine ⟨.act u branch, (d.mem_actions b u).mp hu, opt, fun y hy => ?_⟩
    simpa only [branch, dite_eq_left hy] using (plans y hy).choose_spec

theorem greedy_optimal {n : ℕ} (p : Policy Y A n) (h : d.greedy b p) :
    d.feasible b p ∧ d.value n b = ↑(d.expected b p) := by
  induction p generalizing b with
  | stop =>
    change d.terminal b at h
    exact ⟨(d.feasible_stop b).mpr h, by rw [value, ite_eq_left h, expected_stop]⟩
  | @act n u branch ih =>
    obtain ⟨safe, opt, cont⟩ := h
    have sub (y : Y) (hy : 0 < d.prob b u y) :=
      ih y (d.update b u y) (cont y hy)
    refine ⟨(d.feasible_act b u branch).mpr ⟨safe, fun y hy => (sub y hy).1⟩, ?_⟩
    rw [opt, expected_act]
    exact d.step_eq b u (d.value n) (fun y => d.expected (d.update b u y) (branch y))
      (fun y hy => (sub y hy).2)

/-- Theorem 21.5. A finite value is attained by a causal tree of
minimizers and is a lower bound for all feasible causal trees. -/
theorem bellman (n : ℕ) (fin : d.value n b ≠ ⊤) :
    ∃ p : Policy Y A n, d.greedy b p ∧ d.feasible b p ∧
      d.value n b = ↑(d.expected b p) ∧
      ∀ q : Policy Y A n, d.feasible b q → d.expected b p ≤ d.expected b q := by
  obtain ⟨p, hp⟩ := d.exists_greedy b n fin
  obtain ⟨ok, eq⟩ := d.greedy_optimal b p hp
  refine ⟨p, hp, ok, eq, fun q hq => WithTop.coe_le_coe.mp ?_⟩
  rw [← eq]
  exact d.value_le_expected b q hq

theorem infinite_iff (n : ℕ) :
    d.value n b = ⊤ ↔ ¬ ∃ p : Policy Y A n, d.feasible b p := by
  constructor
  · rintro h ⟨p, hp⟩
    exact ((d.value_le_expected b p hp).trans_lt (WithTop.coe_lt_top _)).ne h
  · intro no
    by_contra fin
    obtain ⟨p, _, ok, _⟩ := d.bellman b n fin
    exact no ⟨p, ok⟩

end Model

def point {X : Type*} [Fintype X] [DecidableEq X] (x : X) : Belief X where
  mass z := if z = x then 1 else 0
  nonneg z := by split <;> simp
  total := by simp

namespace Reservoir

/-- State 4 records overflow. The two available actions are waiting
(false) and measuring perfectly (true). Neither compensates the inflow. -/
def tank : Model (Fin 5) Bool (Fin 5) where
  transition x _ := point ⟨min 4 (x.val + 1), Nat.lt_succ_of_le (min_le_left _ _)⟩
  sensor measure z := point (if measure then z else 0)
  allowed _ _ := True
  visits x _ z := z = x
  safe z := z.val ≤ 3
  cost _ _ := 0
  terminal _ := True
  finalCost _ := 0

theorem perfect (z : Fin 5) : tank.sensor true z = point z := rfl

theorem overflow (a : Bool) : ¬ tank.contract 3 a := by
  intro h
  have bad := h.2.2 4 (Or.inr (show (0 : ℝ) < 1 from zero_lt_one))
  exact (by decide : ¬ (4 : Fin 5).val ≤ 3) bad

/-- Example 21.6. Even arbitrarily small positive mass at level 3
rules out both actions at every positive horizon. -/
theorem wait_or_measure (b : Belief (Fin 5)) (h : 0 < b.mass 3) (n : ℕ) :
    tank.actions b = ∅ ∧ tank.value (n+1) b = ⊤ := by
  have empty : tank.actions b = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun a ha => ?_
    exact overflow a (((tank.mem_actions b a).mp ha) 3 h)
  exact ⟨empty, tank.empty_actions b n empty⟩

theorem full (n : ℕ) : tank.value (n+1) (point 3) = ⊤ :=
  (wait_or_measure _ (show (0 : ℝ) < 1 from zero_lt_one) n).2

/-- Starting at 2, one step is possible but no two-step policy works.
Checking only the current action would miss the second constraint. -/
theorem one_step_only :
    tank.value 1 (point 2) ≠ ⊤ ∧ tank.value 2 (point 2) = ⊤ := by
  constructor
  · intro h
    apply (tank.infinite_iff _ _).mp h
    refine ⟨.act false (fun _ => .stop), fun x hx => ?_⟩
    have eq : x = 2 := by by_contra hn; simp [point, hn] at hx
    subst x
    have safe : tank.safe 2 := by change (2 : Fin 5).val ≤ 3; decide
    refine ⟨⟨trivial, safe, ?_⟩, fun _ _ _ _ => trivial⟩
    rintro z (rfl | hz)
    · exact safe
    · change 0 < (point (3 : Fin 5)).mass z at hz
      have eq : z = 3 := by by_contra hn; simp [point, hn] at hz
      subst z
      change (3 : Fin 5).val ≤ 3
      decide
  · apply (tank.infinite_iff _ _).mpr
    rintro ⟨p, hp⟩
    cases p with
    | act u branch =>
      have first := hp 2 (show (0 : ℝ) < 1 from zero_lt_one)
      let y : Fin 5 := if u then 3 else 0
      have hy : 0 < (tank.sensor u 3).mass y := by
        change 0 < (point y).mass y
        simp [point]
      have second := first.2 3 (show (0 : ℝ) < 1 from zero_lt_one) y hy
      cases eq : branch y with
      | act v next =>
        rw [eq] at second
        exact overflow v second.1

end Reservoir
end TST.Sequential
