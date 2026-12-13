module

public import TST.Recovery
public import TST.PartialInformation
public import TST.Decision
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace TST.Chapter24
open Viability

/-- §24.2. Only states 1 and 2 allow drift (true) instead of return (false). -/
def game : Game (Fin 8) Bool where
  moves x := if x = 1 ∨ x = 2 then {false, true} else {false}
  outcomes x u := ![{0}, {if u then 2 else 0}, {if u then 3 else 1},
    {2, 4}, {7}, {5}, {5, 7}, {7}] x
  moves_nonempty := by decide
  outcomes_nonempty := by decide

def safe : Finset (Fin 8) := {0, 1, 2, 3, 4, 5, 6}
def target : Finset (Fin 8) := {0}

theorem first_kernel : kernelAt game safe 1 = {0, 1, 2, 3, 5} := by
  change pre game safe safe = _
  decide

theorem stable_kernel (n : ℕ) : kernelAt game safe (n + 2) = {0, 1, 2, 5} := by
  induction n with
  | zero =>
    change pre game safe (kernelAt game safe 1) = _
    rw [first_kernel]
    decide
  | succ n ih =>
    change pre game safe (kernelAt game safe (n + 2)) = _
    rw [ih]
    decide

theorem infinite_kernel : kernel game safe = {0, 1, 2, 5} := by
  unfold kernel
  rw [show safe.card = 7 by decide]
  exact stable_kernel 5

theorem first_recovery : layer game safe target 0 = {0} ∧
    layer game safe target 1 = {0, 1} := by
  refine ⟨rfl, ?_⟩
  change pre game safe target = _
  decide

theorem stable_recovery (n : ℕ) : layer game safe target (n + 2) = {0, 1, 2} := by
  induction n with
  | zero =>
    change pre game safe (layer game safe target 1) = _
    rw [first_recovery.2]
    decide
  | succ n ih =>
    rw [Nat.succ_add, layer, ih]
    decide

theorem safe_without_recovery : 5 ∈ kernel game safe ∧
    ∀ n, 5 ∉ layer game safe target n := by
  constructor
  · rw [infinite_kernel]
    decide
  rintro (_ | _ | n)
  · rw [first_recovery.1]
    decide
  · rw [first_recovery.2]
    decide
  · rw [stable_recovery]
    decide

theorem no_recovery_plan (n : ℕ) : ¬ ∃ p : Plan game n 5, HitsBy game safe target p := by
  rw [← recovery_iff_hitsBy game safe target (by decide)]
  exact safe_without_recovery.2 n

open PartialInformation

/-- A command succeeds precisely when it matches the hidden state. -/
def hidden : OneStep Bool Bool (fun _ => Bool) (fun _ => Unit) where
  allowed _ := Set.univ
  disturbances _ _ := Set.univ
  next x u _ := decide (u = x)
  target _ := {true}

theorem hidden_commands : (∀ x, safeActions hidden x = {x}) ∧
    commonActions Set.univ (safeActions hidden) = ∅ := by
  have hx (x : Bool) : safeActions hidden x = {x} := by
    ext u
    simp [safeActions, hidden]
  refine ⟨hx, ?_⟩
  ext u
  cases u <;> simp [commonActions, hx, Bool.forall_bool]

noncomputable section
open Decision

/-- §24.3. A deterministic observation of one of two independent fair bits. -/
def reveal (z : Bool × Bool → Bool) : Experiment (Bool × Bool) Bool where
  prior _ := 1/4
  likelihood m y := if z m = y then 1 else 0
  prior_nonneg := by intros; norm_num
  prior_sum := by norm_num [Fintype.sum_prod_type, Fintype.sum_bool]
  likelihood_nonneg := by intros; split <;> norm_num
  likelihood_sum := by intro m; cases z m <;> simp

def loss (m : Bool × Bool) (a : Bool) := errorLoss m.1 a

theorem equal_information : (reveal Prod.fst).information = Real.log 2 ∧
    (reveal Prod.snd).information = Real.log 2 := by
  constructor <;> rw [Experiment.information_likelihood] <;>
    norm_num [Experiment.joint, Experiment.predictive, reveal,
      Fintype.sum_prod_type, Fintype.sum_bool] <;> ring

theorem prior_cost (z : Bool × Bool → Bool) : value loss (reveal z).prior = 1/2 := by
  refine le_antisymm ((value_le _ _ false).trans ?_) (Finset.le_inf' _ _ fun b _ => ?_)
  · norm_num [risk, loss, errorLoss, reveal, Fintype.sum_prod_type, Fintype.sum_bool]
  · cases b <;> norm_num [risk, loss, errorLoss, reveal, Fintype.sum_prod_type, Fintype.sum_bool]

theorem posterior_costs (y : Bool) :
    value loss ((reveal Prod.fst).posterior y) = 0 ∧
    value loss ((reveal Prod.snd).posterior y) = 1/2 := by
  constructor <;>
    refine le_antisymm ((value_le _ _ y).trans ?_) (Finset.le_inf' _ _ fun b _ => ?_)
  all_goals
    try cases b
  all_goals cases y <;> norm_num [risk, loss, errorLoss, Experiment.posterior,
    Experiment.predictive, Experiment.joint, reveal, Fintype.sum_prod_type, Fintype.sum_bool]

theorem decision_gains : voi loss (reveal Prod.snd) = 0 ∧
    voi loss (reveal Prod.fst) = 1/2 ∧ voi loss (reveal Prod.fst) - 0.1 = 0.4 := by
  simp only [voi, prior_cost, Fintype.sum_bool, (posterior_costs _).1, (posterior_costs _).2]
  norm_num [Experiment.predictive, Experiment.joint, reveal, Fintype.sum_prod_type, Fintype.sum_bool]

theorem quotient_by_first (m n : Bool × Bool) :
    costEquiv loss (fun _ => Set.univ) m n ↔ m.1 = n.1 := by
  simp only [costEquiv, true_and, eq_self]
  constructor
  · intro h
    have e := congrFun h m.1
    by_contra hn
    simp [loss, errorLoss, Ne.symm hn] at e
  · intro h
    funext a
    simp [loss, h]

/-- Changing the task to predicting the second bit splits a previous class. -/
theorem quotient_depends_on_task :
    costEquiv loss (fun _ => Set.univ) (false, false) (false, true) ∧
    ¬ costEquiv (fun m : Bool × Bool => errorLoss m.2)
      (fun _ => Set.univ) (false, false) (false, true) := by
  refine ⟨(quotient_by_first _ _).mpr rfl, fun h => ?_⟩
  have e := congrFun h.2 false
  simp [errorLoss] at e

end
end TST.Chapter24
