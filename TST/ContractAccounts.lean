module

public import TST.ContractSignature
public import TST.StockAccounting

@[expose] public section
noncomputable section
namespace TST.Contract
open Balance

/-- §25.3. Times range over the agreed horizon, starting at ⊥. The two
monotone registers include all gross flows and jumps in the chosen units.
The volume on (a,b] is a difference of cumulative readings. -/
structure Ledger (J T : Type*) [Preorder T] [OrderBot T] where
  stock : J → T → ℝ
  input : J → T → ℝ
  resolved : J → T → ℝ
  input_mono : ∀ j, Monotone (input j)
  resolved_mono : ∀ j, Monotone (resolved j)
  balance : ∀ j t, stock j t - stock j ⊥ =
    (input j t - input j ⊥) - (resolved j t - resolved j ⊥)

namespace Ledger
variable {J T : Type*} [Preorder T] [OrderBot T]

/-- The contract discloses only the initial stock and cumulative registers. -/
def readings (L : Ledger J T) := (fun j => L.stock j ⊥, L.input, L.resolved)

def window (L : Ledger J T) (j : J) {a b : T} (ab : a ≤ b) : Window where
  input := L.input j b - L.input j a
  resolved := L.resolved j b - L.resolved j a
  delta := L.stock j b - L.stock j a
  input_nonneg := sub_nonneg.mpr (L.input_mono j ab)
  resolved_nonneg := sub_nonneg.mpr (L.resolved_mono j ab)
  balance := by linarith [L.balance j a, L.balance j b]

variable {L R : Ledger J T}

/-- Proposition 25.4. The full stock trajectory follows from the balance,
without observing any stock other than its initial value. -/
theorem stock_eq (h : Exact readings L R) : L.stock = R.stock := by
  obtain ⟨init, hin, hout⟩ := (show (fun j => L.stock j ⊥) = (fun j => R.stock j ⊥) ∧
      L.input = R.input ∧ L.resolved = R.resolved by
    simpa only [Exact, readings, Prod.mk.injEq] using h)
  funext j t
  have bal := L.balance j t
  rw [hin, hout, show L.stock j ⊥ = R.stock j ⊥ from congrFun init j] at bal
  exact sub_left_inj.mp (bal.trans (R.balance j t).symm)

/-- Only the accounting records are identified, not the underlying systems. -/
theorem readings_complete : Complete (id : Ledger J T → Ledger J T) readings := by
  intro L R
  change Exact readings L R ↔ L = R
  constructor
  · intro h
    have hs := stock_eq h
    have hi : L.input = R.input := congrArg (fun p => p.2.1) h
    have hr : L.resolved = R.resolved := congrArg (fun p => p.2.2) h
    cases L
    cases R
    congr
  · exact congrArg readings

theorem window_eq (h : Exact readings L R) (j : J) {a b : T} (ab : a ≤ b) :
    L.window j ab = R.window j ab := by
  have e : L = R := (readings_complete L R).mp h
  rw [e]

/-- Equality in Ratio preserves finite values, inactivity and positive infinity. -/
theorem alpha_eq (h : Exact readings L R) (j : J) {a b : T} (ab : a ≤ b) :
    (L.window j ab).ratio = (R.window j ab).ratio :=
  congrArg Window.ratio (window_eq h j ab)

theorem finite_alpha (h : Exact readings L R) (j : J) {a b : T} (ab : a ≤ b)
    (pos : 0 < (L.window j ab).resolved) :
    (R.window j ab).ratio =
      .finite ((L.window j ab).input / (L.window j ab).resolved) :=
  (alpha_eq h j ab).symm.trans (finite_ratio _ pos)

/-- A04 uses a positive, time-independent capacity for each stock. -/
abbrev Capacity (J : Type*) := J → {c : ℝ // 0 < c}

def load (L : Ledger J T) (C : Capacity J) (j : J) (t : T) := L.stock j t / (C j).val

def exposure (L : Ledger J T) (C : Capacity J) (j : J) {a b : T} (ab : a ≤ b) :=
  (L.window j ab).resolved / (C j).val

theorem capacity_indicators (h : Exact readings L R) {C D : Capacity J} (cap : C = D) :
    L.load C = R.load D ∧
    ∀ j {a b : T} (ab : a ≤ b), L.exposure C j ab = R.exposure D j ab := by
  subst D
  constructor
  · funext j t
    rw [load, load, stock_eq h]
  · intro j a b ab
    rw [exposure, exposure, window_eq h]

/-- A common guard may depend on several channels at once, but only
through the preserved ledger and capacities. -/
theorem guard_eq {B : Type*} (g : Ledger J T → Capacity J → B)
    (h : Exact readings L R) {C D : Capacity J} (cap : C = D) : g L C = g R D :=
  congrArg₂ g ((readings_complete L R).mp h) cap

end Ledger

/-- Two gross-flow pairs with the same initial and final stocks can have
different finite ratios. The common initial stock is arbitrary. -/
theorem stock_alone_fails (s : ℝ) :
    let w : Window := ⟨2, 1, 1, by norm_num, by norm_num, by norm_num⟩
    let v : Window := ⟨101, 100, 1, by norm_num, by norm_num, by norm_num⟩
    s + w.delta = s + v.delta ∧ w.ratio ≠ v.ratio := by
  norm_num [Window.ratio]

theorem alpha_alone_fails :
    let w : Window := ⟨2, 1, 1, by norm_num, by norm_num, by norm_num⟩
    let v : Window := ⟨20, 10, 10, by norm_num, by norm_num, by norm_num⟩
    w.ratio = v.ratio ∧ w.delta ≠ v.delta := by
  norm_num [Window.ratio]

end TST.Contract
