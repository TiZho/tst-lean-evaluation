module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Block
open Finset
open scoped Classical

/-! 8.6–7. True denotes detailed mode. The compulsory contiguous block
costs B (b times d). n counts ordinary lots, not total lots. Menus are
indexed in reverse chronological order by the remaining ordinary lots. -/

structure Tariff where
  s : ℝ
  d : ℝ
  up : ℝ
  down : ℝ
  rising : s ≤ d
  enter : 0 ≤ up
  exit : 0 ≤ down

variable (p : Tariff)

def fee (i j : Bool) : ℝ :=
  if i then (if j then 0 else p.down) else (if j then p.up else 0)

def tail (init : Bool) : Bool → List Bool → ℝ
  | prev, [] => fee p prev init
  | prev, m::ms => fee p prev m + (if m then p.d else p.s) + tail init m ms

theorem steady (m : Bool) (n : ℕ) :
    tail p m m (List.replicate n m) = n * (if m then p.d else p.s) := by
  induction n with
  | zero => cases m <;> simp [tail,fee]
  | succ n ih =>
    rw [List.replicate_succ,tail,ih]
    cases m <;> simp [fee,add_mul,add_comm]

/-- One decision before the signal. The menu specifies the mode and price
on a miss, and the surcharge on a hit (which always requires detail). -/
abbrev Menu := ℕ → Bool → ℝ → ℝ → Prop

def guarantees (B : ℝ) (menu : Menu) (init : Bool) : ℕ → Bool → ℝ → Prop
  | 0, prev, R => fee p prev true + B + fee p true init ≤ R
  | n+1, prev, R => ∃ m c h, menu n m c h ∧
      (∃ ms : List Bool, ms.length = n+1 ∧
        fee p prev true + B + h + tail p init true ms ≤ R) ∧
      guarantees B menu init n m (R - (fee p prev m + c))

def budgets (B : ℝ) (menu : Menu) (n : ℕ) : Set ℝ :=
  {R | ∃ init, guarantees p B menu init n init R}

def ordinary (q : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, (p.s + q i)

variable {B : ℝ} {menu : Menu} {q : ℕ → ℝ}

theorem all_detail (always : ∀ i, menu i true p.d 0) (n : ℕ) (R : ℝ)
    (le : B+n*p.d ≤ R) : guarantees p B menu true n true R := by
  induction n generalizing R with
  | zero => simpa [guarantees,fee] using le
  | succ n ih =>
    refine ⟨true,p.d,0,always n,⟨List.replicate (n+1) true,by simp,?_⟩,ih _ ?_⟩
    · rw [steady]
      simpa [fee] using le
    simp [fee]
    rw [Nat.cast_succ,add_mul] at le
    linarith

theorem track (cheap : ∀ i, ∃ h, menu i false (p.s+q i) h ∧ h ≤ q i)
    (pos : ∀ i, 0 ≤ q i) (n : ℕ) (R : ℝ)
    (le : B+ordinary p q n+p.up+p.down ≤ R) :
    guarantees p B menu false n false R := by
  induction n generalizing R with
  | zero => simpa [guarantees,fee,ordinary,add_comm,add_assoc,add_left_comm] using le
  | succ n ih =>
    obtain ⟨h,ok,hh⟩ := cheap n
    have step : ordinary p q (n+1) = ordinary p q n + (p.s + q n) := sum_range_succ _ _
    rw [step] at le
    refine ⟨false,_,h,ok,⟨false :: List.replicate n false,by simp,?_⟩,ih _ ?_⟩
    · have lo : n*p.s ≤ ordinary p q n := by
        calc
          _ = ∑ _i ∈ range n, p.s := by simp
          _ ≤ _ := sum_le_sum fun i _ => le_add_of_nonneg_right (pos i)
      rw [tail,steady]
      simp [fee]
      linarith
    simp [fee]
    linarith

/-- On the latest start, a run either stays detailed or visits simplified
mode. In the latter case it must reach detail again before the block. -/
theorem late (floorCost : ∀ i m c h, menu i m c h →
    (if m then p.d else p.s+q i) ≤ c) (cap : ∀ i, p.s+q i ≤ p.d)
    (init : Bool) (n : ℕ) (prev : Bool) (R : ℝ)
    (g : guarantees p B menu init n prev R) :
    fee p prev true + n*p.d + B + fee p true init ≤ R ∨
    fee p prev false + ordinary p q n + p.up + B + fee p true init ≤ R := by
  induction n generalizing prev R with
  | zero => exact Or.inl (by simpa [guarantees] using g)
  | succ n ih =>
    obtain ⟨m,c,h,ok,_,next⟩ := g
    have bound := floorCost n m c h ok
    have lo : ordinary p q n ≤ n*p.d := by
      calc
        _ ≤ ∑ _i ∈ range n, p.d := sum_le_sum fun i _ => cap i
        _ = _ := by simp
    have step : ordinary p q (n+1) = ordinary p q n + (p.s+q n) := sum_range_succ _ _
    rw [step,Nat.cast_succ,add_mul]
    specialize ih m _ next
    cases m
    · right
      simp only [fee, Bool.false_eq_true,ite_false,ite_true] at ih bound ⊢
      rcases ih with a|a <;> linarith
    · rcases ih with a|a
      · left
        simp [fee] at a bound ⊢
        linarith
      right
      cases prev <;> simp [fee] at a bound ⊢ <;>
        linarith [p.enter,p.exit,cap n]

theorem lower (floorCost : ∀ i m c h, menu i m c h →
    (if m then p.d else p.s+q i) ≤ c) (cap : ∀ i, p.s+q i ≤ p.d)
    {n : ℕ} {R : ℝ} (g : R ∈ budgets p B menu n) :
    min (B+n*p.d) (B+ordinary p q n+p.up+p.down) ≤ R := by
  obtain ⟨init,h⟩ := g
  rcases late p floorCost cap init n init R h with le|le
  · apply min_le_of_left_le
    cases init <;> simp [fee] at le <;> linarith [p.enter,p.exit]
  apply min_le_of_right_le
  cases init <;> simp [fee] at le <;> linarith

theorem optimum (always : ∀ i, menu i true p.d 0)
    (cheap : ∀ i, ∃ h, menu i false (p.s+q i) h ∧ h ≤ q i)
    (floorCost : ∀ i m c h, menu i m c h → (if m then p.d else p.s+q i) ≤ c)
    (pos : ∀ i, 0 ≤ q i) (cap : ∀ i, p.s+q i ≤ p.d) (B : ℝ) (n : ℕ) :
    IsLeast (budgets p B menu n)
      (min (B+n*p.d) (B+ordinary p q n+p.up+p.down)) := by
  refine ⟨?_,fun _ h => lower p floorCost cap h⟩
  rcases le_total (B+n*p.d) (B+ordinary p q n+p.up+p.down) with h|h
  · rw [min_eq_left h]
    exact ⟨true,all_detail p always n _ le_rfl⟩
  rw [min_eq_right h]
  exact ⟨false,track p cheap pos n _ le_rfl⟩

end TST.V10.Block
