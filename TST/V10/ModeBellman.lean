module

public import TST.V10.SafetyGame
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ModeCost
open Finset
open scoped Classical

/-! 8.8. The clock may be included in X. At each step the decision can depend
on the entire history of observable states. Illegal or unsafe choices cost top. -/
open SafetyGame
variable {X A O : Type*} [Fintype O] (g : Game X A O)
  (c : X → A → O → ℝ) (final : X → WithTop ℝ)

def branch (x : X) (a : A) (V : X → WithTop ℝ) : WithTop ℝ :=
  if h : x ∈ g.allowed ∧ g.legal x a ∧ ∀ o, g.possible x a o → g.safe x a o then
    (univ.filter (g.possible x a)).sup'
      (by obtain ⟨o,ho⟩ := g.nonempty x a h.2.1; exact ⟨o,mem_filter.mpr ⟨mem_univ _,ho⟩⟩)
      fun o => (c x a o : WithTop ℝ) + V (g.next x a o)
  else ⊤

theorem branch_mono (x : X) (a : A) {V W : X → WithTop ℝ} (le : ∀ y, V y ≤ W y) :
    branch g c x a V ≤ branch g c x a W := by
  unfold branch
  split
  · apply sup'_le
    intro o ho
    exact (add_le_add_right (le _) _).trans (le_sup'
      (fun z => (c x a z : WithTop ℝ) + W (g.next x a z)) ho)
  exact le_rfl

abbrev Rule (X A : Type*) := ℕ → List X → X → A

def price (π : Rule X A) : ℕ → List X → X → WithTop ℝ
  | 0, _, x => final x
  | n+1, past, x => branch g c x (π n past x) (price π n (x::past))

/-- Admissibility is defined independently of the numerical optimization. -/
def keeps (π : Rule X A) : ℕ → List X → X → Prop
  | 0, _, x => final x ≠ ⊤
  | n+1, past, x => x ∈ g.allowed ∧ g.legal x (π n past x) ∧
      ∀ o, g.possible x (π n past x) o → g.safe x (π n past x) o ∧
        keeps π n (x::past) (g.next x (π n past x) o)

theorem finite_price (π : Rule X A) (n : ℕ) (past : List X) (x : X) :
    price g c final π n past x ≠ ⊤ ↔ keeps g final π n past x := by
  induction n generalizing past x with
  | zero => rfl
  | succ n ih =>
    rw [price,keeps,branch]
    split
    · rename_i h
      constructor
      · intro finite
        refine ⟨h.1,h.2.1,fun o ho => ⟨h.2.2 o ho,(ih _ _).mp ?_⟩⟩
        intro bad
        apply finite
        apply top_unique
        have le := le_sup' (s := univ.filter (g.possible x (π n past x)))
          (fun z => (c x (π n past x) z : WithTop ℝ) +
            price g c final π n (x::past) (g.next x (π n past x) z))
          (mem_filter.mpr ⟨mem_univ o,ho⟩)
        simpa only [bad,WithTop.add_top] using le
      · rintro ⟨_,_,ok⟩
        obtain ⟨o,ho,eq⟩ := exists_mem_eq_sup'
          (show (univ.filter (g.possible x (π n past x))).Nonempty from by
            obtain ⟨o,ho⟩ := g.nonempty x _ h.2.1
            exact ⟨o,mem_filter.mpr ⟨mem_univ _,ho⟩⟩)
          (fun z => (c x (π n past x) z : WithTop ℝ) +
            price g c final π n (x::past) (g.next x (π n past x) z))
        rw [eq]
        exact WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top,
          (ih _ _).mpr (ok o (mem_filter.mp ho).2).2⟩
    · rename_i h
      exact ⟨fun no => (no rfl).elim,fun ⟨ok,legal,all⟩ =>
        (h ⟨ok,legal,fun o ho => (all o ho).1⟩).elim⟩

variable [Fintype A] [Nonempty A]

def value : ℕ → X → WithTop ℝ
  | 0 => final
  | n+1 => fun x => univ.inf' univ_nonempty fun a => branch g c x a (value n)

theorem lower (π : Rule X A) (n : ℕ) (past : List X) (x : X) :
    value g c final n x ≤ price g c final π n past x := by
  induction n generalizing past x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [value,price]
    exact (inf'_le (fun a => branch g c x a (value g c final n))
      (mem_univ (π n past x))).trans (branch_mono g c _ _ (ih _))

theorem markov :
    ∃ f : ℕ → X → A, ∀ n past x,
      price g c final (fun i _ => f i) n past x = value g c final n x := by
  have pick (i : ℕ) (x : X) : ∃ a, value g c final (i+1) x =
      branch g c x a (value g c final i) := by
    obtain ⟨a,_,eq⟩ := exists_mem_eq_inf' univ_nonempty
      (fun a => branch g c x a (value g c final i))
    exact ⟨a,eq⟩
  choose f hf using pick
  refine ⟨f,fun n => ?_⟩
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro past x
    rw [price,hf n x,funext (ih (x::past))]

theorem minimax (n : ℕ) (x : X) :
    IsLeast {r | ∃ π, price g c final π n [] x = r} (value g c final n x) := by
  obtain ⟨f,h⟩ := markov g c final
  refine ⟨⟨_,h n [] x⟩,?_⟩
  rintro r ⟨π,rfl⟩
  exact lower g c final π n [] x

theorem feasible (n : ℕ) (x : X) :
    value g c final n x ≠ ⊤ ↔ ∃ π, keeps g final π n [] x := by
  constructor
  · intro h
    obtain ⟨π,eq⟩ := (minimax g c final n x).1
    exact ⟨π,(finite_price g c final π n [] x).mp (eq ▸ h)⟩
  rintro ⟨π,ok⟩ eq
  apply (finite_price g c final π n [] x).mpr ok
  exact top_unique (eq ▸ lower g c final π n [] x)

end TST.V10.ModeCost
