module

public import Mathlib.Data.Fintype.Prod
public import TST.V10.ProfileGame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Granularity
open Finset
open scoped Classical

open SafetyGame Profiles

/-! 8.1. The information state X includes obligations, resources and unfinished work.
A transition includes its entire intermediate trace, not just its endpoints. -/
variable {M X A O : Type*}

structure Switch (M X A O : Type*) where
  legal : M → X → M → A → Prop
  possible : M → X → M → A → O → Prop
  live : ∀ m x n a, legal m x n a → ∃ o, possible m x n a o
  traceOK : M → X → M → A → O → Prop
  update : M → X → M → A → O → X

def switching (s : Switch M X A O) : Game (M × X) (M × A) O where
  allowed := Set.univ
  legal z u := s.legal z.1 z.2 u.1 u.2
  possible z u := s.possible z.1 z.2 u.1 u.2
  nonempty z u := s.live z.1 z.2 u.1 u.2
  safe z u := s.traceOK z.1 z.2 u.1 u.2
  next z u o := (u.1,s.update z.1 z.2 u.1 u.2 o)

theorem conservation [Fintype M] [Fintype X] [Nonempty M] [Nonempty A]
    (s : Switch M X A O) (z : M × X) :
    (∃ n ≤ Fintype.card (M × X), (switching s).layer n = (switching s).kernel) ∧
    ((∃ π, ∀ n, (switching s).survives π n [] z) ↔ z ∈ (switching s).kernel) ∧
    ∃ f : M × X → M × A, ∀ y ∈ (switching s).kernel,
      (switching s).legal y (f y) ∧ ∀ o, (switching s).possible y (f y) o →
      (switching s).safe y (f y) o ∧
        (switching s).next y (f y) o ∈ (switching s).kernel :=
  Trust.conservation (switching s) z

/-! 8.2. The mode selector is arbitrary and may change its mind at every step.
All permitted profiles are compared to the same invariant. -/
variable {I J : Type*} [Fintype X] [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem uniform_switch (ref : System X I) (sys : M → System X J)
    (W : Set X) (allow : X → M → Prop) {k e L : ℕ} (hL : k + e < L)
    (inv : W ⊆ (game ref (k+e)).step W)
    (bound : ∀ x ∈ W, ∀ m, allow x m →
      closedBound L (ref.rows x) ((sys m).rows x) e) :
    ∃ f : X → M → J, ∀ x ∈ W, ∀ m, allow x m →
      ∀ o, (sys m).rows x (f x m) o ≤ k → o ≠ none ∧ o.getD x ∈ W := by
  have act (x : X) (m : M) : ∃ a : J, x ∈ W → allow x m →
      ∀ o, (sys m).rows x a o ≤ k → o ≠ none ∧ o.getD x ∈ W := by
    by_cases h : x ∈ W ∧ allow x m
    · have good := (predecessor ref W x hL).mp (inv h.1)
      have := bound x h.1 m h.2 W
      obtain ⟨_,a,_,ok⟩ := (predecessor (sys m) W x (show k < L by omega)).mpr (by omega)
      exact ⟨a,fun _ _ => ok⟩
    exact ⟨Classical.arbitrary J,fun hx hm => (h ⟨hx,hm⟩).elim⟩
  choose f hf using act
  exact ⟨f,fun x hx m => hf x m hx⟩

omit [Fintype X] [Fintype J] [Nonempty J] in
/-- Iteration along any interleaving, even one chosen from the past. No
loss is charged a second time when the reference invariant has been restored. -/
theorem interleaving (sys : M → System X J) (allow : X → M → Prop)
    (W : Set X) (k : ℕ) (f : X → M → J)
    (cert : ∀ x ∈ W, ∀ m, allow x m →
      ∀ o, (sys m).rows x (f x m) o ≤ k → o ≠ none ∧ o.getD x ∈ W)
    (mode : ℕ → M) (out : ℕ → Option X) (state : ℕ → X)
    (start : state 0 ∈ W) (legal : ∀ i, allow (state i) (mode i))
    (run : ∀ i, (sys (mode i)).rows (state i) (f (state i) (mode i)) (out i) ≤ k)
    (step : ∀ i, state (i+1) = (out i).getD (state i)) :
    ∀ i, state i ∈ W ∧ out i ≠ none := by
  have inv (i : ℕ) : state i ∈ W := by
    induction i with
    | zero => exact start
    | succ i ih =>
      rw [step]
      exact (cert _ ih _ (legal i) _ (run i)).2
  exact fun i => ⟨inv i,(cert _ (inv i) _ (legal i) _ (run i)).1⟩

/-! 8.3. Cell indices may overlap. The local index type can depend on the message. -/
variable [Nonempty X] {Y : Type*} [Fintype Y] [Nonempty Y]
  {B : Y → Type*} [∀ y, Fintype (B y)] [∀ y, Nonempty (B y)]
  (r : X → I → ℕ) (cell : ∀ y, B y → X)

def blind := high fun a => low fun x => r x a
def informed := low fun y => high fun a => low fun b => r (cell y b) a

omit [Fintype X] [Nonempty X] in
theorem table (k : ℕ) :
    k ≤ informed r cell ↔ ∃ f : Y → I, ∀ y b, k ≤ r (cell y b) (f y) := by
  constructor
  · intro h
    choose f hf using fun y => high_at fun a => low fun b => r (cell y b) a
    refine ⟨f,fun y b => ?_⟩
    have le := h.trans (low_le _ y)
    rw [hf y] at le
    exact le.trans (low_le _ b)
  · rintro ⟨f,h⟩
    exact low_ge _ fun y => (low_ge _ (h y)).trans (le_high (fun a => low fun b => r (cell y b) a) (f y))

theorem conditional_gain : blind r ≤ informed r cell := by
  obtain ⟨a,ha⟩ := high_at fun a => low fun x => r x a
  apply (table r cell _).mpr
  exact ⟨fun _ => a,fun y b => ha.trans_le (low_le _ (cell y b))⟩

omit [Fintype X] [Nonempty X] in
theorem refine_gain {Z : Type*} [Fintype Z] [Nonempty Z]
    {C : Z → Type*} [∀ z, Fintype (C z)] [∀ z, Nonempty (C z)]
    (fine : ∀ z, C z → X)
    (sub : ∀ z, ∃ y, ∀ c, ∃ b, cell y b = fine z c) :
    informed r cell ≤ informed r fine := by
  choose g hg using sub
  obtain ⟨f,hf⟩ := (table r cell _).mp le_rfl
  apply (table r fine _).mpr
  refine ⟨fun z => f (g z),fun z c => ?_⟩
  obtain ⟨b,hb⟩ := hg z c
  rw [← hb]
  exact hf _ _

theorem decisive (k : ℕ) :
    (¬ ∃ a, ∀ x, k < r x a) ∧ (∃ f : Y → I, ∀ y b, k < r (cell y b) (f y)) ↔
      blind r ≤ k ∧ k < informed r cell := by
  have h : (∃ a, ∀ x, k < r x a) ↔ k < blind r := by
    constructor
    · rintro ⟨a,ha⟩
      exact (low_ge _ (n := k+1) ha).trans (le_high (fun i => low fun x => r x i) a)
    · intro h
      obtain ⟨a,ha⟩ := high_at fun a => low fun x => r x a
      exact ⟨a,fun x => lt_of_lt_of_le h (ha.trans_le (low_le _ x))⟩
  rw [h,not_lt]
  exact and_congr_right fun _ => (table r cell (k+1)).symm

end TST.V10.Granularity
