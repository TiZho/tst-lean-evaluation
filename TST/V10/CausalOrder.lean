module

public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Finset.Erase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Causal
open Finset
open scoped Classical

/-! Fix one finite conflict-free configuration. The order is causal,
and a failed guard is represented by none. -/
variable {E S : Type*} [PartialOrder E] [DecidableEq E]

def Ready (a : E) (s : Finset E) := Minimal (· ∈ s) a

inductive Linear : Finset E → List E → Prop
  | nil : Linear ∅ []
  | cons {s a l} : Ready a s → Linear (s.erase a) l → Linear s (a :: l)

variable (f : E → S → Option S)

inductive Run : Finset E → S → List E → S → Prop
  | nil (x) : Run ∅ x [] x
  | cons {s a x y l z} : Ready a s → f a x = some y →
      Run (s.erase a) y l z → Run s x (a :: l) z

/-- Reachable prefix states from one fixed configuration and initial state. -/
inductive Reach (c : Finset E) (start : S) : Finset E → S → Prop
  | startAt : Reach c start c start
  | step {s a x y} : Reach c start s x → Ready a s → f a x = some y →
      Reach c start (s.erase a) y

variable {c : Finset E} {start : S}

def Exchange (c : Finset E) (start : S) :=
  ∀ (s : Finset E) (a b : E) (x y z : S), Reach f c start s x → Ready a s → Ready b s →
    a ≠ b → f a x = some y → f b y = some z → ∃ t, f b x = some t ∧ f a t = some z

theorem ready_erase {a b : E} {s : Finset E} (h : Ready a s) (ne : a ≠ b) :
    Ready a (s.erase b) :=
  ⟨mem_erase.mpr ⟨ne,h.1⟩,fun _ hy => h.2 (mem_of_mem_erase hy)⟩

theorem bring_forward (swap : Exchange f c start) {s : Finset E} {x z : S} {l : List E}
    (pre : Reach f c start s x) (run : Run f s x l z) {b : E} (hb : Ready b s) :
    ∃ t tail, f b x = some t ∧ Run f (s.erase b) t tail z := by
  induction run with
  | nil => exact (notMem_empty _ hb.1).elim
  | @cons s a x y l z ha step rest ih =>
    by_cases eq : a = b
    · subst b
      exact ⟨y,l,step,rest⟩
    obtain ⟨u,tail,bu,run⟩ := ih (.step pre ha step) (ready_erase hb (Ne.symm eq))
    obtain ⟨t,bt,at'⟩ := swap s a b x y u pre ha hb eq step bu
    rw [erase_right_comm] at run
    exact ⟨t,a::tail,bt,.cons (ready_erase ha eq) at' run⟩

theorem confluence (swap : Exchange f c start) {s : Finset E} {x z : S} {l t : List E}
    (pre : Reach f c start s x) (run : Run f s x l z) (order : Linear s t) : Run f s x t z := by
  induction order generalizing x l with
  | nil =>
    cases run with
    | nil => exact .nil _
    | cons h _ _ => exact (notMem_empty _ h.1).elim
  | cons h _ ih =>
    obtain ⟨y,tail,step,rest⟩ := bring_forward f swap pre run h
    exact .cons h step (ih (.step pre h step) rest)

theorem deterministic {s : Finset E} {x z z' : S} {l : List E}
    (h : Run f s x l z) (h' : Run f s x l z') : z = z' := by
  induction h with
  | nil => cases h'; rfl
  | cons _ e _ ih =>
    cases h' with
    | cons _ e' rest =>
      rw [e] at e'
      cases Option.some.inj e'
      exact ih rest

theorem same_continuations (swap : Exchange f c start) {s : Finset E} {x z z' : S}
    {l t : List E} (pre : Reach f c start s x) (run : Run f s x l z) (order : Linear s t)
    (other : Run f s x t z') {α : Type*} (continuations : S → α) :
    continuations z = continuations z' :=
  congrArg _ (deterministic f (confluence f swap pre run order) other)

end TST.V10.Causal
