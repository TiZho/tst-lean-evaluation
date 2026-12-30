module

public import TST.V10.CausalOrder
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Causal
open Finset
open scoped Classical

variable {E : Type*} [PartialOrder E] [DecidableEq E]

def Ideal (s I : Finset E) :=
  I ⊆ s ∧ ∀ x ∈ I, ∀ y ∈ s, y ≤ x → y ∈ I

def Prefix (s I : Finset E) :=
  ∃ l t : List E, Linear s (l ++ t) ∧ l.toFinset = I

theorem linear_exists (s : Finset E) : ∃ t, Linear s t := by
  by_cases h : s.Nonempty
  · obtain ⟨a,ha⟩ := s.exists_minimal h
    obtain ⟨l,hl⟩ := linear_exists (s.erase a)
    exact ⟨a::l,.cons ha hl⟩
  rw [not_nonempty_iff_eq_empty.mp h]
  exact ⟨[],.nil⟩
termination_by s.card
decreasing_by exact card_erase_lt_of_mem ha.1

theorem ideal_of_order {s : Finset E} (l t : List E) (ord : Linear s (l ++ t)) :
    Ideal s l.toFinset := by
  induction l generalizing s with
  | nil => simp [Ideal]
  | cons a l ih =>
    cases ord with
    | cons h tail =>
      obtain ⟨sub,down⟩ := ih tail
      rw [List.toFinset_cons]
      refine ⟨insert_subset h.1 (sub.trans (erase_subset _ _)),?_⟩
      intro x hx y hy le
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_insert.mpr (Or.inl (le_antisymm le (h.2 hy le)))
      by_cases eq : y = a
      · exact mem_insert.mpr (Or.inl eq)
      exact mem_insert_of_mem (down x hx y (mem_erase.mpr ⟨eq,hy⟩) le)

theorem realize {s I : Finset E} (h : Ideal s I) : Prefix s I := by
  by_cases ne : I.Nonempty
  · obtain ⟨a,ha⟩ := I.exists_minimal ne
    have ready : Ready a s := ⟨h.1 ha.1,fun y hy le => ha.2 (h.2 a ha.1 y hy le) le⟩
    have small : Ideal (s.erase a) (I.erase a) := by
      refine ⟨erase_subset_erase a h.1,?_⟩
      intro x hx y hy le
      exact mem_erase.mpr ⟨(mem_erase.mp hy).1,
        h.2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) le⟩
    obtain ⟨l,t,ord,eq⟩ := realize small
    exact ⟨a::l,t,.cons ready ord,by rw [List.toFinset_cons,eq,insert_erase ha.1]⟩
  obtain ⟨t,ord⟩ := linear_exists s
  exact ⟨[],t,ord,by simp [not_nonempty_iff_eq_empty.mp ne]⟩
termination_by I.card
decreasing_by exact card_erase_lt_of_mem ha.1

theorem prefix_iff (s I : Finset E) : Prefix s I ↔ Ideal s I := by
  refine ⟨?_,realize⟩
  rintro ⟨l,t,ord,rfl⟩
  exact ideal_of_order l t ord

def cuts (s : Finset E) := s.powerset.filter (Ideal s)

omit [DecidableEq E] in
theorem cuts_ne (s : Finset E) : (cuts s).Nonempty :=
  ⟨∅,by simp [cuts,Ideal]⟩

theorem mem_cuts {s I : Finset E} : I ∈ cuts s ↔ Prefix s I := by
  rw [prefix_iff,cuts,mem_filter,mem_powerset]
  exact ⟨And.right,fun h => ⟨h.1,h⟩⟩

theorem capacity (s : Finset E) (a : E → ℝ) (q B : ℝ) :
    (∀ I, Prefix s I → 0 ≤ q + ∑ e ∈ I, a e ∧ q + ∑ e ∈ I, a e ≤ B) ↔
    -(cuts s).inf' (cuts_ne s) (fun I => ∑ e ∈ I, a e) ≤ q ∧
    q + (cuts s).sup' (cuts_ne s) (fun I => ∑ e ∈ I, a e) ≤ B := by
  rw [neg_le,← le_sub_iff_add_le',le_inf'_iff,sup'_le_iff]
  simp only [mem_cuts]
  constructor
  · intro h
    exact ⟨fun I p => by linarith [(h I p).1],fun I p => by linarith [(h I p).2]⟩
  rintro ⟨lo,hi⟩ I p
  constructor <;> linarith [lo I p,hi I p]

end TST.V10.Causal
