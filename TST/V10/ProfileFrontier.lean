module

public import TST.V10.ProfileLoss
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Profiles
open Finset
open scoped Classical

variable {I J Z : Type*} [Fintype I] [Fintype J] (A : I → Z → ℕ) (B : J → Z → ℕ)

def frontier (f : Z → ℕ) := Maximal (· ∈ Set.range A) f

theorem dominating (i : I) : ∃ f, frontier A f ∧ A i ≤ f := by
  obtain ⟨f,h,m⟩ := (Set.finite_range A).exists_le_maximal (Set.mem_range_self i)
  exact ⟨f,m,h⟩

variable [Nonempty I] [Nonempty J] [Fintype Z] [Nonempty Z]

theorem loss_zero : loss A B = 0 ↔ ∀ i, ∃ j, A i ≤ B j := by
  rw [← Nat.le_zero,loss_le]
  simp only [Nat.add_zero]
  rfl

theorem frontier_subset (h : loss A B = 0) (k : loss B A = 0)
    {f} (hf : frontier A f) : frontier B f := by
  obtain ⟨i,rfl⟩ := hf.1
  obtain ⟨j,hj⟩ := (loss_zero A B).mp h i
  obtain ⟨l,hl⟩ := (loss_zero B A).mp k j
  refine ⟨⟨j,le_antisymm (hl.trans (hf.2 (Set.mem_range_self _) (hj.trans hl))) hj⟩,?_⟩
  rintro _ ⟨m,rfl⟩ hm
  obtain ⟨p,hp⟩ := (loss_zero B A).mp k m
  exact hp.trans (hf.2 (Set.mem_range_self _) (hm.trans hp))

theorem frontier_iff :
    frontier A = frontier B ↔ loss A B = 0 ∧ loss B A = 0 := by
  constructor
  · intro eq
    constructor
    · apply (loss_zero ..).mpr
      intro i
      obtain ⟨f,hf,le⟩ := dominating A i
      rw [eq] at hf
      obtain ⟨j,rfl⟩ := hf.1
      exact ⟨j,le⟩
    · apply (loss_zero ..).mpr
      intro j
      obtain ⟨f,hf,le⟩ := dominating B j
      rw [← eq] at hf
      obtain ⟨i,rfl⟩ := hf.1
      exact ⟨i,le⟩
  rintro ⟨h,k⟩
  exact funext fun _ => propext ⟨frontier_subset A B h k,frontier_subset B A k h⟩

theorem all_contexts (L : ℕ) (ha : ∀ i z, A i z ≤ L) (hb : ∀ j z, B j z ≤ L) :
    (∀ c, (∀ z, c z ≤ L) → value L A c = value L B c) ↔ frontier A = frontier B := by
  rw [frontier_iff]
  constructor
  · intro eq
    obtain ⟨c,hc,_,ac⟩ := witness L A B ha
    obtain ⟨d,hd,_,bd⟩ := witness L B A hb
    rw [eq c hc,Nat.sub_self] at ac
    rw [eq d hd,Nat.sub_self] at bd
    exact ⟨ac.symm,bd.symm⟩
  rintro ⟨h,k⟩ c _
  exact le_antisymm (transfer L A B c 0 h.le) (transfer L B A c 0 k.le)

end TST.V10.Profiles
