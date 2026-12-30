module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Profiles
open Finset
open scoped Classical

/-! Note 07. Indices name executable rules. A single index covers all ports. -/

variable {I J Z : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [Fintype Z] [Nonempty Z]

def low (f : I → ℕ) := univ.inf' univ_nonempty f
def high (f : I → ℕ) := univ.sup' univ_nonempty f

theorem low_le (f : I → ℕ) (i : I) : low f ≤ f i := inf'_le f (mem_univ i)
theorem le_high (f : I → ℕ) (i : I) : f i ≤ high f := le_sup' f (mem_univ i)

theorem low_at (f : I → ℕ) : ∃ i, low f = f i := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_inf' univ_nonempty f
  exact ⟨i,h⟩

theorem high_at (f : I → ℕ) : ∃ i, high f = f i := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨i,h⟩

theorem low_ge (f : I → ℕ) {n : ℕ} (h : ∀ i, n ≤ f i) : n ≤ low f :=
  le_inf' _ _ (fun i _ => h i)

theorem high_le (f : I → ℕ) {n : ℕ} (h : ∀ i, f i ≤ n) : high f ≤ n :=
  sup'_le _ _ (fun i _ => h i)

variable (L : ℕ) (A : I → Z → ℕ) (B : J → Z → ℕ)

def score (a c : Z → ℕ) := low fun z => min L (a z + c z)
def value (c : Z → ℕ) := high fun i => score L (A i) c
def penalty (i : I) := low fun j => high fun z => A i z - B j z
def loss := high (penalty A B)

theorem loss_le (e : ℕ) :
    loss A B ≤ e ↔ ∀ i, ∃ j, ∀ z, A i z ≤ B j z + e := by
  constructor
  · intro h i
    obtain ⟨j,hj⟩ := low_at fun j => high fun z => A i z - B j z
    refine ⟨j,fun z => ?_⟩
    have le := (le_high (penalty A B) i).trans h
    unfold penalty at le
    rw [hj] at le
    exact Nat.sub_le_iff_le_add'.mp ((le_high _ z).trans le)
  · intro h
    apply high_le
    intro i
    obtain ⟨j,hj⟩ := h i
    exact (low_le _ j).trans (high_le _ fun z => Nat.sub_le_iff_le_add'.mpr (hj z))

theorem transfer (c : Z → ℕ) (e : ℕ) (h : loss A B ≤ e) :
    value L A c ≤ value L B c + e := by
  apply high_le
  intro i
  obtain ⟨j,hj⟩ := (loss_le A B e).mp h i
  obtain ⟨z,hz⟩ := low_at fun z => min L (B j z + c z)
  have le : score L (B j) c ≤ value L B c := le_high (fun k => score L (B k) c) j
  unfold score at le
  rw [hz] at le
  apply (low_le _ z).trans
  specialize hj z
  omega

/-- The worst test is constructed directly from the most expensive rule to replace. -/
theorem witness (bounded : ∀ i z, A i z ≤ L) :
    ∃ c : Z → ℕ, (∀ z, c z ≤ L) ∧ value L A c = L ∧
      value L A c - value L B c = loss A B := by
  obtain ⟨i,hi⟩ := high_at (penalty A B)
  let c := fun z => L - A i z
  have full : value L A c = L := by
    refine le_antisymm (high_le _ fun j =>
      (low_le _ (Classical.arbitrary Z)).trans (min_le_left _ _)) ?_
    apply le_trans _ (le_high (fun j => score L (A j) c) i)
    apply low_ge
    intro z
    dsimp [c]
    omega
  refine ⟨c,fun z => Nat.sub_le _ _,full,le_antisymm
    (Nat.sub_le_iff_le_add'.mpr (transfer L A B c _ le_rfl)) ?_⟩
  obtain ⟨j,hj⟩ := high_at fun j => score L (B j) c
  rw [full, value, hj, loss, hi]
  apply (low_le _ j).trans
  apply high_le
  intro z
  have h := low_le (fun t => min L (B j t + c t)) z
  change score L (B j) c ≤ min L (B j z + (L - A i z)) at h
  have := bounded i z
  omega

/-- Theorem 7.5, maximum over all capped continuations, including attainment. -/
theorem exact_loss (bounded : ∀ i z, A i z ≤ L) :
    IsGreatest {d | ∃ c : Z → ℕ, (∀ z, c z ≤ L) ∧
      value L A c - value L B c = d} (loss A B) := by
  obtain ⟨c,hc,_,eq⟩ := witness L A B bounded
  refine ⟨⟨c,hc,eq⟩,?_⟩
  rintro _ ⟨t,_,rfl⟩
  exact Nat.sub_le_iff_le_add'.mpr (transfer L A B t _ le_rfl)

theorem triangle {K : Type*} [Fintype K] [Nonempty K] (C : K → Z → ℕ) :
    loss A C ≤ loss A B + loss B C := by
  apply (loss_le ..).mpr
  intro i
  obtain ⟨j,hj⟩ := (loss_le A B _).mp le_rfl i
  obtain ⟨k,hk⟩ := (loss_le B C _).mp le_rfl j
  exact ⟨k,fun z => by have := hj z; have := hk z; omega⟩

end TST.V10.Profiles
