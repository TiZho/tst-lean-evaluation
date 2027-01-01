module

public import TST.V10.CollectiveHelly
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.GroupTest
open Finset
open scoped Classical


open Module
variable {T M : Type*} (fits : Finset T → Prop)

def forbidden (s : Finset T) := ¬fits s ∧ ∀ u, u ⊂ s → fits u

theorem obstruction (s : Finset T) (bad : ¬fits s) :
    ∃ u ⊆ s, forbidden fits u := by
  let F := s.powerset.filter fun u => ¬fits u
  have ne : F.Nonempty := ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),bad⟩⟩
  obtain ⟨u,hu,l⟩ := exists_min_image F Finset.card ne
  obtain ⟨su,bu⟩ := mem_filter.mp hu
  have us := mem_powerset.mp su
  refine ⟨u,us,bu,fun v sub => ?_⟩
  by_contra hv
  have m : v ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (sub.1.trans us),hv⟩
  exact (card_lt_card sub).not_ge (l v m)

/-- A family is assigned one preparation per message. -/
theorem code (down : ∀ s u, u ⊆ s → fits s → fits u) (s : Finset T) (f : T → M) :
    (∀ m, fits (s.filter fun t => f t = m)) ↔
      ∀ u ⊆ s, forbidden fits u → ∀ m, ¬∀ i ∈ u, f i = m := by
  constructor
  · intro h u sub bad m eq
    exact bad.1 (down _ _ (fun i hi => mem_filter.mpr ⟨sub hi,eq i hi⟩) (h m))
  intro h m
  by_contra bad
  obtain ⟨u,sub,l⟩ := obstruction fits _ bad
  exact h u (sub.trans (filter_subset _ _)) l m fun i hi => (mem_filter.mp (sub hi)).2

theorem forbidden_size {X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
    (Z : T → Set X) (cv : ∀ i, Convex ℝ (Z i)) (K : Set X) (hk : Convex ℝ K)
    (s : Finset T) (ok : ∃ x, covers Z s x)
    (bad : forbidden (fun u => ∃ x ∈ K, covers Z u x) s) :
    s.card ≤ finrank ℝ X := by
  by_contra! h
  refine bad.1 (budget Z s cv ok K hk ?_)
  intro u sub k
  exact bad.2 _ ⟨sub,by
    intro le
    exact (h.trans_le (card_le_card le)).not_ge k⟩

end TST.V10.GroupTest
