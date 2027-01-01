module

public import TST.V10.ReserveSimplex
public import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.GroupTest
open Finset
open scoped Classical


open Module
variable {T X : Type*} [AddCommGroup X] [Module ℝ X] [FiniteDimensional ℝ X]
variable (Z : T → Set X) (s : Finset T)

def covers (x : X) := ∀ i ∈ s, x ∈ Z i

/-- Helly with an explicit budget constraint. Since the full family intersects,
    only subsystems containing that extra constraint need to be checked. -/
theorem budget (hZ : ∀ i, Convex ℝ (Z i)) (ok : ∃ x, covers Z s x)
    (K : Set X) (hk : Convex ℝ K)
    (localPlan : ∀ u ⊆ s, u.card ≤ finrank ℝ X → ∃ x ∈ K, covers Z u x) :
    ∃ x ∈ K, covers Z s x := by
  let F : Option T → Set X := fun o => o.elim K Z
  let S := insert none (s.image some)
  have hc : ∀ i ∈ S, Convex ℝ (F i) := by
    rintro (_|i) _
    · exact hk
    exact hZ i
  have full : (⋂ i ∈ S, F i).Nonempty := by
    apply Convex.helly_theorem' hc
    intro I hI hi
    let u := s.filter (fun i => some i ∈ I)
    have sub : u ⊆ s := filter_subset _ _
    have inv {i} (m : some i ∈ I) : i ∈ u := by
      have l := hI m
      exact mem_filter.mpr ⟨by simpa [S] using l,m⟩
    by_cases n : none ∈ I
    · have h : u.image some ⊆ I.erase none := by
        intro o ho
        obtain ⟨i,m,rfl⟩ := mem_image.mp ho
        exact mem_erase.mpr ⟨by simp,(mem_filter.mp m).2⟩
      have l := card_le_card h
      rw [card_image_of_injective _ (Option.some_injective T),card_erase_of_mem n] at l
      obtain ⟨x,hx,p⟩ := localPlan u sub (by omega)
      refine ⟨x,Set.mem_iInter₂.mpr ?_⟩
      rintro (_|i) m
      · exact hx
      exact p i (inv m)
    obtain ⟨x,hx⟩ := ok
    refine ⟨x,Set.mem_iInter₂.mpr ?_⟩
    rintro (_|i) m
    · contradiction
    exact hx i (sub (inv m))
  obtain ⟨x,hx⟩ := full
  have h := Set.mem_iInter₂.mp hx
  exact ⟨x,h _ (mem_insert_self _ _),fun i m =>
    h (some i) (mem_insert_of_mem (mem_image_of_mem _ m))⟩

theorem witness (hZ : ∀ i, Convex ℝ (Z i)) (C : X → ℝ)
    (cv : ∀ a, Convex ℝ {x | C x < a}) {x : X}
    (hx : covers Z s x) (opt : ∀ y, covers Z s y → C x ≤ C y) :
    ∃ u ⊆ s, u.card ≤ finrank ℝ X ∧ covers Z u x ∧
      ∀ y, covers Z u y → C x ≤ C y := by
  by_contra! h
  have test (u) (l : u ⊆ s) (k : u.card ≤ finrank ℝ X) :
      ∃ y ∈ {y | C y < C x}, covers Z u y := by
    obtain ⟨y,m,e⟩ := h u l k (fun i hi => hx i (l hi))
    exact ⟨y,e,m⟩
  obtain ⟨y,l,m⟩ := budget Z s hZ ⟨x,hx⟩ _ (cv _) test
  exact (opt y m).not_gt l

end TST.V10.GroupTest
