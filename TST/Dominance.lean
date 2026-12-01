module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Finite.Lemmas

@[expose] public section

namespace TST.Dominance

variable {Plan I : Type*} {all kept : Set Plan} {cost : Plan → I → ℝ}

/-- Chaque témoin doit encore appartenir à l'ensemble final des plans retenus.
Le type Plan et l'ensemble all sont ceux des plans admissibles pour la même tâche. -/
structure Pruning (all kept : Set Plan) (cost : Plan → I → ℝ) : Prop where
  subset : kept ⊆ all
  witness : ∀ p ∈ all, p ∉ kept → ∃ q ∈ kept, ∀ i, cost q i ≤ cost p i

theorem representative (h : Pruning all kept cost) {p} (hp : p ∈ all) :
    ∃ q ∈ kept, ∀ i, cost q i ≤ cost p i := by
  by_cases hk : p ∈ kept
  · exact ⟨p, hk, fun _ => le_rfl⟩
  · exact h.witness p hp hk

theorem nonempty_iff (h : Pruning all kept cost) : all.Nonempty ↔ kept.Nonempty := by
  refine ⟨?_, fun ⟨x,hx⟩ => ⟨x,h.subset hx⟩⟩
  rintro ⟨p,hp⟩
  obtain ⟨q,hq,_⟩ := representative h hp
  exact ⟨q,hq⟩

/-- Proposition 39.1. Égalité des infimums pour tout objectif monotone du coût
complet. La preuve couvre aussi les ensembles vides ou non minorés. -/
theorem infimum_preserved (h : Pruning all kept cost) (f : (I → ℝ) → ℝ) (mono : Monotone f) :
    sInf ((f ∘ cost) '' all) = sInf ((f ∘ cost) '' kept) := by
  let value := f ∘ cost
  change sInf (value '' all) = sInf (value '' kept)
  have covers (y) (hy : y ∈ value '' all) : ∃ z ∈ value '' kept, z ≤ y := by
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨q, hq, cmp⟩ := representative h hp
    exact ⟨value q, ⟨q,hq,rfl⟩, mono cmp⟩
  have sub := Set.image_mono (f := value) h.subset
  rcases kept.eq_empty_or_nonempty with empty | ne
  · have no := (nonempty_iff h).not.mpr (by simp [empty])
    simp [Set.not_nonempty_iff_eq_empty.mp no, empty]
  · by_cases bounded : BddBelow (value '' all)
    · apply le_antisymm
      · exact le_csInf (ne.image value) fun _ hz => csInf_le bounded (sub hz)
      · apply le_csInf ((ne.mono h.subset).image value)
        intro y hy
        obtain ⟨z,hz,le⟩ := covers y hy
        exact (csInf_le (bounded.mono sub) hz).trans le
    · have unbounded : ¬ BddBelow (value '' kept) := by
        rintro ⟨l,hl⟩
        apply bounded
        refine ⟨l, fun y hy => ?_⟩
        obtain ⟨z,hz,le⟩ := covers y hy
        exact (hl hz).trans le
      rw [csInf_of_not_bddBelow bounded, csInf_of_not_bddBelow unbounded]

theorem finite_common_minimum (h : Pruning all kept cost) (fin : all.Finite)
    (ne : all.Nonempty) (f : (I → ℝ) → ℝ) (mono : Monotone f) :
    ∃ q ∈ kept, q ∈ all ∧ ∀ p ∈ all, f (cost q) ≤ f (cost p) := by
  obtain ⟨p,hp,minimum⟩ := all.exists_min_image (f ∘ cost) fin ne
  obtain ⟨q,hq,cmp⟩ := representative h hp
  exact ⟨q,hq,h.subset hq, fun x hx => (mono cmp).trans (minimum x hx)⟩

end TST.Dominance
