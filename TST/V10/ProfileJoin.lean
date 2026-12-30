module

public import TST.V10.ProfileFrontier
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Profiles
open Finset
open scoped Classical

/-! A port assignment s and a hidden tuple r enumerate the compatible
realizations. An impossible gluing can instead have cost L. -/
variable {I J K M X Y S R T : Type*}
  [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  [Fintype K] [Nonempty K] [Fintype M] [Nonempty M]
  [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype S] [Nonempty S] [Fintype R] [Nonempty R]
  [Fintype T] [Nonempty T]
  (L : ℕ) (u : S → R → X) (v : S → R → Y)

def join (A : I → X → ℕ) (B : J → Y → ℕ) (p : I × J) (s : S) :=
  low fun r => min L (A p.1 (u s r) + B p.2 (v s r))

variable (A : I → X → ℕ) (B : J → Y → ℕ) (C : K → X → ℕ) (D : M → Y → ℕ)

/-- Theorem 7.6. Both replacements are chosen before the boundary
assignment or any hidden variable is revealed. -/
theorem join_bound :
    loss (join L u v A B) (join L u v C D) ≤ min L (loss A C + loss B D) := by
  apply (loss_le ..).mpr
  rintro ⟨i,j⟩
  obtain ⟨k,hk⟩ := (loss_le A C _).mp le_rfl i
  obtain ⟨m,hm⟩ := (loss_le B D _).mp le_rfl j
  refine ⟨(k,m),fun s => ?_⟩
  obtain ⟨r,hr⟩ := low_at (fun r => min L (C k (u s r) + D m (v s r)))
  change _ ≤ low (fun r => min L (C k (u s r) + D m (v s r))) + _
  rw [hr]
  apply (low_le _ r).trans
  specialize hk (u s r)
  specialize hm (v s r)
  change min L (A i (u s r) + B j (v s r)) ≤ _
  omega

theorem prune_join (h : frontier A = frontier C) (k : frontier B = frontier D) :
    frontier (join L u v A B) = frontier (join L u v C D) := by
  obtain ⟨ac,ca⟩ := (frontier_iff A C).mp h
  obtain ⟨bd,db⟩ := (frontier_iff B D).mp k
  apply (frontier_iff ..).mpr
  have ab := join_bound L u v A B C D
  have cd := join_bound L u v C D A B
  rw [ac,bd] at ab
  rw [ca,db] at cd
  exact ⟨Nat.eq_zero_of_le_zero (ab.trans (min_le_right _ _)),
    Nat.eq_zero_of_le_zero (cd.trans (min_le_right _ _))⟩

def project (A : I → X → ℕ) (i : I) (s : S) := low fun r => A i (u s r)

theorem project_bound : loss (project u A) (project u C) ≤ loss A C := by
  apply (loss_le ..).mpr
  intro i
  obtain ⟨k,hk⟩ := (loss_le A C _).mp le_rfl i
  refine ⟨k,fun s => ?_⟩
  obtain ⟨r,hr⟩ := low_at (fun r => C k (u s r))
  unfold project
  rw [hr]
  exact (low_le _ r).trans (hk _)

/-- Eliminate a private block before or after combining with an external factor. -/
theorem eliminate (f : R → ℕ) (g : ℕ) :
    min L (low f + g) = low (fun r => min L (f r + g)) := by
  obtain ⟨r,hr⟩ := low_at f
  refine le_antisymm (low_ge _ fun t => min_le_min le_rfl
    (Nat.add_le_add_right (low_le f t) g)) ?_
  rw [hr]
  exact low_le (fun t => min L (f t + g)) r

theorem flatten (f : R → T → ℕ) :
    low (fun r => low (f r)) = low (fun p : R × T => f p.1 p.2) := by
  apply le_antisymm
  · exact low_ge _ fun p => (low_le _ p.1).trans (low_le _ p.2)
  exact low_ge _ fun r => low_ge _ fun t => low_le _ (r,t)

/-- At a joint node, the two entire subtrees can be evaluated independently
or as one flat minimization. Iterating this identity permits any depth. -/
theorem flat_node (f : R → ℕ) (g : T → ℕ) :
    min L (low f + low g) = low (fun p : R × T => min L (f p.1 + g p.2)) := by
  obtain ⟨r,hr⟩ := low_at f
  obtain ⟨t,ht⟩ := low_at g
  apply le_antisymm
  · exact low_ge _ fun p => min_le_min le_rfl (Nat.add_le_add (low_le f p.1) (low_le g p.2))
  rw [hr,ht]
  exact low_le (fun p : R × T => min L (f p.1 + g p.2)) (r,t)

end TST.V10.Profiles
