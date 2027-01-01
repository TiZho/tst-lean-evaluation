module

public import TST.V10.ReserveSimplex
public import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveChoice
open Finset
open scoped Classical


variable {V J : Type*} [Fintype V]

/-- Every undirected edge is counted at both endpoints. -/
def pairs (V : Type*) [Fintype V] : Set ℝ := {a | ∃ z : V → V → ℝ, (∀ i, z i i = 0) ∧
  (∀ i j, 0 ≤ z i j ∧ z i j ≤ 1 ∧ z i j = z j i) ∧
  (∀ i, 1 ≤ ∑ j, z i j) ∧ (∑ i, ∑ j, z i j)/2 = a}

theorem pairs_min (hn : 2 ≤ Fintype.card V) :
    IsLeast (pairs (V := V)) ((Fintype.card V : ℝ)/2) := by
  let n : ℝ := Fintype.card V
  have hn' : 2 ≤ n := by unfold n; exact_mod_cast hn
  have pos : 0 < n-1 := by linarith
  let z := fun i j : V => if j = i then (0 : ℝ) else 1/(n-1)
  have row (i : V) : ∑ j, z i j = 1 := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    have eq : ∑ j ∈ univ.erase i, z i j = ∑ _j ∈ univ.erase i, 1/(n-1) :=
      sum_congr rfl fun j hj => by simp [z,(mem_erase.mp hj).1]
    rw [eq,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,
      Nat.cast_sub (by omega),Nat.cast_one]
    change (n-1)*(1/(n-1))+z i i = 1
    simp [z,pos.ne']
  constructor
  · refine ⟨z,fun i => by simp [z],?_,fun i => (row i).ge,by simp [row]⟩
    intro i j
    by_cases h : j = i
    · simp [z,h]
    simp only [z,ite_eq_right h,ite_eq_right (Ne.symm h)]
    exact ⟨div_nonneg zero_le_one pos.le,(div_le_iff₀ pos).mpr (by linarith),trivial⟩
  rintro a ⟨z,_,_,h,rfl⟩
  have l := sum_le_sum (s := univ) fun i _ => h i
  simp at l
  linarith

theorem binary_cut (n : ℕ) (hn : 1 ≤ n) :
    IsGreatest {r : ℝ | ∃ k : ℕ, k ≤ n ∧ r = k - (k : ℝ)*(k-1)/2} 1 := by
  refine ⟨⟨1,hn,by norm_num⟩,?_⟩
  rintro r ⟨k,_,rfl⟩
  by_cases h : k ≤ 1
  · rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl <;> norm_num
  have h' : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
  nlinarith

theorem exclusive {c x y L : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 ≤ L) :
    let A := max 0 (c+x-L)
    let B := max 0 (c+y-L)
    IsLeast {r | ∃ z u v : ℝ, 0 ≤ z ∧ z ≤ c ∧ 0 ≤ u ∧ u ≤ x ∧ 0 ≤ v ∧ v ≤ y ∧
      c+x-z-u ≤ L ∧ c+y-z-v ≤ L ∧ z+u+v = r} (A+B-min c (min A B)) := by
  intro A B
  constructor
  · let z := min c (max A B)
    refine ⟨z,max 0 (A-z),max 0 (B-z),?_⟩
    have na : 0 ≤ A := le_max_left _ _
    have nb : 0 ≤ B := le_max_left _ _
    refine ⟨le_min hc (na.trans (le_max_left _ _)),min_le_left _ _,le_max_left _ _,?_,
      le_max_left _ _,?_,?_,?_,?_⟩
    · unfold z A; grind
    · unfold z B; grind
    · linarith [le_max_right 0 (A-z),show c+x-L ≤ A from le_max_right _ _]
    · linarith [le_max_right 0 (B-z),show c+y-L ≤ B from le_max_right _ _]
    unfold z
    grind
  rintro r ⟨z,u,v,hz,l,hu,_,hv,_,a,b,rfl⟩
  unfold A B
  grind

theorem simultaneous {c x y L M : ℝ} (a : L ≤ c+x) (b : L ≤ c+y) (h : M ≤ c+x+y) :
    max 0 (c+x-L) + max 0 (c+y-L) - max 0 (c+x+y-M) = c+M-2*L := by grind

theorem menu {P : Type*} [Fintype P] [Nonempty P] (costs : P → Set ℝ)
    (a : P → ℝ) (ha : ∀ p, IsLeast (costs p) (a p)) :
    IsLeast (⋃ p, costs p) (univ.inf' univ_nonempty a) := by
  obtain ⟨p,_,eq⟩ := exists_mem_eq_inf' univ_nonempty a
  refine ⟨Set.mem_iUnion.mpr ⟨p,eq.symm ▸ (ha p).1⟩,?_⟩
  intro r hr
  obtain ⟨q,hq⟩ := Set.mem_iUnion.mp hr
  exact (inf'_le a (mem_univ q)).trans ((ha q).2 hq)

variable (l r : J → V) (k : ℕ)

def vertexCover := ∃ s : Finset V, s.card ≤ k ∧ ∀ j, l j ∈ s ∨ r j ∈ s

omit [Fintype V] in
theorem indivisible : vertexCover l r k ↔ ∃ s : Finset V, s.card ≤ k ∧
    ∀ j, (if l j ∈ s then 0 else 1 : ℕ) + (if r j ∈ s then 0 else 1) ≤ 1 := by
  unfold vertexCover
  refine exists_congr fun s => and_congr_right fun _ => forall_congr' fun j => ?_
  split <;> split <;> simp_all

theorem divisible_choice : vertexCover l r k ↔ ∃ z : V → ℝ, 0 ≤ z ∧
    ∑ i, z i ≤ k ∧ ∀ j, 1 ≤ z (l j) ∨ 1 ≤ z (r j) := by
  constructor
  · rintro ⟨s,h,hs⟩
    refine ⟨fun i => if i ∈ s then 1 else 0,fun i => ?_,?_,?_⟩
    · dsimp; split <;> simp
    · simpa using h
    intro j
    rcases hs j with hj|hj <;> simp [hj]
  rintro ⟨z,hz,h,hs⟩
  let s := univ.filter (fun i => 1 ≤ z i)
  have le : (s.card : ℝ) ≤ k := calc
    _ = ∑ _i ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ s, z i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ ∑ i, z i := sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => hz i
    _ ≤ _ := h
  exact ⟨s,by exact_mod_cast le,fun j => by simpa [s] using hs j⟩

theorem triangle :
    IsLeast (pairs (V := Fin 3)) (3/2) ∧
    IsGreatest {r : ℝ | ∃ k : ℕ, k ≤ 3 ∧ r = k - (k : ℝ)*(k-1)/2} 1 :=
  ⟨by simpa using pairs_min (V := Fin 3) (by decide),binary_cut 3 (by decide)⟩

end TST.V10.ReserveChoice
