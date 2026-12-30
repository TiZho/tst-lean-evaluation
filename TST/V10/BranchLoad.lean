module

public import TST.V10.SharedProcessor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Branches
open Finset
open scoped Classical

/-! 8.10. I consists of the requested leaves only. J is numbered in a
topological order. Each job is counted once, even on overlapping paths. -/
open Processor
variable {I J : Type*} [Fintype I] [LinearOrder J]
  (P : I → Finset J) (D : I → ℝ) (w : J → ℝ) (parent : J → J → Prop)

def tasks := univ.biUnion P
def dueAt (d : ℝ) := (univ.filter fun i => D i ≤ d).biUnion P

def serial (R : ℝ) :=
  ∃ (S : Finset J) (key : J → ℝ ×ₗ J), Function.Injective key ∧
    (∀ i, P i ⊆ S) ∧ (∀ a b, b ∈ S → parent a b → a ∈ S ∧ key a < key b) ∧
    ∀ i j, j ∈ P i → load S key w j ≤ R * D i

theorem minimal {S : Finset J} (req : ∀ i, P i ⊆ S) : tasks P ⊆ S := by
  intro j hj
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hj
  exact req i h

variable {R : ℝ}

theorem necessary (hr : 0 ≤ R) (hw : ∀ j, 0 ≤ w j) (hd : ∀ i, 0 < D i)
    (s : serial P D w parent R) (i : I) :
    ∑ j ∈ dueAt P D (D i), w j ≤ R * D i := by
  obtain ⟨S,key,_,req,_,ok⟩ := s
  by_cases ne : (dueAt P D (D i)).Nonempty
  · obtain ⟨j,hj,last⟩ := exists_max_image _ key ne
    obtain ⟨l,hl,h⟩ := mem_biUnion.mp hj
    have sub : dueAt P D (D i) ⊆ S.filter (fun k => key k ≤ key j) := by
      intro k hk
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp hk
      exact mem_filter.mpr ⟨req u hu,last k hk⟩
    exact (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => hw k)).trans
      ((ok l j h).trans (mul_le_mul_of_nonneg_left (mem_filter.mp hl).2 hr))
  rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
  exact mul_nonneg hr (hd i).le

theorem schedule (hw : ∀ j, 0 ≤ w j)
    (tree : ∀ i a b, b ∈ P i → parent a b → a ∈ P i ∧ a < b)
    (bound : ∀ i, ∑ j ∈ dueAt P D (D i), w j ≤ R * D i) :
    ∃ key : J → ℝ ×ₗ J, Function.Injective key ∧
      (∀ a b, b ∈ tasks P → parent a b → a ∈ tasks P ∧ key a < key b) ∧
      ∀ i j, j ∈ P i → load (tasks P) key w j ≤ R * D i := by
  have first (j : J) : ∃ t, j ∈ tasks P →
      (∃ i, j ∈ P i ∧ D i = t) ∧ ∀ i, j ∈ P i → t ≤ D i := by
    by_cases hj : j ∈ tasks P
    · obtain ⟨i,hi,h⟩ := mem_biUnion.mp hj
      obtain ⟨l,hl,le⟩ := exists_min_image (univ.filter fun k => j ∈ P k) D
        ⟨i,mem_filter.mpr ⟨hi,h⟩⟩
      exact ⟨D l,fun _ => ⟨⟨l,(mem_filter.mp hl).2,rfl⟩,
        fun k hk => le k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose t ht using first
  let key (j : J) := toLex (t j,j)
  have mem (i : I) (j : J) (h : j ∈ P i) : j ∈ tasks P :=
    mem_biUnion.mpr ⟨i,mem_univ _,h⟩
  refine ⟨key,fun _ _ h => congrArg (fun p => (ofLex p).2) h,?_,?_⟩
  · intro a b hb edge
    obtain ⟨i,h,eq⟩ := (ht b hb).1
    obtain ⟨ha,lt⟩ := tree i a b h edge
    refine ⟨mem i a ha,?_⟩
    have le := ((ht a (mem i a ha)).2 i ha).trans_eq eq
    exact Prod.Lex.lt_iff.mpr (le.lt_or_eq.imp_right fun e => ⟨e,lt⟩)
  intro i j h
  apply le_trans _ (bound i)
  apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => hw k)
  intro k hk
  obtain ⟨sub,le⟩ := mem_filter.mp hk
  have earlier : t k ≤ t j := (Prod.Lex.le_iff'.mp le).1
  obtain ⟨l,hl,eq⟩ := (ht k sub).1
  exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,
    eq.trans_le (earlier.trans ((ht j (mem i j h)).2 i h))⟩,hl⟩

theorem rate_iff (hr : 0 ≤ R) (hw : ∀ j, 0 ≤ w j) (hd : ∀ i, 0 < D i)
    (tree : ∀ i a b, b ∈ P i → parent a b → a ∈ P i ∧ a < b) :
    serial P D w parent R ↔
      ∀ i, (∑ j ∈ dueAt P D (D i), w j) / D i ≤ R := by
  simp only [div_le_iff₀ (hd _)]
  refine ⟨necessary P D w parent hr hw hd,fun bound => ?_⟩
  obtain ⟨key,inj,h,ok⟩ := schedule P D w parent hw tree bound
  exact ⟨tasks P,key,inj,fun i j hj => mem_biUnion.mpr ⟨i,mem_univ _,hj⟩,h,ok⟩

end TST.V10.Branches
