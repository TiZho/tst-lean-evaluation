module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Urgency
open Finset
open scoped Classical

variable {E M : Type*} [Fintype E] {h : ℕ}

def cell (report : E → M) (y : M) := univ.filter (fun i => report i = y)

def serves (report : E → M) (h : ℕ) :=
  ∃ reserve : M → Finset E, (∀ y, (reserve y).card ≤ h) ∧ ∀ i, i ∈ reserve (report i)

theorem serves_iff (report : E → M) :
    serves report h ↔ ∀ y, (cell report y).card ≤ h := by
  constructor
  · rintro ⟨r,size,ok⟩ y
    apply le_trans _ (size y)
    apply card_le_card
    intro i hi
    rw [← (mem_filter.mp hi).2]
    exact ok i
  exact fun hs => ⟨cell report,hs,fun i => mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

/-- A nonempty alphabet also codes the no-urgency case. -/
theorem code_exists [Fintype M] :
    (∃ report : Option E → M, serves (fun i => report (some i)) h) ↔
      0 < Fintype.card M ∧ Fintype.card E ≤ Fintype.card M * h := by
  constructor
  · rintro ⟨report,ok⟩
    obtain ⟨r,size,all⟩ := ok
    have cover : (univ : Finset E) ⊆ univ.biUnion r :=
      fun i _ => mem_biUnion.mpr ⟨_,mem_univ _,all i⟩
    refine ⟨Fintype.card_pos_iff.mpr ⟨report none⟩,?_⟩
    rw [← card_univ]
    exact (card_le_card cover).trans (card_biUnion_le.trans
      ((sum_le_sum (fun y _ => size y)).trans (by simp)))
  rintro ⟨pos,le⟩
  have : Nonempty M := Fintype.card_pos_iff.mp pos
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=E) (β:=M × Fin h)
    (by simpa using le)
  let report : Option E → M := fun o => o.elim (Classical.arbitrary M) (fun i => (f i).1)
  refine ⟨report,(serves_iff _).mpr ?_⟩
  intro y
  let s := cell (fun i => report (some i)) y
  have inj : Set.InjOn (fun i => (f i).2) (s : Set E) := by
    intro i hi j hj eq
    apply f.injective
    exact Prod.ext (Eq.trans (show (f i).1 = y from (mem_filter.mp hi).2)
      (show (f j).1 = y from (mem_filter.mp hj).2).symm) eq
  change s.card ≤ h
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans (by simp)

theorem symbols (E M : Type*) [Fintype E] [Fintype M] (hh : 0 < h) :
    (∃ report : Option E → M, serves (fun i => report (some i)) h) ↔
      max 1 ((Fintype.card E + h - 1) / h) ≤ Fintype.card M := by
  rw [code_exists,max_le_iff,Nat.div_le_iff_le_mul hh]
  omega

/-- A positive answer identifies the unique urgent leaf. On the all-no path
the question only removes the tested site. Stopping is allowed. -/
def ask (h : ℕ) : ℕ → Finset E → Prop
  | 0, s => s.card ≤ h
  | q+1, s => s.card ≤ h ∨ ∃ i ∈ s, 0 < h ∧ ask h q (s.erase i)

omit [Fintype E] in
theorem questions (hh : 0 < h) (s : Finset E) (q : ℕ) :
    ask h q s ↔ s.card - h ≤ q := by
  induction q generalizing s with
  | zero => rw [ask]; omega
  | succ q ih =>
    rw [ask]
    constructor
    · rintro (le | ⟨i,hi,_,tail⟩)
      · omega
      rw [ih,card_erase_of_mem hi] at tail
      omega
    intro le
    by_cases small : s.card ≤ h
    · exact Or.inl small
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < s.card by omega)
    exact Or.inr ⟨i,hi,hh,(ih _).mpr (by rw [card_erase_of_mem hi]; omega)⟩

end TST.V10.Urgency
