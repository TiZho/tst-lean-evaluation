module

public import TST.V10.Urgency
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Urgency
open Finset
open scoped Classical

/-! A default symbol and the counts of urgent sites represented by
each symbol. Zero counts preserve the distinction between an unused label
and the default label. -/

variable {E F A B M : Type}

structure Summary (M : Type) where
  blank : M
  sizes : M → ℕ

def describe [Fintype E] (r : Option E → M) : Summary M :=
  ⟨r none,fun y => (cell (fun i => r (some i)) y).card⟩

def bundle (l : Option E → A) (r : Option F → B) : Option (E ⊕ F) → A × B
  | none => (l none,r none)
  | some (.inl i) => (l (some i),r none)
  | some (.inr j) => (l none,r (some j))

def combine (l : Summary A) (r : Summary B) : Summary (A × B) :=
  ⟨(l.blank,r.blank),fun y =>
    (if r.blank = y.2 then l.sizes y.1 else 0) +
    (if l.blank = y.1 then r.sizes y.2 else 0)⟩

def fuse [Fintype A] (f : A → M) (s : Summary A) : Summary M :=
  ⟨f s.blank,fun y => ∑ a, if f a = y then s.sizes a else 0⟩

theorem count_cell [Fintype E] (a : E → M) (y : M) :
    (cell a y).card = ∑ i, if a i = y then 1 else 0 := by
  rw [← sum_filter]
  simp [cell]

theorem bundle_counts [Fintype E] [Fintype F] (l : Option E → A) (r : Option F → B) :
    describe (bundle l r) = combine (describe l) (describe r) := by
  unfold describe combine
  congr 1
  funext y
  rcases y with ⟨a,b⟩
  simp only [count_cell,Fintype.sum_sum_type,bundle,Prod.mk.injEq]
  by_cases ha : l none = a <;> by_cases hb : r none = b <;> simp [ha,hb]

theorem fusion_counts [Fintype E] [Fintype A] (r : Option E → A) (f : A → M) :
    describe (f ∘ r) = fuse f (describe r) := by
  unfold describe fuse
  congr 1
  funext y
  rw [← sum_filter]
  unfold cell
  dsimp only
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun i => r (some i))]
  simp

/-- Leaves may supply the raw private bit (identity on Option Unit).
An arbitrary alphabet is imposed at each link, including the leaf link. -/
inductive Tree : Type → Type → Type 1
  | source {E A : Type} [Fintype E] (r : Option E → A) : Tree E A
  | pair {E F A B : Type} [Fintype E] [Fintype F] :
      Tree E A → Tree F B → Tree (E ⊕ F) (A × B)
  | link {E A : Type} [Fintype A] (M : Type) : Tree E A → Tree E M

def sends : {E M : Type} → Tree E M → (Option E → M) → Prop
  | _, _, @Tree.source _ _ _ a, r => r = a
  | _, _, @Tree.pair _ _ _ _ _ _ l t, r => ∃ a b, sends l a ∧ sends t b ∧ r = bundle a b
  | _, _, @Tree.link _ _ _ _ t, r => ∃ a f, sends t a ∧ r = f ∘ a

def counts : {E M : Type} → Tree E M → Summary M → Prop
  | _, _, @Tree.source _ _ _ a, s => s = describe a
  | _, _, @Tree.pair _ _ _ _ _ _ l t, s => ∃ a b, counts l a ∧ counts t b ∧ s = combine a b
  | _, _, @Tree.link _ _ _ _ t, s => ∃ a f, counts t a ∧ s = fuse f a

theorem counts_iff [inst : Fintype E] (tree : Tree E M) (s : Summary M) :
    counts tree s ↔ ∃ r, sends tree r ∧ s = describe r := by
  revert inst
  induction tree with
  | @source E A t a =>
    intro inst
    cases Subsingleton.elim inst t
    simp [counts,sends]
  | @pair E F A B e f l t il it =>
    intro inst
    rw [Subsingleton.elim inst (@instFintypeSum E F e f)]
    rw [counts]
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      obtain ⟨u,hu,rfl⟩ := (il a).mp ha
      obtain ⟨v,hv,rfl⟩ := (it b).mp hb
      exact ⟨bundle u v,by rw [sends]; exact ⟨u,v,hu,hv,rfl⟩,(bundle_counts u v).symm⟩
    rintro ⟨r,hr,rfl⟩
    rw [sends] at hr
    obtain ⟨u,v,hu,hv,rfl⟩ := hr
    exact ⟨_,_,(il _).mpr ⟨u,hu,rfl⟩,(it _).mpr ⟨v,hv,rfl⟩,bundle_counts u v⟩
  | link M t ih =>
    intro inst
    rw [counts]
    constructor
    · rintro ⟨a,f,ha,rfl⟩
      obtain ⟨u,hu,rfl⟩ := (ih a).mp ha
      exact ⟨f ∘ u,by rw [sends]; exact ⟨u,f,hu,rfl⟩,(fusion_counts u f).symm⟩
    rintro ⟨r,hr,rfl⟩
    rw [sends] at hr
    obtain ⟨u,f,hu,rfl⟩ := hr
    exact ⟨_,f,(ih _).mpr ⟨u,hu,rfl⟩,fusion_counts u f⟩

theorem hierarchy [Fintype E] (tree : Tree E M) (h : ℕ) :
    (∃ r, sends tree r ∧ serves (fun i => r (some i)) h) ↔
      ∃ s, counts tree s ∧ ∀ y, s.sizes y ≤ h := by
  constructor
  · rintro ⟨r,hr,ok⟩
    exact ⟨describe r,(counts_iff tree _).mpr ⟨r,hr,rfl⟩,(serves_iff _).mp ok⟩
  rintro ⟨s,hs,ok⟩
  obtain ⟨r,hr,rfl⟩ := (counts_iff tree s).mp hs
  exact ⟨r,hr,(serves_iff _).mpr ok⟩

end TST.V10.Urgency
