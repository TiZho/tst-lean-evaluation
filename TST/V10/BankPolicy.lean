module

public import TST.V10.Obstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Bank
open Finset
open scoped Classical

open Trust
inductive Route | A | B | C deriving DecidableEq
open Route
instance : Fintype Route := ⟨{A,B,C},by intro x; cases x <;> simp⟩
instance : Nonempty Route := ⟨A⟩
abbrev World := Finset Route
abbrev Report := World → World

def bit (F : World) : World := if A ∈ F then {A} else ∅
def blind : Report := fun _ => ∅
def histories (o : Report) (y : World) := univ.filter (fun F => o F = y)
def weight (F : World) : ℝ := F.card
def Serve (o : Report) (k : ℕ) (ready : Route → Prop) :=
  Wins (restrict (histories o) weight k) (fun F p => p ∉ F ∧ ready p)

variable {o : Report} {k : ℕ} {r : Route → Prop}

theorem decoder : Serve o k r ↔
    ∃ π : World → Route, ∀ F : World, F.card ≤ k → π (o F) ∉ F ∧ r (π (o F)) := by
  constructor
  · rintro ⟨π,h⟩
    exact ⟨π,fun F hf => h (o F) F (mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,by simpa [weight] using hf⟩)⟩
  · rintro ⟨π,h⟩
    refine ⟨π,?_⟩
    intro y F hF
    obtain ⟨a,b⟩ := mem_filter.mp hF
    rw [← (mem_filter.mp a).2]
    exact h F (by simpa [weight] using b)

theorem no_loss : Serve o 0 r ↔ ∃ p, r p := by
  rw [decoder]
  constructor
  · rintro ⟨π,h⟩
    exact ⟨_,(h ∅ (by simp)).2⟩
  · rintro ⟨p,hp⟩
    exact ⟨fun _ => p,fun F hf => by simp [show F = ∅ by simpa using hf,hp]⟩

theorem blind_fails (hk : 1 ≤ k) : ¬ Serve blind k r := by
  rw [decoder]
  rintro ⟨π,h⟩
  exact (h {π ∅} (by simpa using hk)).1 (mem_singleton_self _)

theorem one_bit : Serve bit 1 r ↔ r A ∧ (r B ∨ r C) := by
  rw [decoder]
  constructor
  · rintro ⟨π,h⟩
    have hb := h {B} (by simp)
    have hc := h {C} (by simp)
    have ha := h {A} (by simp)
    simp [bit] at ha hb hc
    constructor
    · cases e : π ∅ <;> simp_all
    · cases e : π {A} <;> simp_all
  · rintro ⟨ha,h⟩
    have alt : ∃ p, p ≠ A ∧ r p := h.elim (fun a => ⟨B,by decide,a⟩)
      (fun a => ⟨C,by decide,a⟩)
    obtain ⟨p,ne,hp⟩ := alt
    refine ⟨fun y => if A ∈ y then p else A,?_⟩
    intro F hf
    by_cases hA : A ∈ F
    · have out : p ∉ F := fun m => ne (card_le_one.mp hf _ m _ hA)
      simp [bit,hA,out,hp]
    · simp [bit,hA,ha]

theorem two_bit_fails : ¬ Serve bit 2 r := by
  rw [decoder]
  rintro ⟨π,h⟩
  have b := h {A,B} (by decide)
  have c := h {A,C} (by decide)
  simp [bit] at b c
  cases e : π {A} <;> simp_all

theorem complete_report : Serve id k r ↔ ∀ F : World, F.card ≤ k → ∃ p, p ∉ F ∧ r p := by
  rw [decoder]
  constructor
  · rintro ⟨π,h⟩
    exact fun F hf => ⟨_,h F hf⟩
  · intro h
    have each (F : World) : ∃ p, F.card ≤ k → p ∉ F ∧ r p := by
      by_cases a : F.card ≤ k
      · obtain ⟨p,hp⟩ := h F a
        exact ⟨p,fun _ => hp⟩
      exact ⟨A,fun f => (a f).elim⟩
    choose π hπ using each
    exact ⟨π,hπ⟩

theorem two_full : Serve id 2 r ↔ r A ∧ r B ∧ r C := by
  rw [complete_report]
  constructor
  · intro h
    obtain ⟨a,ma,ha⟩ := h {B,C} (by decide)
    obtain ⟨b,mb,hb⟩ := h {A,C} (by decide)
    obtain ⟨c,mc,hc⟩ := h {A,B} (by decide)
    have ea : a = A := by cases a <;> simp_all
    have eb : b = B := by cases b <;> simp_all
    have ec : c = C := by cases c <;> simp_all
    exact ⟨ea ▸ ha,eb ▸ hb,ec ▸ hc⟩
  · rintro ⟨a,b,c⟩ F hf
    have h : ¬ ({A,B,C} : World) ⊆ F := by
      intro sub
      have := (card_le_card sub).trans hf
      exact (by decide : ¬ ({A,B,C} : World).card ≤ 2) this
    obtain ⟨p,_,out⟩ := not_subset.mp h
    exact ⟨p,out,by cases p <;> assumption⟩

theorem exhausted : ¬ Serve o 3 r := by
  rw [decoder]
  rintro ⟨π,h⟩
  obtain ⟨a,_⟩ := h {A,B,C} (by decide)
  cases e : π (o {A,B,C}) <;> simp_all

end TST.V10.Bank
