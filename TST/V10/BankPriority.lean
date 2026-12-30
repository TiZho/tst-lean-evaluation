module

public import TST.V10.BankDeadlines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Bank
open Finset
open scoped Classical

open Route

/-- Each complete local diagnosis is mandatory. The choice of slot sees
only the prior alarm, if available. -/
def alarm (F : World) : Bool := decide (A ∈ F ∧ B ∈ F)

def localOK (δ v : ℝ) (F : World) := ∃ p, p ∉ F ∧ ready (1+δ) 4 0 v p

def both (signal : Bool) (δ v w : ℝ) (k : ℕ) :=
  ∃ priority : Bool → Bool, ∀ F G : World, F.card + G.card ≤ k →
    if priority (signal && alarm F) then localOK 0 v F ∧ localOK δ w G
    else localOK δ v F ∧ localOK 0 w G

variable {δ v w : ℝ}

theorem early (hv : 0 ≤ v) (F : World) (h : F.card ≤ 2) : localOK 0 v F :=
  complete_report.mp ((extra_C (by norm_num : (0 : ℝ) ≤ 2) hv).mpr
    (by simpa using hv)) F h

theorem late (hi : δ ≤ 2) (F : World) (h : alarm F = false) : localOK δ v F := by
  by_cases a : A ∈ F
  · have b : B ∉ F := by simpa [alarm,a] using h
    exact ⟨B,b,by norm_num,by linarith⟩
  exact ⟨A,a,by norm_num,by linarith⟩

theorem urgent_cost {F : World} (h : alarm F = true) : 2 ≤ F.card := by
  have ab : A ∈ F ∧ B ∈ F := by simpa [alarm] using h
  have sub : ({A,B} : World) ⊆ F := insert_subset ab.1 (singleton_subset_iff.mpr ab.2)
  simpa [show A ≠ B by decide] using card_le_card sub

theorem baseline (sig : Bool) (hi : δ ≤ 2) (hv : 0 ≤ v) : both sig δ v w 1 := by
  refine ⟨fun _ => true,fun F G h => ?_⟩
  exact ⟨early hv F (by omega),late hi G (by
    by_contra! e
    have := urgent_cost (F:=G) (by simpa using e)
    omega)⟩

theorem two_centres (sig : Bool) (hi : δ ≤ 2) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    both sig δ v w 2 ↔ sig = true ∨ 120*δ/(10-δ) ≤ v ∨ 120*δ/(10-δ) ≤ w := by
  constructor
  · rintro ⟨p,h⟩
    cases sig
    · right
      cases eq : p false
      · left
        apply (extra_C hi hv).mp
        rw [complete_report]
        intro F hf
        have ok := h F ∅ (by simpa using hf)
        simp only [Bool.false_and,eq,Bool.false_eq_true,↓reduceIte] at ok
        exact ok.1
      · right
        apply (extra_C hi hw).mp
        rw [complete_report]
        intro G hg
        have ok := h ∅ G (by simpa using hg)
        simp only [Bool.false_and,eq,↓reduceIte] at ok
        exact ok.2
    exact Or.inl rfl
  rintro (rfl | a | b)
  · refine ⟨id,fun F G h => ?_⟩
    cases eq : alarm F
    · simpa only [id,Bool.true_and,eq,Bool.false_eq_true,↓reduceIte] using
        And.intro (late (v:=v) hi F eq) (early hw G (by omega))
    have hg : alarm G = false := by
      by_contra! e
      have := urgent_cost eq
      have := urgent_cost (F:=G) (by simpa using e)
      omega
    simpa only [id,Bool.true_and,eq,↓reduceIte] using
      And.intro (early hv F (by omega)) (late (v:=w) hi G hg)
  · exact ⟨fun _ => false,fun F G h =>
      ⟨complete_report.mp ((extra_C hi hv).mpr a) F (by omega),early hw G (by omega)⟩⟩
  exact ⟨fun _ => true,fun F G h =>
    ⟨early hv F (by omega),complete_report.mp ((extra_C hi hw).mpr b) G (by omega)⟩⟩

theorem no_third (sig : Bool) : ¬ both sig δ v w 3 := by
  rintro ⟨p,h⟩
  have full : (univ : World).card = 3 := by rw [card_univ]; rfl
  have impossible (d : ℝ) : ¬ localOK d v univ := by
    rintro ⟨i,out,_⟩
    exact out (mem_univ i)
  have ok := h univ ∅ (by simp [full])
  split at ok <;> exact impossible _ ok.1

theorem one_minute_pair (sig : Bool) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    both sig 1 v w 2 ↔ sig = true ∨ 40/3 ≤ v ∨ 40/3 ≤ w := by
  rw [two_centres sig (by norm_num) hv hw]
  norm_num

end TST.V10.Bank
