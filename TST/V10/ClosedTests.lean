module

public import TST.V10.ProfileLoss
public import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Profiles
open Finset
open scoped Classical

variable {X I J : Type*} [Fintype X] [Fintype I] [Nonempty I]
  [Fintype J] [Nonempty J] (L : ℕ)

def test (Y : Set X) : Option X → ℕ
  | none => 0
  | some x => if x ∈ Y then L else 0

def target (a : Option X → ℕ) (r : ℕ) := {x | a (some x) < r}

theorem passes (a : Option X → ℕ) (Y : Set X) {r : ℕ} (hr : r ≤ L) :
    r ≤ score L a (test L Y) ↔ r ≤ a none ∧ target a r ⊆ Y := by
  constructor
  · intro h
    have le (z) := h.trans (low_le (fun z => min L (a z + test L Y z)) z)
    refine ⟨by simpa [test] using (le_min_iff.mp (le none)).2,?_⟩
    intro x hx
    by_contra hn
    have : r ≤ a (some x) := by simpa [test,hn] using (le_min_iff.mp (le (some x))).2
    exact this.not_gt hx
  · rintro ⟨safe,sub⟩
    apply low_ge
    rintro (_|x)
    · simp [test,hr,safe]
    by_cases h : x ∈ Y
    · simp [test,h,hr]
    have : r ≤ a (some x) := le_of_not_gt (fun lt => h (sub (show x ∈ target a r from lt)))
    simp [test,h,hr,this]

variable (A : I → Option X → ℕ) (B : J → Option X → ℕ)

theorem value_mono {Y W : Set X} (h : Y ⊆ W) :
    value L A (test L Y) ≤ value L A (test L W) := by
  apply high_le
  intro i
  apply le_trans _ (le_high (fun j => score L (A j) (test L W)) i)
  apply low_ge
  intro z
  apply (low_le _ z).trans
  cases z with
  | none => exact le_rfl
  | some x =>
    by_cases hx : x ∈ Y
    · simp [test,hx,h hx]
    simp [test,hx]

def closedBound (e : ℕ) : Prop :=
  ∀ Y : Set X, value L A (test L Y) ≤ value L B (test L Y) + e

theorem closed_of_loss {e : ℕ} (h : loss A B ≤ e) : closedBound L A B e :=
  fun _ => transfer L A B _ _ h

/-- Equation (9), in order form. Only coordinates of retained rules are tested. -/
theorem restricted_iff (cap : ∀ i, A i none ≤ L) (e : ℕ) :
    closedBound L A B e ↔ ∀ i z, A i z ≤ A i none →
      A i z ≤ value L B (test L (target (A i) (A i z))) + e := by
  constructor
  · intro h i z hz
    have pass := (passes L (A i) (target (A i) (A i z)) (hz.trans (cap i))).mpr
      ⟨hz,Set.Subset.rfl⟩
    exact pass.trans ((le_high (fun j => score L (A j) _) i).trans (h _))
  intro h Y
  apply high_le
  intro i
  let r := score L (A i) (test L Y)
  have he : r ≤ min L (A i none + test L Y none) := low_le _ none
  have hr := (le_min_iff.mp he).1
  obtain ⟨safe,sub⟩ := (passes L (A i) Y hr).mp le_rfl
  have coord : ∃ z, A i z = r := by
    by_cases eq : r = L
    · exact ⟨none,le_antisymm ((cap i).trans eq.ge) safe⟩
    obtain ⟨z,hz⟩ := low_at fun z => min L (A i z + test L Y z)
    change r = min L (A i z + test L Y z) at hz
    refine ⟨z,?_⟩
    cases z with
    | none => simp [test] at hz; omega
    | some x => by_cases hx : x ∈ Y <;> simp [test,hx] at hz <;> omega
  obtain ⟨z,hz⟩ := coord
  have hz' := h i z (hz.le.trans safe)
  rw [hz] at hz'
  exact hz'.trans (Nat.add_le_add_right (value_mono L B sub) e)

end TST.V10.Profiles
