module

public import TST.V10.BankSites
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Bank
open Finset
open scoped Classical

open Route Trust

/-- A nonzero rank still uses JU. The fallback B has rate 200.
Only the zero rank releases the mandatory full diagnostic. -/
def siteOK (r : ℕ) (δ v : ℝ) (F : World) :=
  if r = 0 then localOK δ v F else
    let p : Route := if A ∈ F then B else A
    p ∉ F ∧ ready 4 4 50 0 p

def service (sig : Bool) (δ v w : ℝ) (k : ℕ) (r : Bool → ℕ) :=
  ∃ priority : Bool → Bool, ∀ F G : World, F.card + G.card ≤ k →
    if priority (sig && decide (r false = 0 ∧ r true = 0) && alarm F)
    then siteOK (r false) 0 v F ∧ siteOK (r true) δ w G
    else siteOK (r false) δ v F ∧ siteOK (r true) 0 w G

variable {δ v w : ℝ}

theorem one_site (hi : δ ≤ 2) (F : World) (h : F.card ≤ 1) (r : ℕ) :
    siteOK r δ v F := by
  have good : alarm F = false := by
    by_contra! e
    have := urgent_cost (F:=F) (by simpa using e)
    omega
  unfold siteOK
  split
  · exact late hi _ good
  by_cases a : A ∈ F
  · have b : B ∉ F := by simpa [alarm,a] using good
    norm_num [a,b,ready]
  norm_num [a,ready]

theorem low_service (sig : Bool) (hi : δ ≤ 2) (r : Bool → ℕ) :
    service sig δ v w 1 r := by
  refine ⟨fun _ => true,fun F G h => ?_⟩
  exact ⟨one_site (by norm_num) F (by omega) _,one_site hi G (by omega) _⟩

theorem stuck {r : ℕ} (h : r ≠ 0) : ¬ siteOK r δ v {A,B} := by
  simp [siteOK,h]

theorem high_service (sig : Bool) (r : Bool → ℕ) :
    service sig δ v w 2 r ↔ (∀ i, r i = 0) ∧ both sig δ v w 2 := by
  have zero (h : service sig δ v w 2 r) : ∀ i, r i = 0 := by
    obtain ⟨p,hp⟩ := h
    intro i
    by_contra nz
    cases i
    · have h := hp {A,B} ∅ (by simp [show A ≠ B by decide])
      split at h <;> exact stuck nz h.1
    have h := hp ∅ {A,B} (by simp [show A ≠ B by decide])
    split at h <;> exact stuck nz h.2
  by_cases z : ∀ i, r i = 0
  · simp [service,z,siteOK,both]
  exact iff_of_false (fun h => z (zero h)) (fun h => z h.1)

/-- The service labels used to calculate the deadline follow from the
two local contracts for every state and every admissible shock. -/
theorem network_deadline (sig : Bool) (hi : δ ≤ 2) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (m n : ℕ) :
    (∃ π, reaches (sites m (service sig δ v w 1)) (sites m (service sig δ v w 2))
      n π [] (fun _ => 3)) ↔
      (sig = true ∨ 120*δ/(10-δ) ≤ v ∨ 120*δ/(10-δ) ≤ w) ∧ 3 ≤ n ∧ 6 ≤ m*n := by
  have lo : service sig δ v w 1 = fun _ => True :=
    funext fun r => propext (iff_true_intro (low_service sig hi r))
  have top : service sig δ v w 2 = fun r => (∀ i, r i = 0) ∧ both sig δ v w 2 :=
    funext fun r => propext (high_service sig r)
  rw [lo,top]
  exact installation sig hi hv hw m n

theorem windows (n : ℕ) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    (∃ π, reaches (sites m (service true 1 0 0 1)) (sites m (service true 1 0 0 2))
      n π [] (fun _ => 3)) ↔ (if m = 1 then 72 else 36) ≤ 12*n := by
  rw [network_deadline true (by norm_num) le_rfl le_rfl]
  rcases hm with rfl|rfl <;> norm_num <;> omega

end TST.V10.Bank
