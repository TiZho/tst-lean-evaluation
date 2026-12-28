module

public import TST.V10.Coverage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Observation
open Finset

/-! The two danger worlds are true (near) and false (far). A mode
specifies the first time at which each is separated from the clear world,
truncated at the service marker. -/
def pair (n f x y c : ℝ) :=
  margin (fun i : Bool => if i then n else f) (fun i => if i then x else y) c

theorem pair_eq (n f x y c : ℝ) :
    pair n f x y c = min (n-x) (f-y) - c := by
  apply le_antisymm
  · have h := target.mp (le_refl (pair n f x y c))
    rw [le_sub_iff_add_le, le_min_iff]
    have a := h true
    have b := h false
    simp at a b
    constructor <;> linarith
  · apply target.mpr
    intro i
    have a := min_le_left (n-x) (f-y)
    have b := min_le_right (n-x) (f-y)
    cases i <;> simp <;> linarith

def near (n f s c α t : ℝ) := pair n f (min s (t+α)) s c
def presence (n f s c β t : ℝ) := pair n f (min s (t+β)) (min s (t+β)) c

/-- Theorem 4.4. The late tie is a whole interval, not just a point. -/
theorem priority {n f s α β : ℝ} (nf : n < f) (ab : α < β) (c t : ℝ) :
    let A := near n f s c α t
    let B := presence n f s c β t
    let cut := s-(f-n)-β
    (A < B ↔ t < cut) ∧ (B < A ↔ cut < t ∧ t < s-α) ∧
    (A = B ↔ t = cut ∨ s-α ≤ t) := by
  simp only [near, presence, pair_eq]
  rw [min_eq_left (sub_le_sub_right nf.le (min s (t+β)))]
  simp only [min_def]
  split_ifs <;> grind

/-- Exact latest launches and the longer interval of net benefit (pp. 5–6). -/
theorem truck_dates (t : ℝ) :
    let A := near 1 (8/5) (7/5) (1/10) (1/10) t
    let B := presence 1 (8/5) (7/5) (1/10) (1/2) t
    (0 ≤ A ↔ t ≤ 4/5) ∧ (0 ≤ B ↔ t ≤ 2/5) ∧
    (-2/5 ≤ A ↔ t ≤ 6/5) ∧ (A < B ↔ t < 3/10) ∧
    (B < A ↔ 3/10 < t ∧ t < 13/10) := by
  have cmp := priority (n:=1) (f:=8/5) (s:=7/5) (α:=1/10) (β:=1/2)
    (by norm_num) (by norm_num) (1/10) t
  dsimp only
  rw [cmp.1,cmp.2.1]
  norm_num [near, presence, pair_eq, le_sub_iff_add_le, le_min_iff, sub_le_iff_le_add,
    min_le_iff]
  grind

theorem negative_value :
    near 1 (8/5) (7/5) (1/10) (27/20) 0 < pair 1 (8/5) (7/5) (7/5) 0 ∧
    near 1 (8/5) 1 (1/10) (19/20) 0 < 0 ∧ pair 1 (8/5) 1 1 0 = 0 := by
  norm_num [near, pair_eq, min_def]

/-- Channel codes 0,1,2 denote A (near), C (far), B (either).
The values below use the joint observation model, not an additive score. -/
def bits (jobs : Finset ℕ) (f : ℝ) :=
  margin (fun i : Bool => if i then 1 else f)
    (first jobs (fun j i => j = 2 ∨ j = (if i then 0 else 1)) (fun _ => 1/5) (7/5)) 0

theorem bits_eq (jobs : Finset ℕ) (f : ℝ) :
    bits jobs f = pair 1 f
      (if 2 ∈ jobs ∨ 0 ∈ jobs then 1/5 else 7/5)
      (if 2 ∈ jobs ∨ 1 ∈ jobs then 1/5 else 7/5) 0 := by
  unfold bits pair
  congr 1
  funext i
  apply le_antisymm
  · rw [first_le]
    cases i <;> simp <;> split_ifs <;> grind
  · have h := (first_le jobs (fun j i => j = 2 ∨ j = (if i then 0 else 1))
        (fun _ => 1/5) (7/5) i _).mp le_rfl
    cases i <;> simp at * <;> split_ifs <;> grind

theorem interactions :
    bits {0,1} (8/5) - bits {0} (8/5) - bits {1} (8/5) + bits ∅ (8/5) = 3/5 ∧
    bits {0,2} (8/5) - bits {0} (8/5) - bits {2} (8/5) + bits ∅ (8/5) = -3/5 ∧
    bits {0} 1 = bits ∅ 1 ∧ bits {1} 1 = bits ∅ 1 ∧ bits {0,1} 1 - bits ∅ 1 = 6/5 := by
  norm_num [bits_eq, pair_eq, min_def]

end TST.V10.Observation
