module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Thermal
open scoped Classical

/-! 8.4–5. The hot side is hidden. A rule chooses one command per side,
and must be constant without localisation. The cold side is safe by contract. -/

def duration (H t : ℝ) (rule : Bool → Bool) (side : Bool) :=
  if rule side = side then min H t else H

def Safe (detail : Bool) (B y u k v H t : ℝ) :=
  ∃ rule : Bool → Bool, (detail = false → ∀ i j, rule i = rule j) ∧
    ∀ side err shock slope, |err| ≤ u → 0 ≤ shock → shock ≤ k →
      0 ≤ slope → slope ≤ v →
      y + err + shock + slope * duration H t rule side < B

def threshold (B y u v time : ℝ) := max 0 (B-y-u-v*time)

variable {B y u k v H t : ℝ}

theorem peak_iff (detail : Bool) (hu : 0 ≤ u) (hk : 0 ≤ k) (hv : 0 ≤ v)
    (hH : 0 ≤ H) (ht : 0 ≤ t) :
    Safe detail B y u k v H t ↔
      k < threshold B y u v (if detail then min H t else H) := by
  rw [threshold,lt_max_iff,or_iff_right (not_lt.mpr hk)]
  constructor
  · rintro ⟨rule,h,r⟩
    have peak (i) := r i u k v (by rw [abs_of_nonneg hu]) hk le_rfl hv le_rfl
    cases detail
    · have miss : ∃ i, rule i ≠ i := by
        by_contra! h'
        have := h rfl true false
        simp [h'] at this
      obtain ⟨i,hi⟩ := miss
      specialize peak i
      simp only [duration,ite_eq_right hi] at peak
      simp only [Bool.false_eq_true,ite_false]
      linarith
    · have le : min H t ≤ duration H t rule true := by
        unfold duration
        split
        · exact le_rfl
        exact min_le_left _ _
      simp only [ite_true]
      linarith [peak true,mul_le_mul_of_nonneg_left le hv]
  · intro h
    let rule := fun i : Bool => if detail then i else false
    refine ⟨rule,by intro eq i j; simp [rule,eq],?_⟩
    intro i e w m he _ hw hm hmv
    have le : duration H t rule i ≤ (if detail then min H t else H) := by
      cases detail
      · unfold duration
        split
        · exact min_le_left _ _
        exact le_rfl
      · simp [duration,rule]
    have pos : 0 ≤ duration H t rule i := by
      unfold duration
      split
      · exact le_min hH ht
      exact hH
    linarith [(abs_le.mp he).2,mul_le_mul hmv le pos hv]

theorem deadline {s τ d : ℝ} (hk : 0 ≤ k) (hv : 0 < v)
    (need : threshold B y u v H ≤ k) :
    k < threshold B y u v (min H (s+τ+d)) ↔ s < (B-y-u-k)/v-τ-d := by
  unfold threshold at *
  rw [lt_max_iff,or_iff_right (not_lt.mpr hk),lt_sub_iff_add_lt (a := s),lt_sub_iff_add_lt (a := s+d),
    lt_div_iff₀ hv]
  have h := (le_max_right _ _).trans need
  rcases le_total H (s+τ+d) with h'|h'
  · rw [min_eq_left h']
    constructor <;> intro <;> linarith [mul_le_mul_of_nonneg_left h' hv.le]
  rw [min_eq_right h']
  constructor <;> intro <;> linarith

theorem last_start (s : ℕ) (cut : ℝ) :
    (s : ℝ) < cut ↔ (s : ℤ) ≤ ⌈cut⌉ - 1 := by
  rw [← Int.cast_natCast,← Int.lt_ceil]
  omega

/-- w units completed before the signal, r slots consumed after the signal. -/
def Finish (τ D a w : ℕ) := ∃ r : ℕ, w+r = τ ∧ a+r ≤ D

theorem preparation (τ D a w : ℕ) (ha : a ≤ D) (hw : w ≤ τ) :
    Finish τ D a w ↔ τ - (D-a) ≤ w := by
  unfold Finish
  constructor
  · rintro ⟨r,h,e⟩
    omega
  exact fun _ => ⟨τ-w,by omega,by omega⟩

theorem least_work (τ D a : ℕ) (ha : a ≤ D) :
    (∃ w, w ≤ min a τ ∧ Finish τ D a w) ↔ τ - (D-a) ≤ min a τ := by
  constructor
  · rintro ⟨w,h,f⟩
    exact ((preparation _ _ _ _ ha (le_min_iff.mp h).2).mp f).trans h
  exact fun h => ⟨_,h,(preparation _ _ _ _ ha (Nat.sub_le _ _)).mpr le_rfl⟩

theorem band (y : ℝ) :
    (Safe false 80 y 1 2 1 10 3 ↔ y < 67) ∧
    (Safe true 80 y 1 2 1 10 3 ↔ y < 74) ∧
    (Safe true 80 y 1 2 1 10 4 ↔ y < 73) := by
  simp only [peak_iff _ (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 10) (by norm_num : (0:ℝ) ≤ 3),
    peak_iff _ (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 2)
    (by norm_num : (0:ℝ) ≤ 1) (by norm_num : (0:ℝ) ≤ 10) (by norm_num : (0:ℝ) ≤ 4)]
  norm_num [threshold, lt_max_iff, min_def]
  constructor
  · constructor <;> intro <;> linarith
  constructor <;> constructor <;> intro <;> linarith

theorem critical (s : ℕ) :
    (Safe true 80 72 1 2 1 10 (s+2+1) ↔ s ≤ 1) ∧
    (Finish 2 3 2 1 ∧ ¬ Finish 2 3 2 0) := by
  refine ⟨?_,⟨1,rfl,le_rfl⟩,by simp [Finish]⟩
  rw [peak_iff _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])]
  change 2 < threshold 80 72 1 1 (min 10 ((s:ℝ)+2+1)) ↔ _
  rw [deadline (by norm_num) (by norm_num) (by norm_num [threshold])]
  norm_num
  exact_mod_cast (show s < 2 ↔ s ≤ 1 by omega)

end TST.V10.Thermal
