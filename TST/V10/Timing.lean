module

public import TST.V10.LoopPreparation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Timing

/-- Two mutually exclusive branches need a and c units before H.
Only the allocations x,y preceding the answer at t compete for capacity. -/
def Plan (H t R a c : ℝ) :=
  ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ R*t ∧
    a ≤ x+R*(H-t) ∧ c ≤ y+R*(H-t)

def rate (H t a c : ℝ) := max (max a c / H) ((a+c)/(2*H-t))

variable {H t R a c : ℝ}

/-- Equation (8), including the instant and last-moment answers. -/
theorem plan_iff (hp : 0 < H) (ht : t ∈ Set.Icc 0 H) (hr : 0 ≤ R) :
    Plan H t R a c ↔ rate H t a c ≤ R := by
  obtain ⟨lo,hi⟩ := ht
  have pos : 0 < 2*H-t := by linarith
  rw [rate, max_le_iff, div_le_iff₀ hp, max_le_iff, div_le_iff₀ pos]
  constructor
  · rintro ⟨x,y,hx,hy,shared,one,two⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨one,two⟩,both⟩
    refine ⟨max 0 (a-R*(H-t)), max 0 (c-R*(H-t)), le_max_left _ _, le_max_left _ _, ?_,
      sub_le_iff_le_add.mp (le_max_right _ _), sub_le_iff_le_add.mp (le_max_right _ _)⟩
    have nonneg := mul_nonneg hr lo
    simp only [max_def]
    split_ifs <;> linarith

theorem latest (hp : 0 < H) (ht : t ∈ Set.Icc 0 H) (hr : 0 < R) :
    Plan H t R a c ↔ max a c ≤ R*H ∧ t ≤ min H (2*H - (a+c)/R) := by
  have hi := ht.2
  rw [plan_iff hp ht hr.le, rate, max_le_iff, div_le_iff₀ hp,
    div_le_iff₀ (show 0 < 2*H-t by linarith), le_min_iff, and_iff_right hi,
    le_sub_comm, div_le_iff₀' hr]

/-- Whenever question 1 has a smaller maximum but a larger total than
question 2, the comparison reduces to a single linear inequality in time. -/
theorem switch_iff {d e : ℝ} (hp : 0 < H) (ht : t ∈ Set.Icc 0 H)
    (low : max a c < max d e) (high : d+e < a+c) :
    (rate H t a c < rate H t d e ↔ (a+c)*H < max d e*(2*H-t)) ∧
    (rate H t d e < rate H t a c ↔ max d e*(2*H-t) < (a+c)*H) := by
  have pos : 0 < 2*H-t := by linarith [ht.2]
  have first := div_lt_div_of_pos_right low hp
  have second := div_lt_div_of_pos_right high pos
  unfold rate
  rw [← div_lt_div_iff₀ pos hp, ← div_lt_div_iff₀ hp pos]
  constructor
  · rw [max_lt_iff, lt_max_iff, lt_max_iff]
    exact ⟨fun h => h.2.resolve_right second.not_gt, fun h => ⟨Or.inl first, Or.inl h⟩⟩
  · rw [max_lt_iff, lt_max_iff, lt_max_iff]
    exact ⟨fun h => h.1.resolve_left first.not_gt, fun h => ⟨Or.inr h, Or.inr second⟩⟩

theorem compensate (ht : t ∈ Set.Icc (0 : ℝ) 10) {b : ℝ} (hb : b ∈ Set.Icc (9 : ℝ) 10) :
    let g := 16-(b-6)^2
    Plan 10 t 1 g g ↔ max 9 (6+Real.sqrt (6+t/2)) ≤ b := by
  intro g
  have pos : 0 < 2*10-t := by linarith [ht.2]
  have small : g ≤ 1*10 := by unfold g; nlinarith [hb.1]
  rw [plan_iff (by norm_num) ht zero_le_one, rate, max_self, max_le_iff,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 10), and_iff_right small,
    div_le_iff₀ pos, max_le_iff, and_iff_right hb.1, show 6+Real.sqrt (6+t/2) ≤ b ↔ Real.sqrt (6+t/2) ≤ b-6 by constructor <;> intro i <;> linarith,
    Real.sqrt_le_iff, and_iff_right (show 0 ≤ b-6 by linarith [hb.1])]
  unfold g
  constructor <;> intro cond <;> linarith

end TST.V10.Timing
