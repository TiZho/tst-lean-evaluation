module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Observation
open Finset

/-! Note 04, pp. 2–5. The clear world is none. Policies specify whether the
irreversible order has been given by time t, including messages arriving at t. -/
variable {I X Y : Type*} {H : ℝ → Option I → X} {G : ℝ → Option I → Y}
  {s c m : ℝ} {u v T : I → ℝ}

def Dates (H : ℝ → Option I → X) (s : ℝ) (u : I → ℝ) :=
  ∀ i t, u i ≤ t ↔ s ≤ t ∨ H t (some i) ≠ H t none

def Policy (H : ℝ → Option I → X) (T : I → ℝ) (s c m : ℝ) :=
  ∃ r : Option I → ℝ, (∀ w, 0 ≤ r w) ∧ s ≤ r none ∧
    (∀ t x y, H t x = H t y → (r x ≤ t ↔ r y ≤ t)) ∧
    ∀ i, r (some i) + c + m ≤ T i

/-- It suffices to order at s on the clear branch. This also realizes
the earliest possible orders on *all* danger branches simultaneously. -/
theorem policy_iff (hs : 0 ≤ s) (hu : 0 ≤ u) (dates : Dates H s u) :
    Policy H T s c m ↔ ∀ i, u i + c + m ≤ T i := by
  constructor
  · rintro ⟨r,_,service,causal,ok⟩ i
    have le : u i ≤ r (some i) := by
      apply (dates i _).mpr
      by_cases eq : H (r (some i)) (some i) = H (r (some i)) none
      · exact Or.inl (service.trans ((causal _ _ _ eq).mp le_rfl))
      · exact Or.inr eq
    linarith [ok i]
  · intro ok
    let r : Option I → ℝ := fun w => w.elim s u
    have trigger (t : ℝ) (w : Option I) : r w ≤ t ↔ s ≤ t ∨ H t w ≠ H t none := by
      cases w with
      | none => simp [r]
      | some i => exact dates i t
    refine ⟨r, ?_, le_rfl, ?_, ok⟩
    · rintro (_|i)
      · exact hs
      · exact hu i
    · intro t x y eq
      rw [trigger, trigger, eq]

variable [Fintype I] [Nonempty I]

def margin (T u : I → ℝ) (c : ℝ) :=
  univ.inf' univ_nonempty (fun i => T i - u i - c)

theorem target : m ≤ margin T u c ↔ ∀ i, u i + c + m ≤ T i := by
  simp only [margin, le_inf'_iff, mem_univ, forall_const]
  constructor <;> intro h i <;> linarith [h i]

/-- Theorem 4.1, equation (2). For negative m this expresses relaxation. -/
theorem resolves_iff (hs : 0 ≤ s) (hu : 0 ≤ u) (dates : Dates H s u) :
    Policy H T s c m ↔ m ≤ margin T u c :=
  (policy_iff hs hu dates).trans target.symm

theorem earlier (T : I → ℝ) (c : ℝ) (h : v ≤ u) : margin T u c ≤ margin T v c := by
  apply target.mpr
  intro i
  have b := target.mp (le_refl (margin T u c)) i
  linarith [h i]

theorem refinement (T : I → ℝ) (c : ℝ) (old : Dates H s u) (new : Dates G s v)
    (fine : ∀ t x y, G t x = G t y → H t x = H t y) : margin T u c ≤ margin T v c := by
  apply earlier
  intro i
  exact (new i _).mpr (((old i _).mp le_rfl).imp_right (mt (fine _ _ _)))

def baseline (T : I → ℝ) (s : ℝ) := univ.inf' univ_nonempty T - s

def gain (T u : I → ℝ) (s : ℝ) :=
  univ.inf' univ_nonempty fun i => (T i - univ.inf' univ_nonempty T) + (s-u i)

/-- Theorem 4.2, equation (3), including the exact price of a forced mode. -/
theorem net_value (T u : I → ℝ) (s c : ℝ) :
    margin T u c - baseline T s = gain T u s - c := by
  have h (z : ℝ) : z ≤ margin T u c - baseline T s ↔ z ≤ gain T u s - c := by
    rw [le_sub_iff_add_le, target, le_sub_iff_add_le]
    simp only [gain, baseline, le_inf'_iff, mem_univ, forall_const]
    constructor <;> intro f i <;> linarith [f i]
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

theorem gain_bounds (T : I → ℝ) (hu : 0 ≤ u) (us : ∀ i, u i ≤ s) :
    0 ≤ gain T u s ∧ gain T u s ≤ s := by
  have low (i : I) := inf'_le T (mem_univ i)
  constructor
  · apply (le_inf'_iff _ _).mpr
    intro i _
    exact add_nonneg (sub_nonneg.mpr (low i)) (sub_nonneg.mpr (us i))
  · obtain ⟨i,hi,least⟩ := univ.exists_min_image T univ_nonempty
    have eq : T i ≤ univ.inf' univ_nonempty T := (le_inf'_iff _ _).mpr least
    unfold gain
    exact (inf'_le _ hi).trans (by linarith [show 0 ≤ u i from hu i])

theorem price (T u : I → ℝ) (s c : ℝ) :
    (margin T u c < baseline T s ↔ gain T u s < c) ∧
    max (baseline T s) (margin T u c) - baseline T s = max 0 (gain T u s - c) := by
  rw [← net_value, ← max_sub_sub_right, sub_self]
  exact ⟨by constructor <;> intro a <;> linarith [net_value T u s c], rfl⟩

/-- A missing signal stays indistinguishable until the service marker. -/
def launch (s t : ℝ) (delay : I → Option ℝ) (i : I) :=
  (delay i).elim s (fun d => min s (t+d))

/-- Theorem 4.3 in intersection form. Empty constraint sets impose no
deadline. A required missing answer makes the right side false. -/
theorem launch_iff (delay : I → Option ℝ) (t : ℝ) :
    m ≤ margin T (launch s t delay) c ↔
      ∀ i, T i - c - m < s → ∃ d, delay i = some d ∧ t ≤ T i - c - m - d := by
  rw [target]
  apply forall_congr'
  intro i
  unfold launch
  cases delay i with
  | none => simp; constructor <;> intro h <;> linarith
  | some d =>
    simp only [Option.elim_some, Option.some.injEq, exists_eq_left', min_def]
    split <;> constructor <;> intros <;> first | linarith | grind

theorem safety_only (T : I → ℝ) (c : ℝ) (h : Dates H 0 u) (hu : 0 ≤ u) :
    margin T u c = baseline T 0 - c := by
  have g := gain_bounds T hu (fun i => (h i 0).mpr (Or.inl le_rfl))
  linarith [net_value T u 0 c, g.1, g.2]

end TST.V10.Observation
