module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.Bottleneck
open Finset

/-- 34.2. The index set consists of distinct real exponents. The witness
contains all positive zeros, and its cardinality is strictly below L. -/
theorem power_zeros (s : Finset ℝ) (v : ℝ → ℝ) (ne : s.Nonempty)
    (nz : ∀ e ∈ s, v e ≠ 0) :
    ∃ Z : Finset ℝ, Z.card < s.card ∧
      ∀ x : ℝ, 0 < x → (∑ e ∈ s, v e * x ^ e) = 0 → x ∈ Z := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp at ne
  | @insert b s hb ih =>
    have vb := nz b (mem_insert_self _ _)
    rw [card_insert_of_notMem hb]
    by_cases nonempty : s.Nonempty
    · let w (e : ℝ) := v e * (e - b)
      have good (e : ℝ) (he : e ∈ s) : w e ≠ 0 :=
        mul_ne_zero (nz e (mem_insert_of_mem he)) (sub_ne_zero.mpr (by rintro rfl; contradiction))
      obtain ⟨D, size, roots⟩ := ih w nonempty good
      let F (x : ℝ) := v b + ∑ e ∈ s, v e * x ^ (e - b)
      let G (x : ℝ) := (∑ e ∈ s, w e * x ^ e) / x ^ b / x
      have diff (x : ℝ) (hx : 0 < x) : HasDerivAt F (G x) x := by
        unfold F G
        rw [sum_div, sum_div]
        apply HasDerivAt.const_add
        apply HasDerivAt.fun_sum
        intro e _
        have d := (Real.hasDerivAt_rpow_const (x := x) (p := e - b) (.inl hx.ne')).const_mul (v e)
        convert d using 1
        rw [Real.rpow_sub_one hx.ne', Real.rpow_sub hx]
        unfold w
        ring
      let S := {x : ℝ | 0 < x ∧ (∑ e ∈ insert b s, v e * x ^ e) = 0}
      have zero {x : ℝ} (h : x ∈ S) : F x = 0 := by
        have hx := h.1
        have eq := congrArg (fun y : ℝ => y / x ^ b) h.2
        simp only [sum_insert hb, add_div, mul_div_cancel_right₀ _
          (Real.rpow_pos_of_pos hx b).ne', sum_div, zero_div] at eq
        simpa only [F, Real.rpow_sub hx, ← mul_div_assoc] using eq
      have bound (z : Finset ℝ) (sub : (z : Set ℝ) ⊆ S) : z.card ≤ D.card + 1 := by
        apply card_le_of_interleaved
        intro x hx y hy lt _
        have pos := (sub hx).1
        have cont : ContinuousOn F (Set.Icc x y) :=
          fun t ht => (diff t (pos.trans_le ht.1)).continuousAt.continuousWithinAt
        obtain ⟨u, hu, eq⟩ := exists_hasDerivAt_eq_zero (f' := G) lt cont
          ((zero (sub hx)).trans (zero (sub hy)).symm) (fun t ht => diff t (pos.trans ht.1))
        have pu := pos.trans hu.1
        unfold G at eq
        rw [div_eq_zero_iff, or_iff_left pu.ne', div_eq_zero_iff,
          or_iff_left (Real.rpow_pos_of_pos pu b).ne'] at eq
        exact ⟨u, roots u pu eq, hu⟩
      have fin : S.Finite := by
        by_contra inf
        obtain ⟨z, sub, card⟩ := Set.Infinite.exists_subset_card_eq inf (D.card + 2)
        have le := bound z sub
        omega
      refine ⟨fin.toFinset, ?_, fun _ hx h => fin.mem_toFinset.mpr ⟨hx, h⟩⟩
      have le := bound fin.toFinset (by simp)
      omega
    · rw [not_nonempty_iff_eq_empty.mp nonempty]
      refine ⟨∅, by simp, fun x hx h => ?_⟩
      simp [vb, (Real.rpow_pos_of_pos hx b).ne'] at h

/-- A finite sum before collecting coincident exponents. -/
def powers {ι : Type*} (s : Finset ι) (v e : ι → ℝ) (x : ℝ) :=
  ∑ i ∈ s, v i * x ^ e i

theorem collect_powers {ι : Type*} (s : Finset ι) (v e : ι → ℝ) :
    ∃ (t : Finset ℝ) (w : ℝ → ℝ), (∀ b ∈ t, w b ≠ 0) ∧
      ∀ x, powers s v e x = ∑ b ∈ t, w b * x ^ b := by
  let w (b : ℝ) := ∑ i ∈ s with e i = b, v i
  refine ⟨(s.image e).filter (fun b => w b ≠ 0), w, fun b h => (mem_filter.mp h).2, ?_⟩
  intro x
  have maps : ∀ i ∈ s, e i ∈ s.image e := fun _ h => mem_image_of_mem e h
  unfold powers
  rw [← sum_fiberwise_of_maps_to maps, sum_filter]
  apply sum_congr rfl
  intro b _
  have eq : (∑ i ∈ s with e i = b, v i * x ^ e i) = w b * x ^ b := by
    unfold w
    rw [sum_mul]
    exact sum_congr rfl fun i h => by rw [(mem_filter.mp h).2]
  rw [eq]
  split <;> simp_all

end TST.Bottleneck
