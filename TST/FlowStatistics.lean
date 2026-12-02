module

public import TST.ContractionError

@[expose] public section
namespace TST.FlowStatistics
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

open Finset
variable {I : Type*} [Fintype I] [Nonempty I]

/-- 8.1. A et R sont les volumes additifs des fenêtres disjointes. -/
theorem aggregation (A R : I → ℝ) (pos : ∀ i, 0 < R i) :
    let α := fun i => A i / R i
    let n : ℝ := Fintype.card I
    let m := (∑ i, α i) / n
    let w := (∑ i, R i) / n
    let c := (∑ i, (α i-m)*(R i-w)) / n
    let q := (∑ i, A i) / ∑ i, R i
    q = (∑ i, α i * R i) / (∑ i, R i) ∧ q = m + c/w ∧
      univ.inf' univ_nonempty α ≤ q ∧ q ≤ univ.sup' univ_nonempty α := by
  intro α n m w c q
  have np : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have rp : 0 < ∑ i, R i := sum_pos (fun i _ => pos i) univ_nonempty
  have eq (i) : α i * R i = A i := div_mul_cancel₀ _ (pos i).ne'
  refine ⟨by simp only [eq,q], ?_, (le_div_iff₀ rp).mpr ?_, (div_le_iff₀ rp).mpr ?_⟩
  · have center : ∑ i, (α i-m)*(R i-w) =
        (∑ i, A i) - (∑ i, α i)*w - m*(∑ i, R i) + n*(m*w) := by
      simp only [sub_mul,mul_sub,sum_sub_distrib,eq,← sum_mul,← mul_sum,sum_const,
        card_univ,nsmul_eq_mul,n]
      ring
    unfold c q
    rw [center]
    unfold m w
    field_simp
    ring
  · rw [mul_sum]
    exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right
      (inf'_le α (mem_univ i)) (pos i).le).trans_eq (eq i)
  · rw [mul_sum]
    exact sum_le_sum fun i _ => (eq i).symm.le.trans
      (mul_le_mul_of_nonneg_right (le_sup' α (mem_univ i)) (pos i).le)

/-- 8.4. Même lorsque R = 0, le couple (v,b) reste inversible si v > 0. -/
theorem coordinates (A R : ℝ) (ha : 0 ≤ A) (hr : 0 ≤ R) (pos : 0 < A+R) :
    let v := A+R
    let b := (A-R)/v
    b ∈ Set.Icc (-1) 1 ∧ A-R = b*v ∧ A = v*(1+b)/2 ∧ R = v*(1-b)/2 ∧
      (0 < R → b = (A/R-1)/(A/R+1)) := by
  intro v b
  have eq : b*v = A-R := div_mul_cancel₀ _ pos.ne'
  refine ⟨⟨(le_div_iff₀ pos).mpr (by linarith), (div_le_iff₀ pos).mpr (by linarith)⟩,
    eq.symm, by unfold v at *; linarith, by unfold v at *; linarith, fun rp => ?_⟩
  unfold b v
  field_simp

end TST.FlowStatistics
