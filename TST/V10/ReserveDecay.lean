module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveDecay
open Finset
open scoped Classical


open MeasureTheory Set Real
open intervalIntegral

/-- x is age at revelation, so the latest production has the smallest x. -/
def live (k x : ℝ) := exp (-k*x)
def last (P d : ℝ) := {x : ℝ | x ≤ d}.indicator (fun _ => P)
def capacity (k P d : ℝ) := P/k * (1-live k d)
def admissible (P T : ℝ) (u : ℝ → ℝ) :=
  IntervalIntegrable u volume 0 T ∧ ∀ x ∈ Icc 0 T, 0 ≤ u x ∧ u x ≤ P

variable {k P T d A : ℝ}

theorem last_ok (hP : 0 ≤ P) (hT : 0 ≤ T) : admissible P T (last P d) := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (intervalIntegrable_const (c := P))).indicator measurableSet_Iic
  intro x _
  by_cases h : x ≤ d <;> simp [last,Set.indicator,h,hP]

theorem gross (hd : d ∈ Icc 0 T) : (∫ x in (0 : ℝ)..T, last P d x) = P*d := by
  unfold last
  rw [intervalIntegral.integral_indicator hd]
  simp [mul_comm]

theorem effective (hk : 0 < k) (hd : d ∈ Icc 0 T) :
    (∫ x in (0 : ℝ)..T, last P d x * live k x) = capacity k P d := by
  have eq : (fun x => last P d x * live k x) =
      {x : ℝ | x ≤ d}.indicator (fun x => P * live k x) := by
    funext x
    by_cases h : x ≤ d <;> simp [last,Set.indicator,h]
  rw [eq,intervalIntegral.integral_indicator hd,intervalIntegral.integral_const_mul]
  have der (x : ℝ) (_ : x ∈ uIcc 0 d) :
      HasDerivAt (fun y => live k y / (-k)) (live k x) x := by
    have e := (((hasDerivAt_id' x).const_mul (-k)).exp).div_const (-k)
    simpa [live,hk.ne'] using e
  rw [integral_eq_sub_of_hasDerivAt der (by unfold live; exact
    (by fun_prop : Continuous (fun x => exp (-k*x))).intervalIntegrable _ _)]
  simp [capacity,live]
  field_simp
  ring

/-- At any proposed cutoff, the last interval maximizes surplus at its boundary price. -/
theorem rearrange (hk : 0 < k) (hP : 0 ≤ P) (hd : d ∈ Icc 0 T)
    {u : ℝ → ℝ} (hu : admissible P T u) :
    (∫ x in (0 : ℝ)..T, u x * live k x) - live k d * (∫ x in (0 : ℝ)..T, u x) ≤
      capacity k P d - live k d * (P*d) := by
  have ht := hd.1.trans hd.2
  have hl := last_ok (d := d) hP ht
  have cont : Continuous (live k) := by unfold live; fun_prop
  have le : (∫ x in (0 : ℝ)..T, u x * live k x - live k d * u x) ≤
      ∫ x in (0 : ℝ)..T, last P d x * live k x - live k d * last P d x := by
    refine intervalIntegral.integral_mono_on ht
      ((hu.1.mul_continuousOn cont.continuousOn).sub (hu.1.const_mul _))
      ((hl.1.mul_continuousOn cont.continuousOn).sub (hl.1.const_mul _)) ?_
    intro x hx
    by_cases h : x ≤ d
    · have l : live k d ≤ live k x := exp_le_exp.mpr (by nlinarith)
      simp [last,Set.indicator,h]
      nlinarith [(hu.2 x hx).2]
    have l : live k x ≤ live k d := exp_le_exp.mpr (by nlinarith)
    simp [last,Set.indicator,h]
    nlinarith [(hu.2 x hx).1]
  rw [intervalIntegral.integral_sub (hu.1.mul_continuousOn cont.continuousOn) (hu.1.const_mul _),
    intervalIntegral.integral_sub (hl.1.mul_continuousOn cont.continuousOn) (hl.1.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    effective hk hd,gross hd] at le
  exact le

def costs (k P T A : ℝ) : Set ℝ := {r | ∃ u, admissible P T u ∧
  A ≤ (∫ x in (0 : ℝ)..T, u x * live k x) ∧ (∫ x in (0 : ℝ)..T, u x) = r}

theorem cutoff (hk : 0 < k) (hP : 0 < P) (hT : 0 ≤ T) :
    (costs k P T A).Nonempty ↔ A ≤ capacity k P T := by
  constructor
  · rintro ⟨_,u,hu,h,_⟩
    have cont : Continuous (live k) := by unfold live; fun_prop
    have hl := last_ok (d := T) hP.le hT
    refine h.trans (le_trans ?_ (effective hk (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩)).le)
    apply intervalIntegral.integral_mono_on hT (hu.1.mul_continuousOn cont.continuousOn)
      (hl.1.mul_continuousOn cont.continuousOn)
    intro x hx
    exact mul_le_mul_of_nonneg_right (by simpa [last,Set.indicator,hx.2] using (hu.2 x hx).2)
      (exp_pos _).le
  intro h
  have hd : T ∈ Icc 0 T := ⟨hT,le_rfl⟩
  exact ⟨_,_,last_ok hP.le hT,h.trans_eq (effective hk hd).symm,gross hd⟩

theorem optimum (hk : 0 < k) (hP : 0 < P) (hA : 0 ≤ A) (feas : A ≤ capacity k P T) :
    IsLeast (costs k P T A) (-P/k * log (1-k*A/P)) := by
  let y := 1-k*A/P
  have low : live k T ≤ y := by
    unfold capacity at feas
    unfold y
    field_simp at feas ⊢
    nlinarith
  have pos : 0 < y := lt_of_lt_of_le (exp_pos _) low
  let d := log y / (-k)
  have hd : d ∈ Icc 0 T := by
    constructor
    · exact div_nonneg_of_nonpos (log_nonpos pos.le
        (sub_le_self _ (div_nonneg (mul_nonneg hk.le hA) hP.le))) (neg_nonpos.mpr hk.le)
    apply (div_le_iff_of_neg (neg_neg_of_pos hk)).mpr
    rw [mul_comm]
    exact (le_log_iff_exp_le pos).mpr low
  have eq : capacity k P d = A := by
    have l : -k * d = log y := by unfold d; field_simp
    unfold capacity live
    rw [l,exp_log pos]
    unfold y
    field_simp
    ring
  have val : -P/k * log (1-k*A/P) = P*d := by
    change -P/k * log y = _
    unfold d
    field_simp
  rw [val]
  refine ⟨⟨_,last_ok hP.le (hd.1.trans hd.2),eq.ge.trans_eq (effective hk hd).symm,gross hd⟩,?_⟩
  rintro r ⟨u,hu,h,rfl⟩
  have l := rearrange hk hP.le hd hu
  rw [eq] at l
  exact le_of_mul_le_mul_left (by linarith) (show 0 < live k d from exp_pos _)

end TST.V10.ReserveDecay
