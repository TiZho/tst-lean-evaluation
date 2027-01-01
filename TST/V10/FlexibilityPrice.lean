module

public import TST.V10.CollectivePrice
public import TST.V10.FlexibilityGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Flexibility
open Finset
open scoped Classical


open Projection Filter Topology
variable {E T : Type*} [Fintype E] [Fintype T] [Nonempty T]
variable (b : T → E → ℝ)

def incidence (t : T) (i : E) : ℝ := if b t i = high b i then 1 else 0

/-- The pointwise peaks are all assumed positive after discarding unused axes. -/
theorem threshold (pos : ∀ i, 0 < high b i) :
    ∃ τ : ℝ, IsLeast {r | plan (incidence b) 1 1 r} τ ∧
      ∀ p : ℝ, (∃ a, flex b p a ∧ a < ∑ i, high b i) ↔ p < τ := by
  have one : 0 ≤ (1 : T → ℝ) := fun _ => zero_le_one
  have ok : ∃ a, plan (incidence b) 1 1 a := by
    refine ⟨_,1,one,fun i => ?_,le_rfl⟩
    obtain ⟨t,m,h⟩ := exists_mem_eq_sup' univ_nonempty (fun t => b t i)
    have e : b t i = high b i := h.symm
    have le := single_le_sum (f := fun t => (1 : T → ℝ) t * incidence b t i)
      (fun t _ => by simp [incidence]; split <;> simp) m
    simpa [incidence,e] using le
  obtain ⟨v,hv,best⟩ := strong (incidence b) _ one _ ok
  let τ := dot v 1
  obtain ⟨w,hw,cover,price⟩ := best.1
  have value : τ = ∑ i, v i := by simp [τ,dot]
  refine ⟨τ,best,fun p => ⟨?_,?_⟩⟩
  · rintro ⟨a,⟨z,_,y,hy,h,ha⟩,lt⟩
    by_contra! hτ
    let u := fun i => max 0 (high b i-z i)
    have un (i) : 0 ≤ u i := le_max_left _ _
    have localCap (t : T) : ∑ i, u i * incidence b t i ≤ y := by
      refine le_trans (sum_le_sum ?_) (h t)
      intro i _
      unfold incidence
      split
      · next e => simp [u,e]
      simp
    have le := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (cover i) (un i)
    simp only [Pi.one_apply,mul_one,mul_sum] at le
    rw [sum_comm (f := fun i t => u i * (w t * incidence b t i))] at le
    have bound : ∑ i, u i ≤ (∑ t, w t)*y := by
      rw [sum_mul]
      refine le.trans (sum_le_sum ?_)
      intro t _
      simpa only [mul_sum,mul_left_comm (w t)] using
        mul_le_mul_of_nonneg_left (localCap t) (hw t)
    have req : (∑ i, high b i) - ∑ i, z i ≤ ∑ i, u i := by
      rw [← sum_sub_distrib]
      exact sum_le_sum fun i _ => le_max_right _ _
    have wp : ∑ t, w t ≤ p := by simpa [dot] using price.trans hτ
    linarith [mul_le_mul_of_nonneg_right wp hy]
  intro cheap
  have small : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ i, y*v i < high b i ∧
      ∀ t, b t i ≠ high b i → y*v i < high b i-b t i := by
    have near (i : E) (x : ℝ) (hx : 0 < x) :
        ∀ᶠ y in 𝓝[>] (0:ℝ), y*v i < x := by
      apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
      exact (isOpen_lt (by fun_prop : Continuous (fun y : ℝ => y*v i))
        continuous_const).mem_nhds (by simpa)
    apply eventually_all.mpr
    intro i
    apply (near i _ (pos i)).and
    apply eventually_all.mpr
    intro t
    by_cases h : b t i = high b i
    · exact Eventually.of_forall fun _ he => (he h).elim
    exact (near i _ (sub_pos.mpr ((upperRow b t i).lt_of_ne h))).mono fun _ l _ => l
  obtain ⟨y,h,hy⟩ := (small.and self_mem_nhdsWithin).exists
  have yp : 0 < y := hy
  let z := fun i => high b i-y*v i
  refine ⟨(∑ i, z i)+p*y,⟨z,fun i => sub_nonneg.mpr (h i).1.le,y,yp.le,?_,le_rfl⟩,?_⟩
  · intro t
    have l := mul_le_mul_of_nonneg_left (hv.2 t) yp.le
    simp only [Pi.one_apply,mul_one,dot,mul_sum] at l
    refine le_trans (sum_le_sum ?_) l
    intro i _
    by_cases e : b t i = high b i
    · simp [incidence,z,e,max_eq_right (mul_nonneg yp.le (hv.1 i))]
    simp [incidence,z,e]
    linarith [(h i).2 t e]
  unfold z
  rw [sum_sub_distrib,← mul_sum,← value]
  nlinarith

end TST.V10.Flexibility
