module

public import TST.V10.Question
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.V10.TwoSites
open Timing Finset

variable {b t : ℝ}

private def cost (b x : ℝ) :=
  max (36-x^2) 0 + max (16-(b-x)^2) 0 + (max (36-x^2) 0 + max (9-(b-x)^2) 0)

private theorem lower (hb : b ∈ Set.Icc (9 : ℝ) 10) {x : ℝ} (hx : x ∈ Set.Icc 0 b) :
    16-(b-6)^2 ≤ cost b x := by
  have a := le_max_left (36-x^2) (0 : ℝ)
  have c := le_max_left (16-(b-x)^2) (0 : ℝ)
  have d := le_max_right (9-(b-x)^2) (0 : ℝ)
  unfold cost
  rcases le_total 6 x with h | h
  · have u : (b-x)^2 ≤ (b-6)^2 := by nlinarith [hx.2]
    linarith only [c,d,u,le_max_right (36-x^2) (0 : ℝ)]
  rcases le_total x 5 with j | j
  · have u : x^2 ≤ 25 := by nlinarith [hx.1]
    linarith only [a,d,u,sq_nonneg (b-6),le_max_right (16-(b-x)^2) (0 : ℝ)]
  have u := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 18+3*x-2*b by linarith [hb.2])
  linarith only [a,c,d,u]

private theorem at_six (hb : b ∈ Set.Icc (9 : ℝ) 10) : cost b 6 = 16-(b-6)^2 := by
  have lo : 9 ≤ (b-6)^2 := by nlinarith [hb.1]
  have hi : (b-6)^2 ≤ 16 := by nlinarith [hb.1,hb.2]
  norm_num [cost, max_eq_left (sub_nonneg.mpr hi), max_eq_right (sub_nonpos.mpr lo)]

theorem location_work (hb : b ∈ Set.Icc (9 : ℝ) 10) :
    Table {(6,4),(6,3)} b (16-(b-6)^2) ∧ Table {(4,6),(3,6)} b (16-(b-6)^2) := by
  have six : (6 : ℝ) ∈ Set.Icc 0 b := ⟨by norm_num, by linarith [hb.1]⟩
  have reflect : ∀ x ∈ Set.Icc 0 b, b-x ∈ Set.Icc 0 b :=
    fun _ hx => ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  have one (x : ℝ) : loss {(6,4),(6,3)} firstStock secondStock 1 1 b x = cost b x := by
    norm_num [cost, loss, sum_insert, firstStock, secondStock, deficit]
  have two (x : ℝ) : loss {(4,6),(3,6)} firstStock secondStock 1 1 b x = cost b (b-x) := by
    norm_num [cost, loss, sum_insert, firstStock, secondStock, deficit, sub_sub_cancel]
    ring
  constructor
  · apply certify (p:=firstStock) (r:=secondStock) zero_lt_one zero_lt_one
      (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) six ((one 6).trans (at_six hb))
    intro z _ hz
    rw [one]
    exact lower hb hz
  · apply certify (p:=firstStock) (r:=secondStock) zero_lt_one zero_lt_one
      (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (reflect 6 six)
    · rw [two, sub_sub_cancel, at_six hb]
    intro z _ hz
    rw [two]
    exact lower hb (reflect z hz)

/-- Unit preparation rate. The condition includes all real announcements
on the two branches, via the minimum-work certificates. -/
theorem location_iff (ht : t ∈ Set.Icc (0 : ℝ) 10) (hb : b ∈ Set.Icc (9 : ℝ) 10) :
    Plan 10 t 1 (required {(6,4),(6,3)} b) (required {(4,6),(3,6)} b) ↔
      max 9 (6+Real.sqrt (6+t/2)) ≤ b := by
  obtain ⟨one,two⟩ := location_work hb
  rw [one.value, two.value]
  exact compensate ht hb

theorem location_deadline (ht : t ∈ Set.Icc (0 : ℝ) 10) :
    Plan 10 t 1 (required {(6,4),(6,3)} 9) (required {(4,6),(3,6)} 9) ↔ t ≤ 6 := by
  rw [original12.value, original34.value, latest (by norm_num) ht zero_lt_one]
  norm_num [min_def]

end TST.V10.TwoSites
