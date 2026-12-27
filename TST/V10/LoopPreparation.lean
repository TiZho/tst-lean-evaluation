module

public import TST.V10.Breakpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.V10.TwoSites
open Finset

variable {J : Type*} {k h L a e : ℝ}

/-- Normalized announcement coordinates a = k u L/B and e = h v L/A.
For L² = AB the physical volumes are exactly these two products. -/
theorem physical_volumes {A B u v : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hk : 0 < k) (hh : 0 < h) (root : L^2 = A*B) :
    let a := k*u*L/B
    let e := h*v*L/A
    u*(A-h*v) = a*(L-e)/k ∧ v*(B-k*u) = e*(L-a)/h := by
  dsimp only
  constructor
  · field_simp
    linarith only [congrArg (fun z => u*(A-h*v)*z) root]
  · field_simp
    linarith only [congrArg (fun z => v*(B-k*u)*z) root]

def raw (S : Finset J) (p r : J → ℝ) (k h L a e : ℝ) :=
  ∑ j ∈ S, (max (p j - a*(L-e)/k) 0 + max (r j - e*(L-a)/h) 0)

def MinimumWork (S : Finset J) (p r : J → ℝ) (k h L g : ℝ) :=
  IsLeast {z | ∃ a ∈ Set.Icc 0 L, ∃ e ∈ Set.Icc 0 L, raw S p r k h L a e = z} g

variable {S : Finset J} {p r : J → ℝ} {x g : ℝ}

theorem diagonal (S : Finset J) (p r : J → ℝ) (k h L x : ℝ) :
    raw S p r k h L x (L-x) = loss S p r k h L x := by
  simp only [raw, loss, deficit, sub_sub_cancel, sq]

/-- AM-GM provides a simultaneous improvement, even on the axes. -/
theorem dominate (hk : 0 < k) (hh : 0 < h) (ha : a ∈ Set.Icc 0 L)
    (he : e ∈ Set.Icc 0 L) (S : Finset J) (p r : J → ℝ) :
    ∃ x ∈ Set.Icc 0 L, loss S p r k h L x ≤ raw S p r k h L a e := by
  let x := (a+(L-e))/2
  obtain ⟨a0,al⟩ := ha
  obtain ⟨e0,el⟩ := he
  have first : a*(L-e) ≤ x^2 := by unfold x; linarith only [sq_nonneg (a-(L-e))]
  have second : e*(L-a) ≤ (L-x)^2 := by unfold x; linarith only [sq_nonneg (e-(L-a))]
  refine ⟨x, ⟨by unfold x; linarith, by unfold x; linarith⟩, ?_⟩
  apply sum_le_sum
  intro j _
  exact add_le_add (max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right first hk.le) _) le_rfl)
    (max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right second hh.le) _) le_rfl)

/-- A finite certificate proves the minimum for all real pairs of announcements. -/
theorem certify (hk : 0 < k) (hh : 0 < h) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hr : ∀ i ∈ S, 0 ≤ r i) (hx : x ∈ Set.Icc 0 L)
    (value : loss S p r k h L x = g)
    (lower : ∀ z ∈ candidates S p r k h L, z ∈ Set.Icc 0 L → g ≤ loss S p r k h L z) :
    MinimumWork S p r k h L g := by
  refine ⟨⟨x,hx,L-x,⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩,
    (diagonal S p r k h L x).trans value⟩, ?_⟩
  rintro _ ⟨a,ha,e,he,rfl⟩
  obtain ⟨y,hy,le⟩ := dominate hk hh ha he S p r
  obtain ⟨z,mem,z0,zl,bound⟩ := candidate_le hk hh hp hr hy.1 hy.2
  exact (lower z mem ⟨z0,zl⟩).trans (bound.trans le)

theorem minimum_work_exists (hk : 0 < k) (hh : 0 < h) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hr : ∀ i ∈ S, 0 ≤ r i) (hl : 0 ≤ L) :
    ∃ x ∈ candidates S p r k h L, x ∈ Set.Icc 0 L ∧
      MinimumWork S p r k h L (loss S p r k h L x) := by
  obtain ⟨x,mem,hx,best⟩ := finite_minimum hk hh hp hr hl
  exact ⟨x,mem,hx,certify hk hh hp hr hx rfl (fun z _ hz => best.2 ⟨z,hz,rfl⟩)⟩

end TST.V10.TwoSites
