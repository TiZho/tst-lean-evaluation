module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace TST.V10.TwoSites
open Finset

variable {a b k h L x q : ℝ} {J : Type*}

def deficit (q k x : ℝ) := max (q - x^2/k) 0

def loss (S : Finset J) (p r : J → ℝ) (k h L x : ℝ) :=
  ∑ j ∈ S, (deficit (p j) k x + deficit (r j) h (L-x))

/-- Between consecutive breakpoints the positive part is either a
concave quadratic or identically zero. No differentiability is needed. -/
theorem deficit_chord (hk : 0 < k) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (ax : a ≤ x) (xb : x ≤ b) (split : Real.sqrt (k*q) ≤ a ∨ b ≤ Real.sqrt (k*q)) :
    (b-x)*deficit q k a + (x-a)*deficit q k b ≤ (b-a)*deficit q k x := by
  have sq := Real.sq_sqrt (mul_nonneg hk.le hq)
  rcases split with low | high
  · have zero (z : ℝ) (hz : a ≤ z) : deficit q k z = 0 := by
      apply max_eq_right
      apply sub_nonpos.mpr
      apply (le_div_iff₀ hk).mpr
      rw [mul_comm, ← sq]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (low.trans hz) 2
    rw [zero a le_rfl, zero b (ax.trans xb), zero x ax]
    simp
  · have pos (z : ℝ) (hz : a ≤ z) (le : z ≤ b) : deficit q k z = q - z^2/k := by
      apply max_eq_left
      apply sub_nonneg.mpr
      apply (div_le_iff₀ hk).mpr
      rw [mul_comm, ← sq]
      exact pow_le_pow_left₀ (ha.trans hz) (le.trans high) 2
    rw [pos a le_rfl (ax.trans xb), pos b (ax.trans xb) le_rfl, pos x ax xb]
    field_simp
    linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr ax) (sub_nonneg.mpr xb))
      (sub_nonneg.mpr (ax.trans xb))]

variable {S : Finset J} {p r : J → ℝ}

def candidates (S : Finset J) (p r : J → ℝ) (k h L : ℝ) : Finset ℝ :=
  insert 0 (insert L ((S.image fun j => Real.sqrt (k*p j)) ∪
    (S.image fun j => L - Real.sqrt (h*r j))))

theorem candidate_count (S : Finset J) (p r : J → ℝ) (k h L : ℝ) :
    (candidates S p r k h L).card ≤ 2*S.card + 2 := by
  unfold candidates
  refine (card_insert_le _ _).trans ?_
  rw [two_mul, show (2 : ℕ) = 1+1 from rfl, ← Nat.add_assoc]
  apply Nat.add_le_add_right
  refine (card_insert_le _ _).trans ?_
  exact Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _

theorem loss_chord (hk : 0 < k) (hh : 0 < h) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hr : ∀ i ∈ S, 0 ≤ r i) (ha : 0 ≤ a) (hb : b ≤ L) (ax : a ≤ x) (xb : x ≤ b)
    (none : ∀ c ∈ candidates S p r k h L, c ≤ a ∨ b ≤ c) :
    (b-x)*loss S p r k h L a + (x-a)*loss S p r k h L b ≤ (b-a)*loss S p r k h L x := by
  unfold loss
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have first := deficit_chord hk (hp i hi) ha ax xb (none _
    (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hi)))))
  have cut := none (L - Real.sqrt (h*r i))
    (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hi))))
  have second := deficit_chord hh (hr i hi) (sub_nonneg.mpr hb)
    (sub_le_sub_left xb L) (sub_le_sub_left ax L)
    (by rcases cut with lt | gt; exact Or.inr (by linarith); exact Or.inl (by linarith))
  linarith only [first, second]

/-- Every continuous choice is weakly dominated by a candidate inside [0,L]. -/
theorem candidate_le (hk : 0 < k) (hh : 0 < h) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hr : ∀ i ∈ S, 0 ≤ r i) (hx : 0 ≤ x) (xl : x ≤ L) :
    ∃ c ∈ candidates S p r k h L, 0 ≤ c ∧ c ≤ L ∧ loss S p r k h L c ≤ loss S p r k h L x := by
  let T := candidates S p r k h L
  have zero : 0 ∈ T := mem_insert_self _ _
  have top : L ∈ T := mem_insert_of_mem (mem_insert_self _ _)
  by_cases hit : x ∈ T
  · exact ⟨x, hit, hx, xl, le_rfl⟩
  let A := T.filter (· ≤ x)
  let B := T.filter (x ≤ ·)
  have az : 0 ∈ A := mem_filter.mpr ⟨zero, hx⟩
  have bl : L ∈ B := mem_filter.mpr ⟨top, xl⟩
  let a := A.max' ⟨0,az⟩
  let b := B.min' ⟨L,bl⟩
  have ma : a ∈ A := max'_mem _ _
  have mb : b ∈ B := min'_mem _ _
  obtain ⟨ia, ax⟩ := mem_filter.mp ma
  obtain ⟨ib, xb⟩ := mem_filter.mp mb
  have ha : 0 ≤ a := le_max' _ _ az
  have hb : b ≤ L := min'_le _ _ bl
  have sep (c) (hc : c ∈ T) : c ≤ a ∨ b ≤ c := by
    rcases le_total c x with le | le
    · exact Or.inl (le_max' A _ (mem_filter.mpr ⟨hc,le⟩))
    · exact Or.inr (min'_le B _ (mem_filter.mpr ⟨hc,le⟩))
  have chord := loss_chord hk hh hp hr ha hb ax xb sep
  by_cases le : loss S p r k h L a ≤ loss S p r k h L x
  · exact ⟨a,ia,ha,ax.trans xl,le⟩
  refine ⟨b,ib,hx.trans xb,hb,?_⟩
  have strict : a < x := lt_of_le_of_ne ax (fun e => hit (e ▸ ia))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr strict)
  linarith only [chord, mul_le_mul_of_nonneg_left (le_of_not_ge le) (sub_nonneg.mpr xb)]

/-- Note 03, theorem 6. The endpoints and both families of roots suffice. -/
theorem finite_minimum (hk : 0 < k) (hh : 0 < h) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hr : ∀ i ∈ S, 0 ≤ r i) (hl : 0 ≤ L) :
    ∃ c ∈ candidates S p r k h L, c ∈ Set.Icc 0 L ∧
      IsLeast (loss S p r k h L '' Set.Icc 0 L) (loss S p r k h L c) := by
  let T := (candidates S p r k h L).filter fun z => z ∈ Set.Icc 0 L
  have zero : 0 ∈ T := mem_filter.mpr ⟨mem_insert_self _ _, le_rfl, hl⟩
  obtain ⟨c, hc, least⟩ := T.exists_min_image (loss S p r k h L) ⟨0,zero⟩
  obtain ⟨inc, pos⟩ := mem_filter.mp hc
  refine ⟨c, inc, pos, ⟨c,pos,rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, hw0, hwL, le⟩ := candidate_le hk hh hp hr hz.1 hz.2
  exact (least w (mem_filter.mpr ⟨hw,hw0,hwL⟩)).trans le

end TST.V10.TwoSites
