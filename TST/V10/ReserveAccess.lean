module

public import TST.V10.ReserveDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveAccess
open Finset
open scoped Classical


open Anticipation
variable {E J : Type*} [Fintype E] [Fintype J] (S : J → Finset E)
variable (b : E → ℝ) (d : J → ℝ)

def cover : Set ℝ := {a | ∃ z : E → ℝ, 0 ≤ z ∧ z ≤ b ∧
  (∀ j, d j ≤ ∑ e ∈ S j, z e) ∧ ∑ e, z e = a}

omit [Fintype J] in
theorem access (hb : 0 ≤ b) : (cover S b d).Nonempty ↔ ∀ j, d j ≤ ∑ e ∈ S j, b e := by
  constructor
  · rintro ⟨_,z,_,hz,h,_⟩ j
    exact (h j).trans (sum_le_sum fun e _ => hz e)
  exact fun h => ⟨_,b,hb,le_rfl,h,rfl⟩

def mass (t : J → ℝ) (e : E) := ∑ j, if e ∈ S j then t j else 0
def price (t : J → ℝ) := (∑ j, t j*d j) - ∑ e, b e * max 0 (mass S t e - 1)

theorem exchange (t : J → ℝ) (z : E → ℝ) :
    ∑ j, t j * (∑ e ∈ S j, z e) = ∑ e, z e * mass S t e := by
  simp only [mass,mul_sum]
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp [mul_ite,mul_comm]

theorem price_le {t : J → ℝ} (ht : 0 ≤ t) {a : ℝ} (ha : a ∈ cover S b d) :
    price S b d t ≤ a := by
  obtain ⟨z,hz,hb,h,rfl⟩ := ha
  have l := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (h j) (ht j)
  rw [exchange] at l
  unfold price
  apply sub_le_iff_le_add.mpr
  refine l.trans ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have u := mul_le_mul_of_nonneg_left (le_max_right 0 (mass S t e - 1)) (hz e)
  have v := mul_le_mul_of_nonneg_right (hb e) (le_max_left 0 (mass S t e - 1))
  linarith

def demand (e : E) (j : J) := if e ∈ S j then b e else 0
def cap (j : J) := (∑ e ∈ S j, b e) - d j
def diag (j k : J) : ℝ := if j = k then 1 else 0

variable [Nonempty E] [Nonempty J]

omit [Nonempty E] [Nonempty J] in
theorem restrictPlan (hb : 0 ≤ b) {a : ℝ}
    (ha : a ∈ plans diag (demand S b) (cap S b d) 1) : ∃ v ∈ cover S b d, v ≤ a := by
  obtain ⟨x,hx,z,hz,h,rfl⟩ := ha
  refine ⟨_,⟨fun e => min (z e) (b e),fun e => le_min (hz e) (hb e),
    fun _ => min_le_right _ _,?_,rfl⟩,sum_le_sum fun e _ => by simp⟩
  intro j
  have le : ∑ e ∈ S j, (b e - min (z e) (b e)) ≤ ∑ e, x j e := by
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (subset_univ (S j)) fun e _ _ => (hx j).1 e)
    intro e he
    have l := h e j
    simp [Anticipation.residual,diag,demand,he] at l
    have p := (hx j).1 e
    grind
  have k := (hx j).2
  unfold cap at k
  rw [sum_sub_distrib] at le
  linarith

theorem exactPrice (hb : 0 ≤ b) (hd : ∀ j, d j ≤ ∑ e ∈ S j, b e) :
    ∃ a, IsLeast (cover S b d) a ∧ IsGreatest {r | ∃ t, 0 ≤ t ∧ price S b d t = r} a ∧
      ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ price S b d t = a := by
  have hc : 0 ≤ cap S b d := fun j => sub_nonneg.mpr (hd j)
  obtain ⟨a,ha,da⟩ := strong diag (demand S b) hc (show 0 ≤ (1 : E → ℝ) from fun _ => zero_le_one)
  obtain ⟨v,hv,va⟩ := restrictPlan S b d hb ha.1
  obtain ⟨q,hq,eq⟩ := da.1
  let t := fun j => peak (pressure diag q j)
  have he (j : J) (e : E) : pressure diag q j e = q e j := by simp [pressure,diag]
  have tn : 0 ≤ t := fun j => le_max_left _ _
  have tu : t ≤ 1 := fun j => max_le zero_le_one (sup'_le _ _ fun e _ =>
    (he j e).le.trans ((single_le_sum (f := q e) (fun k _ => (hq e).1 k)
      (mem_univ j)).trans (hq e).2))
  have qt (e : E) (j : J) : q e j ≤ t j :=
    (he j e).symm.le.trans ((le_sup' _ (mem_univ e)).trans (le_max_right _ _))
  have le : pairing q (demand S b) ≤ ∑ e, b e * min 1 (mass S t e) := by
    apply sum_le_sum
    intro e _
    have l : (∑ j, if e ∈ S j then q e j else 0) ≤ min 1 (mass S t e) := by
      refine le_min (le_trans (sum_le_sum ?_) (hq e).2) (sum_le_sum ?_)
      · intro j _
        split
        · exact le_rfl
        exact (hq e).1 j
      intro j _
      split
      · exact qt e j
      exact le_rfl
    simpa [demand,mul_sum,mul_ite,mul_comm] using mul_le_mul_of_nonneg_left l (hb e)
  have cp : charge (cap S b d) (pressure diag q) =
      (∑ e, b e * mass S t e) - ∑ j, t j*d j := by
    rw [← exchange]
    simp only [charge,cap,sub_mul,sum_sub_distrib,t,mul_comm]
  have uv : a ≤ price S b d t := by
    unfold dual at eq
    rw [cp] at eq
    have id : ∑ e, b e * min 1 (mass S t e) =
        (∑ e, b e * mass S t e) - ∑ e, b e * max 0 (mass S t e - 1) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by rw [← mul_sub]; congr 1; grind
    rw [id] at le
    unfold price
    linarith
  have ev := le_antisymm va (uv.trans (price_le S b d tn hv))
  subst v
  have et := le_antisymm (price_le S b d tn hv) uv
  refine ⟨a,⟨hv,fun _ h => et.ge.trans (price_le S b d tn h)⟩,⟨⟨t,tn,et⟩,?_⟩,t,tn,tu,et⟩
  rintro r ⟨u,hu,rfl⟩
  exact price_le S b d hu hv

def weighted (L t : J → ℝ) :=
  (∑ e, b e * min 1 (mass S t e)) - ∑ j, L j * t j

theorem terminal (hb : 0 ≤ b) (L : J → ℝ) (hl : 0 ≤ L) :
    ∃ a, IsLeast (cover S b (fun j => (∑ e ∈ S j, b e)-L j)) a ∧
      IsGreatest {r | ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ weighted S b L t = r} a := by
  let δ := fun j => (∑ e ∈ S j, b e)-L j
  have eq (t : J → ℝ) : weighted S b L t = price S b δ t := by
    have id : ∑ e, b e * min 1 (mass S t e) =
        (∑ e, b e * mass S t e) - ∑ e, b e * max 0 (mass S t e - 1) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by rw [← mul_sub]; congr 1; grind
    unfold weighted price
    rw [id,← exchange]
    simp only [δ,mul_sub,sum_sub_distrib,mul_comm]
    ring
  obtain ⟨a,ha,_,u,hu,lu,eu⟩ := exactPrice S b δ hb fun j => sub_le_self _ (hl j)
  refine ⟨a,ha,⟨u,hu,lu,(eq u).trans eu⟩,?_⟩
  rintro r ⟨t,ht,_,rfl⟩
  rw [eq]
  exact price_le S b δ ht ha.1

end TST.V10.ReserveAccess
