module

public import TST.V10.ReserveSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Flexibility
open Finset
open scoped Classical


variable {E T : Type*} [Fintype E] {p a : ℝ}

/-- The first-stage stock and the flexible volume are shared by all alternatives. -/
def flex (b : T → E → ℝ) (p a : ℝ) :=
  ∃ z : E → ℝ, 0 ≤ z ∧ ∃ y : ℝ, 0 ≤ y ∧
    (∀ t, ∑ i, max 0 (b t i - z i) ≤ y) ∧ (∑ i, z i)+p*y ≤ a

def fixed (b : T → E → ℝ) (a : ℝ) :=
  ∃ z : E → ℝ, 0 ≤ z ∧ (∀ t, b t ≤ z) ∧ ∑ i, z i ≤ a

theorem includeFixed (b : T → E → ℝ) (h : fixed b a) : flex b p a := by
  obtain ⟨z,hz,hb,ha⟩ := h
  refine ⟨z,hz,0,le_rfl,fun t => ?_,by simpa using ha⟩
  exact sum_nonpos fun i _ => max_le le_rfl (sub_nonpos.mpr (hb t i))

theorem small [Fintype T] (b : T → E → ℝ) (hp : (Fintype.card T : ℝ) ≤ p) :
    flex b p a ↔ fixed b a := by
  refine ⟨?_,includeFixed b⟩
  rintro ⟨z,hz,y,hy,cap,h⟩
  let d := fun t i => max 0 (b t i-z i)
  have dn (t : T) (i : E) : 0 ≤ d t i := le_max_left _ _
  refine ⟨fun i => z i + ∑ t, d t i,fun i =>
    add_nonneg (hz i) (sum_nonneg fun t _ => dn t i),?_,?_⟩
  · intro t i
    have le := single_le_sum (f := fun u => d u i) (fun u _ => dn u i) (mem_univ t)
    have l : b t i-z i ≤ d t i := le_max_right _ _
    dsimp only
    linarith
  rw [sum_add_distrib,sum_comm (f := fun i t => d t i)]
  have l : (∑ t, ∑ i, d t i) ≤ ∑ _t : T, y := sum_le_sum fun t _ => cap t
  rw [sum_const,card_univ,nsmul_eq_mul] at l
  exact le_trans (add_le_add le_rfl (l.trans (mul_le_mul_of_nonneg_right hp hy))) h

theorem known (b : E → ℝ) (hb : 0 ≤ b) (hp : 1 ≤ p) :
    flex (fun _ : Unit => b) p a ↔ ∑ i, b i ≤ a := by
  rw [small _ (by simpa using hp)]
  constructor
  · rintro ⟨z,_,h,l⟩
    exact (sum_le_sum fun i _ => h () i).trans l
  exact fun l => ⟨b,hb,fun _ => le_rfl,l⟩

def axes (i j : E) : ℝ := if j = i then 1 else 0

theorem fixed_axes : fixed (axes (E := E)) a ↔ (Fintype.card E : ℝ) ≤ a := by
  constructor
  · rintro ⟨z,_,h,l⟩
    have le : ∑ _i : E, (1 : ℝ) ≤ ∑ i, z i :=
      sum_le_sum fun i _ => by simpa [axes] using h i i
    simpa using le.trans l
  exact fun h => ⟨fun _ => 1,fun _ => zero_le_one,fun i j => by simp [axes]; split <;> simp,
    by simpa using h⟩

theorem flex_axes (hp : 0 ≤ p) (hn : p ≤ (Fintype.card E : ℝ)) :
    flex (axes (E := E)) p a ↔ p ≤ a := by
  constructor
  · rintro ⟨z,hz,y,hy,h,l⟩
    have lo (i : E) : 1-z i ≤ y := by
      have u := single_le_sum (f := fun j => max 0 (axes i j-z j))
        (fun _ _ => le_max_left _ _) (mem_univ i)
      simpa [axes] using (le_max_right _ _).trans (u.trans (h i))
    have s := sum_le_sum (s := univ) fun i _ => lo i
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at s
    have nn : 0 ≤ ∑ i, z i := sum_nonneg fun i _ => hz i
    rcases le_total y 1 with q|q <;> nlinarith
  intro l
  refine ⟨0,le_rfl,1,zero_le_one,fun i => ?_,by simpa using l⟩
  rw [sum_eq_single i]
  · simp [axes]
  · intro j _ h
    simp [axes,h]
  simp

theorem separation (r : ℕ) :
    (∀ (T : Type) [Fintype T], Fintype.card T ≤ r →
      ∀ b : T → Fin (r+1) → ℝ, ∀ a, flex b r a ↔ fixed b a) ∧
    flex (axes (E := Fin (r+1))) r r ∧ ¬fixed (axes (E := Fin (r+1))) r := by
  refine ⟨fun _ _ h b _ => small b (by exact_mod_cast h),?_,?_⟩
  · exact (flex_axes (Nat.cast_nonneg _) (by simp)).mpr le_rfl
  simp [fixed_axes]

end TST.V10.Flexibility
