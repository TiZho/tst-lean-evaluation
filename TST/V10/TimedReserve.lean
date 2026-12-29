module

public import TST.V10.PolicyThresholds
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Trust
open Finset
open scoped Classical

open Frontier
variable {W P Y : Type*}

def intensity (N h v e : ℝ) : WithTop ℝ :=
  if 0 < h then deficit (N/h) v e else ⊤

theorem intensity_iff {N h v e u : ℝ} (n : 0 < N) (hv : 0 < v) (he : 0 ≤ e)
    (hu : 0 ≤ u) :
    intensity N h v e ≤ ↑u ↔ N / (v + e*u) ≤ h := by
  have pos := add_pos_of_pos_of_nonneg hv (mul_nonneg he hu)
  by_cases hh : 0 < h
  · rw [intensity,ite_eq_left hh,deficit_le he,and_iff_right hu,div_le_iff₀ hh,
      div_le_iff₀ pos,mul_comm u e,mul_comm h]
  · exact iff_of_false (by simp [intensity,hh]) (not_le_of_gt ((le_of_not_gt hh).trans_lt
      (div_pos n pos)))

variable [Fintype P] [Fintype Y] [Nonempty P]
  {B : Y → Finset W} (ne : ∃ y, (B y).Nonempty)
  (V : W → P → Prop) (h v e : P → ℝ) (N : ℝ)

/-- Only plans valid throughout the cell may be accelerated. -/
def needed : WithTop ℝ :=
  univ.sup' (visible_ne ne) fun y =>
    (univ.filter fun p => ∀ w ∈ B y.val, V w p).inf fun p => intensity N (h p) (v p) (e p)

theorem reserve_iff (n : 0 < N) (hv : ∀ p, 0 < v p) (he : ∀ p, 0 ≤ e p) (u : ℝ)
    (hu : 0 ≤ u) :
    needed ne V h v e N ≤ ↑u ↔ Wins B (fun w p => V w p ∧ N/(v p + e p*u) ≤ h p) := by
  simp only [needed,sup'_le_iff,Finset.inf_le_iff (WithTop.coe_lt_top u),
    mem_filter,mem_univ,true_implies,true_and,Visible,Subtype.forall,possible_iff]
  apply forall_congr'
  intro y
  apply forall_congr'
  intro nonempty
  apply exists_congr
  intro p
  rw [intensity_iff n (hv p) (he p) hu]
  obtain ⟨i,hi⟩ := nonempty
  exact ⟨fun ⟨a,b⟩ w hw => ⟨a w hw,b⟩,fun a => ⟨fun w hw => (a w hw).1,(a i hi).2⟩⟩

theorem least_reserve (n : 0 < N) (hv : ∀ p, 0 < v p) (he : ∀ p, 0 ≤ e p)
    {r : ℝ} (eq : needed ne V h v e N = ↑r) :
    IsLeast {u : ℝ | 0 ≤ u ∧ Wins B (fun w p => V w p ∧ N/(v p + e p*u) ≤ h p)} r := by
  have hn := ne
  obtain ⟨y,hy⟩ := hn
  have le := (sup'_le_iff _ _).mp eq.le ⟨y,hy⟩ (mem_univ _)
  obtain ⟨p,_,hr⟩ := (Finset.inf_le_iff (WithTop.coe_lt_top r)).mp le
  have pos : 0 ≤ r := by
    unfold intensity at hr
    split at hr
    · exact ((deficit_le (he p)).mp hr).1
    · exact ((WithTop.coe_lt_top r).not_ge hr).elim
  refine ⟨⟨pos,(reserve_iff ne V h v e N n hv he r pos).mp eq.le⟩,?_⟩
  intro u hu
  exact WithTop.coe_le_coe.mp (eq.ge.trans ((reserve_iff ne V h v e N n hv he u hu.1).mpr hu.2))

/- All responses are possible. Preparation is dedicated to a plan, not to
each occurrence of that plan in the decoder. -/
variable (B' : Y → Finset W) (need cap : P → ℝ)

def admissible (π : Y → P) :=
  (∀ y w, w ∈ B' y → V w (π y)) ∧ ∀ y, need (π y) ≤ cap (π y)

def prepCost :=
  price (univ.filter (admissible V B' need cap)) fun π => ∑ p ∈ univ.image π, need p

omit [Nonempty P] in
theorem preparation_iff (hn : ∀ p, 0 ≤ need p) (hc : ∀ p, 0 ≤ cap p) (b : ℝ) :
    prepCost V B' need cap ≤ ↑b ↔
      ∃ z : P → ℝ, (∀ p, 0 ≤ z p ∧ z p ≤ cap p) ∧ (∑ p, z p) ≤ b ∧
        ∃ π : Y → P, (∀ y w, w ∈ B' y → V w (π y)) ∧ ∀ y, need (π y) ≤ z (π y) := by
  rw [prepCost,price_le]
  constructor
  · rintro ⟨π,m,hb⟩
    obtain ⟨ok,le⟩ := (mem_filter.mp m).2
    refine ⟨fun p => if p ∈ univ.image π then need p else 0,?_,?_,π,ok,?_⟩
    · intro p
      dsimp only
      by_cases hp : p ∈ univ.image π
      · rw [ite_eq_left hp]
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact ⟨hn _,le i⟩
      · rw [ite_eq_right hp]
        exact ⟨le_rfl,hc p⟩
    · rw [← sum_filter]
      simpa using hb
    · intro y
      dsimp only
      rw [ite_eq_left (mem_image_of_mem π (mem_univ y))]
  · rintro ⟨z,hz,hb,π,ok,le⟩
    refine ⟨π,mem_filter.mpr ⟨mem_univ _,ok,fun y => (le y).trans (hz _).2⟩,?_⟩
    refine le_trans (sum_le_sum (g:=z) ?_) (le_trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun p _ _ => (hz p).1)) hb)
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact le i

end TST.V10.Trust
