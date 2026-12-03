module
public import TST.FlowStatistics
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
namespace TST.Calibration
open MeasureTheory Finset Filter
variable {n : ℕ}

def below (s : Fin n → ℝ) (a : ℝ) := (univ.filter fun i => s i < a).card

private theorem perm_below (s : Fin n → ℝ) (p : Equiv.Perm (Fin n)) (a : ℝ) :
    below (s ∘ p) a = below s a := by
  simp only [below,card_filter,Function.comp_apply]
  exact Equiv.sum_comp p (fun j => if s j < a then 1 else (0:ℕ))

private theorem below_sorted (s : Fin n → ℝ) (j : Fin n) : below s (s (Tuple.sort s j)) ≤ j := by
  rw [← perm_below s (Tuple.sort s)]
  exact le_of_not_gt fun h => (lt_irrefl _) ((Tuple.lt_card_lt_iff_apply_lt_of_monotone
    (Tuple.monotone_sort s)).mp h)

private def flag (k : ℕ) (s : Fin n → ℝ) (i : Fin n) : ℝ :=
  if k ≤ below s (s i) then 1 else 0

private theorem count_flags (s : Fin n → ℝ) (k : ℕ) :
    ∑ i, flag k s i ≤ (n-k : ℕ) := by
  rw [← Equiv.sum_comp (Tuple.sort s) (flag k s)]
  calc
    _ ≤ ∑ j : Fin n, if k ≤ (j:ℕ) then (1:ℝ) else 0 := by
      apply sum_le_sum
      intro j _
      unfold flag
      split_ifs with h h' h'
      · rfl
      · exact False.elim (h' (h.trans (below_sorted s j)))
      · norm_num
      · rfl
    _ = _ := by
      rw [← Nat.cast_one (R := ℝ), ← Nat.cast_zero (R := ℝ)]
      norm_cast
      rw [← card_filter]
      by_cases hk : k < n
      · rw [show (univ.filter fun i : Fin n => k ≤ i.val) = Ici (⟨k,hk⟩ : Fin n) by ext; simp; rfl]
        simp
      · rw [filter_eq_empty_iff.mpr (fun j _ h => hk (h.trans_lt j.isLt)),card_empty]
        omega

/-- Le score futur est placé en position zéro. Le rang k est compté à partir de un. -/
def cutoff {m : ℕ} (k : ℕ) (cal : Fin m → ℝ) : WithTop ℝ :=
  if h : k - 1 < m then (cal (Tuple.sort cal ⟨k-1,h⟩) : ℝ) else ⊤

private theorem exceeds {m : ℕ} (s : Fin (m+1) → ℝ) {k : ℕ} (hk : 0 < k) :
    cutoff k (s ∘ Fin.succ) < (s 0 : WithTop ℝ) ↔ k ≤ below s (s 0) := by
  have e : below s (s 0) = below (s ∘ Fin.succ) (s 0) := by
    simp [below,Fin.card_filter_univ_succ]
  rw [e]
  unfold cutoff
  split_ifs with h
  · rw [WithTop.coe_lt_coe, ← perm_below (s ∘ Fin.succ) (Tuple.sort (s ∘ Fin.succ))]
    have t := Tuple.lt_card_lt_iff_apply_lt_of_monotone (j := (⟨k-1,h⟩ : Fin m))
      (a := s 0) (Tuple.monotone_sort (s ∘ Fin.succ))
    change _ ↔ k ≤ (univ.filter _).card
    exact t.symm.trans (by dsimp; omega)
  · simp only [not_top_lt, false_iff, not_le]
    have b : below (s ∘ Fin.succ) (s 0) ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin m)
    omega

private theorem measurable_flag (i : Fin n) (k : ℕ) :
    Measurable (fun s : Fin n → ℝ => flag k s i) := by
  unfold flag below
  simp only [card_filter]
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_le measurable_const
  exact Finset.measurable_fun_sum _ fun j _ =>
    Measurable.ite (measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _))
      measurable_const measurable_const

/-- 12.6 sous la loi des scores conditionnelle à l'identification.
L'échangeabilité exprime l'invariance de cette loi par permutation. -/
theorem coverage {m : ℕ} (P : Measure (Fin (m+1) → ℝ)) [IsProbabilityMeasure P]
    (ex : ∀ p : Equiv.Perm (Fin (m+1)), MeasurePreserving (fun s => s ∘ p) P P)
    (ε : ℝ) (lo : 0 < ε) (hi : ε < 1) :
    let k := ⌈((m:ℝ)+1)*(1-ε)⌉₊
    P.real {s | cutoff k (s ∘ Fin.succ) < (s 0 : WithTop ℝ)} ≤ ε := by
  intro k
  have hk : 0 < k := Nat.ceil_pos.mpr (mul_pos (by positivity) (sub_pos.mpr hi))
  have int i : Integrable (fun s => flag k s i) P :=
    (integrable_const (μ := P) (1:ℝ)).mono' (measurable_flag i k).aestronglyMeasurable
      (Eventually.of_forall fun s => by unfold flag; split <;> norm_num)
  have same i : (∫ s, flag k s i ∂P) = ∫ s, flag k s 0 ∂P := by
    let p : Equiv.Perm (Fin (m+1)) := Equiv.swap 0 i
    have e := (ex p).map_eq
    conv_rhs => rw [← e]
    rw [integral_map (ex p).measurable.aemeasurable (measurable_flag 0 k).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with s
    simp [flag,p,perm_below,Function.comp_apply]
  have bound := integral_mono (integrable_finsetSum univ fun i _ => int i)
    (integrable_const (μ := P) ((m+1-k:ℕ):ℝ)) (fun s => count_flags s k)
  rw [integral_finsetSum _ (fun i _ => int i), integral_const] at bound
  simp_rw [same] at bound
  simp at bound
  have upper : k ≤ m+1 := Nat.ceil_le.mpr (by push_cast; nlinarith)
  rw [Nat.cast_sub upper] at bound
  have lower := Nat.le_ceil (((m:ℝ)+1)*(1-ε))
  have event : {s : Fin (m+1) → ℝ | cutoff k (s ∘ Fin.succ) < (s 0 : WithTop ℝ)} =
      {s | k ≤ below s (s 0)} := Set.ext fun s => exceeds s hk
  rw [event]
  let S := {s : Fin (m+1) → ℝ | k ≤ below s (s 0)}
  have ms : MeasurableSet S := by
    have eq : S = (fun s => flag k s 0) ⁻¹' ({1} : Set ℝ) := by ext s; simp [S,flag]
    rw [eq]; exact measurable_flag 0 k (measurableSet_singleton _)
  have pr : (∫ s, flag k s 0 ∂P) = P.real S := by
    have f : (fun s => flag k s 0) = S.indicator (fun _ => (1:ℝ)) := by ext s; simp [S,flag,Set.indicator_apply]
    rw [f]
    change (∫ s, S.indicator (fun _ => (1:ℝ)) s ∂P) = _
    simp [integral_indicator ms]
  change P.real S ≤ ε
  rw [pr] at bound
  push_cast at bound
  nlinarith [show (0:ℝ) < m+1 by positivity]
end TST.Calibration
