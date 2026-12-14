module

public import TST.CriticalMargin

@[expose] public section
noncomputable section
namespace TST.Interaction
open Finset Capacity Capacity.Recovery

variable {ε η : ℝ}

/-- The lost fraction of the available margin is at most ε/η. -/
theorem reserve_margin (he : 0 ≤ ε) (gap : ε < η) {k l r : ℝ}
    (hk : 0 < k) (loss : (1 - ε) * k ≤ l) (arr : r ≤ (1 - η) * k) :
    0 < k - r ∧ 0 < 1 - ε / η ∧ (1 - ε / η) * (k - r) ≤ l - r := by
  have pos := he.trans_lt gap
  have base : η * k ≤ k - r := by linarith
  have scale := mul_le_mul_of_nonneg_left base (div_nonneg he pos.le)
  rw [← mul_assoc, div_mul_cancel₀ _ pos.ne'] at scale
  exact ⟨(mul_pos pos hk).trans_le base, sub_pos.mpr ((div_lt_one pos).mpr gap),
    by linarith⟩

/-- 35.4. Both graphs remain strictly stable, so the two cut maxima are
attained recovery times for nonnegative arrival and stock data. -/
theorem recovery_reserve {J I K : Type*} [DecidableEq J] [Fintype J] [Fintype I] [Fintype K]
    {p : I → Finset J} {p' : K → Finset J} {c : I → ℝ} {b : K → ℝ} {d q : J → ℝ}
    (he : 0 ≤ ε) (gap : ε < η) (cov : Critical.Covered p c) (hq : 0 ≤ q)
    (loss : ∀ A : Finset J, A.Nonempty → (1 - ε) * cut p c A ≤ cut p' b A)
    (arr : ∀ A : Finset J, A.Nonempty → demand d A ≤ (1 - η) * cut p c A) :
    Stable p c d ∧ Stable p' b d ∧ time p' b d q ≤ time p c d q / (1 - ε / η) := by
  have margin (A : Finset J) (ne : A.Nonempty) :=
    reserve_margin he gap (cov A ne) (loss A ne) (arr A ne)
  have old : Stable p c d := fun A ne => sub_pos.mp (margin A ne).1
  have new : Stable p' b d := by
    intro A ne
    obtain ⟨m, pos, bound⟩ := margin A ne
    exact sub_pos.mp ((mul_pos pos m).trans_le bound)
  refine ⟨old, new, (sup'_le_iff univ_nonempty _).mpr ?_⟩
  intro A _
  by_cases ne : A.Nonempty
  · obtain ⟨m, pos, bound⟩ := margin A ne
    refine le_trans ?_ (div_le_div_of_nonneg_right (delay_le p c d q A) pos.le)
    unfold delay
    apply (div_le_div_of_nonneg_left (Critical.demand_nn hq A)
      (mul_pos pos m) bound).trans_eq
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  · rw [not_nonempty_iff_eq_empty.mp ne, delay_empty]
    exact div_nonneg (time_nonneg _ _ _ _) (sub_pos.mpr ((div_lt_one (he.trans_lt gap)).mpr gap)).le

/-- The factor is attained by one channel operating at its nominal reserve. -/
theorem reserve_sharp (he : 0 ≤ ε) (gap : ε < η) {k Q : ℝ} (hk : 0 < k) (hq : 0 ≤ Q) :
    let d := fun _ : Unit => (1 - η) * k
    let q := fun _ : Unit => Q
    time Recovery.Example.port (fun _ => (1 - ε) * k) d q =
      time Recovery.Example.port (fun _ => k) d q / (1 - ε / η) := by
  intro d q
  have pos := he.trans_lt gap
  have old : (1 - η) * k < k := by nlinarith
  have new : (1 - η) * k < (1 - ε) * k := mul_lt_mul_of_pos_right (by linarith) hk
  unfold d q
  rw [(Recovery.Example.single_time new hq).2, (Recovery.Example.single_time old hq).2]
  have eq : (1 - ε) * k - (1 - η) * k = (1 - ε / η) * (k - (1 - η) * k) := by
    field_simp
    ring
  rw [eq]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

end TST.Interaction
