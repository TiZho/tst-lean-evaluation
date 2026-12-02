module

public import TST.ContractionError

@[expose] public section
namespace TST.Participations
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- 7.5. Le facteur de concentration est calculé sur les capacités locales. -/
theorem concentration [Nonempty I] (H C : I → ℝ) (pos : 0 < ∑ i, H i) :
    let E := ∑ i, H i
    univ.sup' univ_nonempty (fun i => H i / C i) =
      E * univ.sup' univ_nonempty (fun i => H i / E / C i) := by
  intro E
  let f := fun i => H i / E / C i
  have eq (i) : H i / C i = E * f i := by
    unfold f
    rw [← mul_div_assoc, mul_div_cancel₀ _ pos.ne']
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty f
  apply le_antisymm
  · apply sup'_le
    intro i _
    rw [eq]
    exact mul_le_mul_of_nonneg_left (le_sup' f (mem_univ i)) pos.le
  · change E * univ.sup' univ_nonempty f ≤ _
    rw [hj, ← eq]
    exact le_sup' (fun i => H i / C i) (mem_univ j)

/-- 7.6. Décomposition ligne par ligne, y compris les lignes de masse nulle. -/
theorem entropy_row (p : J → ℝ) (hn : ∀ j, 0 ≤ p j) :
    let a := ∑ j, p j
    (∀ j, p j = a * (p j / a)) ∧
    ∑ j, -(p j * Real.log (p j)) =
      -(a * Real.log a) + a * ∑ j, -(p j / a * Real.log (p j / a)) := by
  intro a
  by_cases z : a = 0
  · have zero (j) : p j = 0 := le_antisymm
      ((single_le_sum (fun i _ => hn i) (mem_univ j)).trans_eq z) (hn j)
    simp [zero, z]
  refine ⟨fun j => (mul_div_cancel₀ _ z).symm, ?_⟩
  have term (j) : -(p j * Real.log (p j)) =
      -(p j * Real.log a) + a * -(p j / a * Real.log (p j / a)) := by
    by_cases h : p j = 0
    · simp [h]
    rw [Real.log_div h z]
    field_simp
    ring
  simp_rw [term]
  rw [sum_add_distrib, sum_neg_distrib, ← sum_mul, ← mul_sum]

theorem entropy_chain (p : I → J → ℝ) (hn : ∀ i j, 0 ≤ p i j) :
    let a := fun i => ∑ j, p i j
    ∑ i, ∑ j, -(p i j * Real.log (p i j)) =
      (∑ i, -(a i * Real.log (a i))) +
        ∑ i, a i * ∑ j, -(p i j / a i * Real.log (p i j / a i)) := by
  intro a
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => (entropy_row _ (hn i)).2

/-- 7.4. L'opposition conserve les deux énergies et la dissipation. -/
theorem phase (q p c : ℝ) (hc : 0 < c) (hc' : c < 1) :
    (-q)^2 = q^2 ∧ (-p)^2 = p^2 ∧ c*(-p)^2 = c*p^2 ∧
      -(-q)-c*(-p) = -(-q-c*p) ∧ 0 < 1-c ∧ -1-c < 0 := by
  simp only [neg_sq, true_and]
  exact ⟨by ring, by linarith, by linarith⟩

theorem oscillator (q p : ℝ → ℝ) (t c u : ℝ)
    (dq : HasDerivAt q (p t) t) (dp : HasDerivAt p (-q t-c*p t+u) t) :
    HasDerivAt (fun s => (q s ^ 2 + p s ^ 2)/2) (p t*u-c*p t^2) t := by
  convert ((dq.pow 2).add (dp.pow 2)).div_const 2 using 1
  ring

theorem forced_phase (q p : ℝ → ℝ) (t c : ℝ)
    (dq : HasDerivAt q (p t) t) (dp : HasDerivAt p (-q t-c*p t+1) t) :
    let H := fun s => (q s ^ 2 + p s ^ 2)/2
    (p t = 1 → deriv H t = 1-c) ∧ (p t = -1 → deriv H t = -1-c) := by
  intro H
  have d := (oscillator q p t c 1 dq dp).deriv
  constructor <;> intro hp <;> simpa [H,hp] using d

end TST.Participations
