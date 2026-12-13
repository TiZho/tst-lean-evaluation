module

public import TST.PowerBottlenecks

@[expose] public section
noncomputable section
namespace TST.Bottleneck
open Finset

private theorem product_powers {J I : Type*} (s : Finset J) (t : Finset I)
    (d a : J → ℝ) (c b : I → ℝ) {x : ℝ} (hx : 0 < x) :
    powers s d a x * powers t c b x =
      powers (s ×ˢ t) (fun u => d u.1 * c u.2) (fun u => a u.1 + b u.2) x := by
  unfold powers
  rw [sum_product, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Real.rpow_add hx]
  ring

variable {J I : Type*} [DecidableEq J] [Fintype I] (G : Network J I)

/-- Collect the signed terms in the difference of the two cross products.
An empty support represents two identical branches. -/
theorem crossing_equation (A B : Branch J) :
    ∃ (s : Finset ℝ) (v : ℝ → ℝ), (∀ e ∈ s, v e ≠ 0) ∧
      ∀ x : ℝ, 0 < x → (branchRatio G A x = branchRatio G B x ↔
        (∑ e ∈ s, v e * x ^ e) = 0) := by
  let L := A.val ×ˢ neighbors G B
  let R := B.val ×ˢ neighbors G A
  let coeff (u : J × I) := G.d u.1 * G.c u.2
  let expo (u : J × I) := G.a u.1 + G.b u.2
  obtain ⟨s, v, nz, eq⟩ := collect_powers (L.disjSum R)
    (Sum.elim coeff (fun u => -coeff u)) (Sum.elim expo expo)
  refine ⟨s, v, nz, fun x hx => ?_⟩
  have pos (C : Branch J) := powers_pos _ (has_neighbor G C) G.capacity_pos G.b hx
  rw [branchRatio, branchRatio, div_eq_div_iff (pos A).ne' (pos B).ne',
    product_powers _ _ _ _ _ _ hx, product_powers _ _ _ _ _ _ hx, ← eq]
  simp only [powers, sum_disjSum, Sum.elim_inl, Sum.elim_inr, neg_mul, sum_neg_distrib,
    ← sub_eq_add_neg, sub_eq_zero, L, R, coeff, expo]

/-- Every distinct pair has a finite set of positive intersections. -/
theorem crossings (A B : Branch J) :
    (∀ x : ℝ, 0 < x → branchRatio G A x = branchRatio G B x) ∨
    {x : ℝ | 0 < x ∧ branchRatio G A x = branchRatio G B x}.Finite := by
  obtain ⟨s, v, nz, eq⟩ := crossing_equation G A B
  by_cases ne : s.Nonempty
  · obtain ⟨Z, _, bound⟩ := power_zeros s v ne nz
    exact Or.inr (Z.finite_toSet.subset fun x h => bound x h.1 ((eq x h.1).mp h.2))
  · exact Or.inl fun x hx => (eq x hx).mpr (by simp [not_nonempty_iff_eq_empty.mp ne])

variable [Fintype J] [Nonempty J]

/-- 34.3. On any closed interval avoiding a finite set of candidate scales,
the entire maximizing set is constant, including permanent ties. -/
theorem finite_regimes :
    ∃ Z : Set ℝ, Z.Finite ∧ Z ⊆ Set.Ioi 0 ∧
      ∀ x y : ℝ, 0 < x → x ≤ y → (∀ t ∈ Set.Icc x y, t ∉ Z) →
        active (fun A => branchRatio G A x) = active (fun A => branchRatio G A y) := by
  classical
  let E (A B : Branch J) := {t : ℝ | 0 < t ∧ branchRatio G A t = branchRatio G B t ∧
    ¬ ∀ u : ℝ, 0 < u → branchRatio G A u = branchRatio G B u}
  have fin (A B : Branch J) : (E A B).Finite := by
    rcases crossings G A B with same | finite
    · exact Set.finite_empty.subset fun _ ht => (ht.2.2 same).elim
    · exact finite.subset fun _ ht => ⟨ht.1, ht.2.1⟩
  let Z := ⋃ A, ⋃ B, E A B
  refine ⟨Z, Set.finite_iUnion fun A => Set.finite_iUnion (fin A), ?_, ?_⟩
  · intro t ht
    obtain ⟨A, ht⟩ := Set.mem_iUnion.mp ht
    obtain ⟨B, ht⟩ := Set.mem_iUnion.mp ht
    exact ht.1
  intro x y hx le away
  have order (A B : Branch J) :
      branchRatio G A x ≤ branchRatio G B x ↔ branchRatio G A y ≤ branchRatio G B y := by
    by_cases same : ∀ u : ℝ, 0 < u → branchRatio G A u = branchRatio G B u
    · simp only [same _ hx, same _ (hx.trans_le le), le_refl]
    let f (t : ℝ) := branchRatio G A t - branchRatio G B t
    have cont : ContinuousOn f (Set.Icc x y) := fun t ht =>
      ((branch_continuous G A (hx.trans_le ht.1)).sub
        (branch_continuous G B (hx.trans_le ht.1))).continuousWithinAt
    have avoid : (0 : ℝ) ∉ f '' Set.Icc x y := by
      rintro ⟨t, ht, eq⟩
      exact away t ht (Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr
        ⟨B, hx.trans_le ht.1, sub_eq_zero.mp eq, same⟩⟩)
    constructor
    · intro left
      by_contra! right
      exact avoid (intermediate_value_Icc le cont
        ⟨sub_nonpos.mpr left, (sub_pos.mpr right).le⟩)
    · intro right
      by_contra! left
      exact avoid (intermediate_value_Icc' le cont
        ⟨sub_nonpos.mpr right, (sub_pos.mpr left).le⟩)
  ext A
  rw [active_iff, active_iff]
  exact forall_congr' fun B => order B A

end TST.Bottleneck
