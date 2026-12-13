module

public import TST.DominantScale

@[expose] public section
noncomputable section
namespace TST.Bottleneck
open Finset Filter Topology Capacity

/-- On the boundary, the full-access graphs have reciprocal peaks.
One extra unit of demand or capacity decides feasibility at every scale. -/
theorem boundary_graphs {x : ℝ} (hx : 0 < x) :
    let two := fun i : Bool => if i then x else (1 : ℝ)
    let one := fun _ : Unit => x
    let shared := fun _ : Unit => (univ : Finset Bool)
    let parallel := fun _ : Bool => (univ : Finset Unit)
    peak shared one two = ENNReal.ofReal ((x + 1) / x) ∧
    peak parallel two one = ENNReal.ofReal (x / (x + 1)) ∧
    two ∉ feasible shared one ∧ one ∈ feasible parallel two := by
  intro two one shared parallel
  have two_nn : 0 ≤ two := by
    intro i
    change 0 ≤ two i
    unfold two
    split <;> positivity
  have one_nn : 0 ≤ one := fun _ => hx.le
  have total : ∑ i, two i = x + 1 := by simp [two]
  have first : peak shared one two = ENNReal.ofReal ((x + 1) / x) := by
    rw [ENNReal.ofReal_div_of_pos hx, full_access two_nn, total]
    simp [one]
  have second : peak parallel two one = ENNReal.ofReal (x / (x + 1)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity : 0 < x + 1), full_access one_nn, total]
    simp [one]
  refine ⟨first, second, ?_, ?_⟩
  · rw [nominal_iff one_nn two_nn, first, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one, div_le_iff₀ hx]
    linarith
  · rw [nominal_iff two_nn one_nn, second, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff zero_le_one, div_le_iff₀ (by positivity)]
    linarith

theorem boundary_limits :
    Tendsto (fun x : ℝ => (x + 1) / x) atTop (𝓝 1) ∧
    Tendsto (fun x : ℝ => x / (x + 1)) atTop (𝓝 1) := by
  have first : Tendsto (fun x : ℝ => (x + 1) / x) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [add_div, div_self hx.ne', one_div]
  exact ⟨first, by simpa only [inv_one, inv_div] using first.inv₀ one_ne_zero⟩

/-- Left slopes use the minimum over the same active set since the
difference quotients divide by a negative step. -/
theorem envelope_left {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ → ℝ} {g : ι → ℝ} {x : ℝ} (diff : ∀ i, HasDerivAt (f i) (g i) x) :
    HasDerivWithinAt (fun y => highest (fun i => f i y))
      ((active (fun i => f i x)).inf' (has_active _) g) (Set.Iio x) x := by
  let S := active (fun i => f i x)
  have ne : S.Nonempty := has_active _
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have lim (i : ι) : Tendsto (slope (f i) x) (𝓝[<] x) (𝓝 (g i)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : x ∉ Set.Iio x)).mp
      (diff i).hasDerivWithinAt
  apply (Tendsto.finset_inf'_nhds_apply (f := fun i => slope (f i) x) (g := g)
    ne (fun i _ => lim i)).congr'
  have localEq := local_maximum fun i => (diff i).continuousAt
  filter_upwards [self_mem_nhdsWithin, localEq.filter_mono nhdsWithin_le_nhds] with y hy eq
  have slopeEq (i : ι) (hi : i ∈ S) : slope (f i) x y =
      (f i y - highest (fun j => f j x)) / (y - x) := by
    have same : f i x = highest (fun j => f j x) := (mem_filter.mp hi).2
    rw [slope_def_field, same]
  rw [slope_def_field, eq]
  apply le_antisymm
  · obtain ⟨i, hi, best⟩ := exists_mem_eq_sup' ne (fun i => f i y)
    rw [best, ← slopeEq i hi]
    exact inf'_le (fun j => slope (f j) x y) hi
  · apply (le_inf'_iff ne _).mpr
    intro i hi
    rw [slopeEq i hi]
    exact (div_le_div_right_of_neg (sub_neg.mpr hy)).mpr
      (sub_le_sub (le_sup' (fun j => f j y) hi) le_rfl)

variable {J I : Type*} [DecidableEq J] [Fintype J] [Nonempty J] [Fintype I] (G : Network J I)

def logBranch (A : Branch J) (t : ℝ) := Real.log (branchRatio G A (Real.exp t))

theorem active_log (t : ℝ) :
    active (fun A => logBranch G A t) = active (fun A => branchRatio G A (Real.exp t)) := by
  have pos (A : Branch J) : 0 < branchRatio G A (Real.exp t) :=
    div_pos (powers_pos _ A.property G.demand_pos _ (Real.exp_pos _))
      (powers_pos _ (has_neighbor G A) G.capacity_pos _ (Real.exp_pos _))
  ext A
  rw [active_iff, active_iff]
  exact forall_congr' fun B => Real.log_le_log_iff (pos B) (pos A)

theorem log_charge (t : ℝ) :
    Real.log (charge G (Real.exp t)) = highest (fun A => logBranch G A t) := by
  obtain ⟨A, mem⟩ := has_active (fun A => logBranch G A t)
  have first := (mem_filter.mp mem).2
  rw [active_log] at mem
  have eq : branchRatio G A (Real.exp t) = charge G (Real.exp t) := (mem_filter.mp mem).2
  exact (congrArg Real.log eq.symm).trans first

theorem elasticities_at_tie (u : ℝ) :
    let S := active (fun A => branchRatio G A (Real.exp u))
    let g := fun A => elasticity G A (Real.exp u)
    let f := fun t => Real.log (charge G (Real.exp t))
    HasDerivWithinAt f (S.inf' (has_active _) g) (Set.Iio u) u ∧
    HasDerivWithinAt f (S.sup' (has_active _) g) (Set.Ioi u) u := by
  have diff (A : Branch J) : HasDerivAt (logBranch G A) (elasticity G A (Real.exp u)) u :=
    branch_elasticity G A u
  have left := envelope_left diff
  have right := envelope_right diff
  simp only [← log_charge, active_log] at left right
  exact ⟨left, right⟩

end TST.Bottleneck
