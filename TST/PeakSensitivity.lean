module

public import TST.CriticalMargin
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section
noncomputable section
namespace TST.Bottleneck
open Finset Filter Topology Capacity

section Maximum
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def highest (f : ι → ℝ) : ℝ := univ.sup' univ_nonempty f

def active (f : ι → ℝ) := univ.filter (fun i => f i = highest f)

theorem le_highest (f : ι → ℝ) (i : ι) : f i ≤ highest f :=
  le_sup' f (mem_univ i)

theorem active_iff (f : ι → ℝ) (i : ι) :
    i ∈ active f ↔ ∀ j, f j ≤ f i := by
  simp only [active, mem_filter, mem_univ, true_and]
  exact ⟨fun eq j => (le_highest f j).trans_eq eq.symm,
    fun best => le_antisymm (le_highest f i)
      ((sup'_le_iff univ_nonempty _).mpr fun j _ => best j)⟩

theorem has_active (f : ι → ℝ) : (active f).Nonempty := by
  obtain ⟨i, hi, eq⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨i, mem_filter.mpr ⟨hi, eq.symm⟩⟩

/-- A positive gap at one point excludes every inactive branch locally. -/
theorem local_maximum {f : ι → ℝ → ℝ} {x : ℝ} (cont : ∀ i, ContinuousAt (f i) x) :
    ∀ᶠ y in 𝓝 x, highest (fun i => f i y) =
      (active (fun i => f i x)).sup' (has_active _) (fun i => f i y) := by
  let S := active (fun i => f i x)
  obtain ⟨k, hk⟩ := has_active (fun i => f i x)
  have near : ∀ᶠ y in 𝓝 x, ∀ i, i ∉ S → f i y < f k y := by
    apply eventually_all.mpr
    intro i
    by_cases mem : i ∈ S
    · exact Eventually.of_forall fun _ h => (h mem).elim
    have lt : f i x < f k x := by
      have eq : f k x = highest (fun j => f j x) := (mem_filter.mp hk).2
      rw [eq]
      exact (le_highest (fun j => f j x) i).lt_of_ne fun e =>
        mem (mem_filter.mpr ⟨mem_univ _, e⟩)
    exact ((cont i).eventually_lt (cont k) lt).mono fun _ h _ => h
  filter_upwards [near] with y hy
  refine le_antisymm ((sup'_le_iff univ_nonempty _).mpr ?_)
    ((sup'_le_iff (has_active _) _).mpr fun i _ => le_highest (fun j => f j y) i)
  intro i _
  by_cases mem : i ∈ S
  · exact le_sup' (fun j => f j y) mem
  · exact (hy i mem).le.trans (le_sup' (fun j => f j y) hk)

/-- Right derivative of a finite upper envelope, including ties. -/
theorem envelope_right {f : ι → ℝ → ℝ} {g : ι → ℝ} {x : ℝ}
    (diff : ∀ i, HasDerivAt (f i) (g i) x) :
    HasDerivWithinAt (fun y => highest (fun i => f i y))
      ((active (fun i => f i x)).sup' (has_active _) g) (Set.Ioi x) x := by
  let S := active (fun i => f i x)
  have ne : S.Nonempty := has_active _
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  have lim (i : ι) : Tendsto (slope (f i) x) (𝓝[>] x) (𝓝 (g i)) :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp : x ∉ Set.Ioi x)).mp
      (diff i).hasDerivWithinAt
  have limits := Tendsto.finset_sup'_nhds_apply (f := fun i => slope (f i) x) (g := g)
    ne (fun i _ => lim i)
  apply limits.congr'
  have localEq := local_maximum fun i => (diff i).continuousAt
  filter_upwards [self_mem_nhdsWithin, localEq.filter_mono nhdsWithin_le_nhds] with y hy eq
  let h (z : ℝ) := (z - highest (fun i => f i x)) / (y - x)
  have mono : Monotone h := fun _ _ le =>
    div_le_div_of_nonneg_right (sub_le_sub le le_rfl) (sub_nonneg.mpr (le_of_lt hy))
  rw [slope_def_field, eq]
  change S.sup' ne (fun i => slope (f i) x y) = h (S.sup' ne (fun i => f i y))
  rw [apply_sup'_eq_sup'_comp ne h (fun u v => mono.map_max)]
  apply sup'_congr ne rfl
  intro i hi
  have same : f i x = highest (fun j => f j x) := (mem_filter.mp hi).2
  rw [slope_def_field, same]
  rfl

end Maximum

/-- Only nonempty sets of demand types are candidates. -/
abbrev Branch (J : Type*) := {A : Finset J // A.Nonempty}

instance {J : Type*} [Nonempty J] : Nonempty (Branch J) := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact ⟨⟨{j}, singleton_nonempty j⟩⟩

variable {J I : Type*} [DecidableEq J] [Fintype I] {p : I → Finset J}
  {c v : I → ℝ} {d : J → ℝ}

def loadRatio (p : I → Finset J) (c : I → ℝ) (d : J → ℝ) (A : Branch J) :=
  demand d A.val / cut p c A.val

theorem cut_direction (p : I → Finset J) (c v : I → ℝ) (t : ℝ) (A : Finset J) :
    cut p (fun i => c i + t * v i) A = cut p c A + t * cut p v A := by
  unfold cut cutOn
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold contribution
  split <;> simp

variable [Fintype J] [Nonempty J]

def realPeak (p : I → Finset J) (c : I → ℝ) (d : J → ℝ) :=
  highest (loadRatio p c d)

/-- Agreement with the extended-valued routing optimum of Chapter 28. -/
theorem peak_eq (cov : Critical.Covered p c) (d : J → ℝ) :
    peak p c d = ENNReal.ofReal (realPeak p c d) := by
  have eq (A : Branch J) : ratio p c d A.val = ENNReal.ofReal (loadRatio p c d A) :=
    (ENNReal.ofReal_div_of_pos (cov _ A.property)).symm
  apply le_antisymm
  · obtain ⟨A, ne, h⟩ := worst_cut p c d
    rw [← h, eq ⟨A, ne⟩]
    exact ENNReal.ofReal_le_ofReal (le_highest (loadRatio p c d) ⟨A, ne⟩)
  · obtain ⟨A, _, h⟩ := exists_mem_eq_sup' univ_nonempty (loadRatio p c d)
    rw [realPeak, highest, h, ← eq A]
    exact le_iSup (ratio p c d) A.val

theorem feasible_peak (hc : 0 ≤ c) (hd : 0 ≤ d) (cov : Critical.Covered p c) :
    d ∈ feasible p c ↔ realPeak p c d ≤ 1 := by
  rw [nominal_iff hc hd, peak_eq cov]
  simpa only [ENNReal.ofReal_one] using
    (ENNReal.ofReal_le_ofReal_iff (show (0 : ℝ) ≤ 1 from zero_le_one)
      (p := realPeak p c d))

def sensitivity (p : I → Finset J) (c d' : I → ℝ) (d : J → ℝ) :=
  (active (loadRatio p c d)).sup' (has_active _)
    (fun A => -(demand d A.val * cut p d' A.val) / cut p c A.val ^ 2)

/-- 34.4. The right derivative maximizes over *all* currently active cuts. -/
theorem peak_derivative (cov : Critical.Covered p c) (d : J → ℝ) (v : I → ℝ) :
    HasDerivWithinAt (fun t => realPeak p (fun i => c i + t * v i) d)
      (sensitivity p c v d) (Set.Ioi 0) 0 := by
  let f (A : Branch J) (t : ℝ) := loadRatio p (fun i => c i + t * v i) d A
  let g (A : Branch J) := -(demand d A.val * cut p v A.val) / cut p c A.val ^ 2
  have diff (A : Branch J) : HasDerivAt (f A) (g A) 0 := by
    have den := ((hasDerivAt_id' (0 : ℝ)).mul_const (cut p v A.val)).const_add (cut p c A.val)
    have h := (hasDerivAt_const (0 : ℝ) (demand d A.val)).div den
      (by simpa using (cov A.val A.property).ne')
    simpa [f, g, loadRatio, cut_direction, Pi.div_def] using h
  have eq : (fun i => f i 0) = loadRatio p c d := by
    funext A
    simp [f]
  have result := envelope_right diff
  rw [eq] at result
  exact result

theorem active_demand_pos (cov : Critical.Covered p c) (hd : 0 ≤ d) (nz : d ≠ 0)
    {A : Branch J} (mem : A ∈ active (loadRatio p c d)) : 0 < demand d A.val := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp nz
  let B : Branch J := ⟨{j}, singleton_nonempty j⟩
  have pos : 0 < demand d B.val := by
    simpa [B, demand] using lt_of_le_of_ne (hd j) (Ne.symm hj)
  have lt := (div_pos pos (cov _ B.property)).trans_le ((active_iff _ _).mp mem B)
  simpa only [zero_mul] using (lt_div_iff₀ (cov _ A.property)).mp lt

theorem improves_iff (cov : Critical.Covered p c) (hd : 0 ≤ d) (nz : d ≠ 0) (v : I → ℝ) :
    sensitivity p c v d < 0 ↔
      ∀ A ∈ active (loadRatio p c d), 0 < cut p v A.val := by
  rw [sensitivity, sup'_lt_iff]
  apply forall_congr'
  intro A
  apply forall_congr'
  intro mem
  rw [div_lt_iff₀ (sq_pos_of_pos (cov _ A.property)), zero_mul, neg_lt_zero,
    mul_pos_iff_of_pos_left (active_demand_pos cov hd nz mem)]

end TST.Bottleneck
