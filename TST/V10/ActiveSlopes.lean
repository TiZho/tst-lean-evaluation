module

public import TST.V10.Certificates
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

open Filter Topology
variable {P : Type*} {s : Finset P} (hs : s.Nonempty) (c : P → ℝ → ℝ)

def best (x : ℝ) := s.inf' hs (fun p => c p x)
def active (x : ℝ) := s.filter (fun p => best hs c x = c p x)

theorem best_le {p : P} (hp : p ∈ s) (x : ℝ) : best hs c x ≤ c p x :=
  Finset.inf'_le (fun i => c i x) hp

theorem active_nonempty (x : ℝ) : (active hs c x).Nonempty := by
  obtain ⟨p,hp,e⟩ := s.exists_mem_eq_inf' hs (fun p => c p x)
  exact ⟨p,mem_filter.mpr ⟨hp,e⟩⟩

theorem variation (x y : ℝ) :
    |best hs c y - best hs c x| ≤ s.sup' hs (fun p => |c p y - c p x|) := by
  obtain ⟨i,hi,ei⟩ := s.exists_mem_eq_inf' hs (fun p => c p x)
  obtain ⟨j,hj,ej⟩ := s.exists_mem_eq_inf' hs (fun p => c p y)
  change best hs c x = _ at ei
  change best hs c y = _ at ej
  apply abs_le.mpr
  constructor
  · have a := (abs_le.mp (le_sup' (fun p => |c p y - c p x|) hj)).1
    linarith [best_le hs c hj x]
  · have a := (abs_le.mp (le_sup' (fun p => |c p y - c p x|) hi)).2
    linarith [best_le hs c hi y]

variable {x : ℝ}

theorem local_active (hc : ∀ p ∈ s, ContinuousAt (c p) x) :
    ∀ᶠ y in 𝓝 x, active hs c y ⊆ active hs c x := by
  have t : ContinuousAt (best hs c) x :=
    ContinuousAt.finset_inf'_apply hs hc
  have all : ∀ᶠ y in 𝓝 x, ∀ p ∈ s, best hs c y = c p y → best hs c x = c p x := by
    apply (eventually_all_finset s).mpr
    intro p hp
    rcases (best_le hs c hp x).eq_or_lt with h|h
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [t.eventually_lt (hc p hp) h] with y hy
      exact fun he => (hy.ne he).elim
  filter_upwards [all] with y hy p hp
  obtain ⟨a,b⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨a,hy p a b⟩

theorem unique_stable (hc : ∀ p ∈ s, ContinuousAt (c p) x) {p : P}
    (hu : active hs c x = {p}) : ∀ᶠ y in 𝓝 x, active hs c y = {p} := by
  filter_upwards [local_active hs c hc] with y hy
  rw [hu] at hy
  obtain ⟨i,hi⟩ := active_nonempty hs c y
  exact Subset.antisymm hy (singleton_subset_iff.mpr ((mem_singleton.mp (hy hi)) ▸ hi))

theorem gap_stable {i : P} (hi : i ∈ s) {g L y : ℝ}
    (gap : ∀ j ∈ s, j ≠ i → c i x + g ≤ c j x)
    (lip : ∀ j ∈ s, |c j y - c j x| ≤ L * |y-x|)
    (small : 2 * L * |y-x| < g) : active hs c y = {i} := by
  apply Subset.antisymm
  · intro j hj
    obtain ⟨a,b⟩ := mem_filter.mp hj
    apply mem_singleton.mpr
    by_contra h
    linarith [(abs_le.mp (lip j a)).1, (abs_le.mp (lip i hi)).2,
      gap j a h,best_le hs c hi y]
  · apply singleton_subset_iff.mpr
    refine mem_filter.mpr ⟨hi,le_antisymm (best_le hs c hi y) ?_⟩
    apply (le_inf'_iff _ _).mpr
    intro j hj
    by_cases h : j = i
    · exact h ▸ le_rfl
    linarith [(abs_le.mp (lip j hj)).1,(abs_le.mp (lip i hi)).2,gap j hj h]

/-- At a tie, the cheapest right slope and the largest left slope prevail. -/
theorem slopes (d : P → ℝ) (hd : ∀ p ∈ s, HasDerivAt (c p) (d p) x) :
    HasDerivWithinAt (best hs c) ((active hs c x).inf' (active_nonempty hs c x) d)
      (Set.Ioi x) x ∧
    HasDerivWithinAt (best hs c) ((active hs c x).sup' (active_nonempty hs c x) d)
      (Set.Iio x) x := by
  have near := local_active hs c (x := x) (fun p hp => (hd p hp).continuousAt)
  have lim (u : Set ℝ) (i) (hi : i ∈ active hs c x) :
      Tendsto (slope (c i) x) (𝓝[u \ {x}] x) (𝓝 (d i)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp (hd i (mem_filter.mp hi).1).hasDerivWithinAt
  constructor
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    apply (Tendsto.finset_inf'_nhds_apply (active_nonempty hs c x) (lim (Set.Ioi x))).congr'
    filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with y hy sub
    obtain ⟨i,hi⟩ := active_nonempty hs c y
    apply le_antisymm
    · apply (inf'_le_iff _).mpr
      refine ⟨i,sub hi,?_⟩
      rw [slope_def_field,slope_def_field,(mem_filter.mp hi).2,(mem_filter.mp (sub hi)).2]
    · apply (le_inf'_iff _ _).mpr
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      rw [slope_def_field,slope_def_field,b]
      exact div_le_div_of_nonneg_right (sub_le_sub (best_le hs c a y) le_rfl)
        (sub_nonneg.mpr (le_of_lt hy.1))
  · rw [hasDerivWithinAt_iff_tendsto_slope]
    apply (Tendsto.finset_sup'_nhds_apply (active_nonempty hs c x) (lim (Set.Iio x))).congr'
    filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds] with y hy sub
    obtain ⟨i,hi⟩ := active_nonempty hs c y
    apply le_antisymm
    · apply (sup'_le_iff _ _).mpr
      intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      rw [slope_def_field,slope_def_field,b]
      exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr (le_of_lt hy.1))
        (sub_le_sub (best_le hs c a y) le_rfl)
    · apply (le_sup'_iff _).mpr
      refine ⟨i,sub hi,?_⟩
      rw [slope_def_field,slope_def_field,(mem_filter.mp hi).2,(mem_filter.mp (sub hi)).2]

end TST.V10.Frontier
