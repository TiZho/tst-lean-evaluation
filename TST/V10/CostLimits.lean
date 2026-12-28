module

public import TST.V10.Certificates
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

open Filter Topology
variable {P : Type*} (s : Finset P) (q : P → ℝ) (c : P → ℝ → ℝ)

def eligible (x : ℝ) := s.filter (fun p => x ≤ q p)
def beyond (x : ℝ) := s.filter (fun p => x < q p)
def cost (x : ℝ) := price (eligible s q x) (fun p => c p x)
def after (x : ℝ) := price (beyond s q x) (fun p => c p x)

theorem cost_mono (hc : ∀ p ∈ s, MonotoneOn (c p) (Set.Icc 0 (q p))) :
    MonotoneOn (cost s q c) (Set.Ici 0) := by
  intro x hx y _ h
  apply Finset.le_inf_iff.mpr
  intro p hp
  obtain ⟨hs,hy⟩ := mem_filter.mp hp
  exact price_le.mpr ⟨p,mem_filter.mpr ⟨hs,h.trans hy⟩,
    hc p hs ⟨hx,h.trans hy⟩ ⟨le_trans hx h,hy⟩ h⟩

variable (hc : ∀ p ∈ s, ContinuousOn (c p) (Set.Icc 0 (q p)))
include hc

theorem cost_lsc : LowerSemicontinuousOn (cost s q c) (Set.Ici 0) := by
  intro x hx b hb
  have bt : b < ⊤ := hb.trans_le le_top
  have each : ∀ᶠ y in 𝓝[Set.Ici 0] x, ∀ p ∈ s, y ≤ q p → b < (c p y : WithTop ℝ) := by
    apply (eventually_all_finset s).mpr
    intro p hp
    by_cases h : x ≤ q p
    · have lt := (Finset.lt_inf_iff bt).mp hb p (mem_filter.mpr ⟨hp,h⟩)
      have t := WithTop.continuous_coe.continuousAt.tendsto.comp (hc p hp x ⟨hx,h⟩)
      obtain ⟨u,hu,hu'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        (t.eventually (lt_mem_nhds lt))
      filter_upwards [mem_nhdsWithin_of_mem_nhds hu,self_mem_nhdsWithin] with y hy hy0
      exact fun ha => hu' ⟨hy,hy0,ha⟩
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (lt_of_not_ge h))] with y hy
      exact fun ha => False.elim ((not_le.mpr hy) ha)
  filter_upwards [each] with y hy
  exact (Finset.lt_inf_iff bt).mpr fun p hp =>
    hy p (mem_filter.mp hp).1 (mem_filter.mp hp).2

theorem closed_budget :
    IsClosed {z : ℝ × ℝ | 0 ≤ z.1 ∧ cost s q c z.1 ≤ ↑z.2} := by
  have he := (lowerSemicontinuousOn_iff_isClosed_epigraph isClosed_Ici).mp (cost_lsc s q c hc)
  exact he.preimage (continuous_fst.prodMk (WithTop.continuous_coe.comp continuous_snd))

theorem left_limit (hm : ∀ p ∈ s, MonotoneOn (c p) (Set.Icc 0 (q p))) {x : ℝ} (hx : 0 < x) :
    Tendsto (cost s q c) (𝓝[<] x) (𝓝 (cost s q c x)) := by
  have pos : Set.Ici 0 ∈ 𝓝[<] x := mem_nhdsWithin_of_mem_nhds (le_mem_nhds hx)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact (cost_lsc s q c hc x hx.le b hb).filter_mono (nhdsWithin_le_of_mem pos)
  · intro b hb
    filter_upwards [pos,self_mem_nhdsWithin] with y hy h
    exact (cost_mono s q c hm hy hx.le (le_of_lt h)).trans_lt hb

/-- 5.4. This limit includes the case in which all certificates expire. -/
theorem right_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (cost s q c) (𝓝[>] x) (𝓝 (after s q c x)) := by
  have t : Tendsto (fun y => price (beyond s q x) (fun p => c p y))
      (𝓝[>] x) (𝓝 (after s q c x)) := by
    apply Tendsto.finset_inf_nhds_apply (f := fun p y => (c p y : WithTop ℝ))
    intro p hp
    obtain ⟨hs,h⟩ := mem_filter.mp hp
    apply WithTop.continuous_coe.continuousAt.tendsto.comp
    apply (hc p hs x ⟨hx,h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds h)] with y hy hq
    exact ⟨hx.trans (le_of_lt hy),hq⟩
  apply t.congr'
  have all : ∀ᶠ y in 𝓝[>] x, ∀ p ∈ s, x < q p → y ≤ q p := by
    apply (eventually_all_finset s).mpr
    intro p _
    by_cases h : x < q p
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds h)] with y hy
      exact fun _ => hy
    · exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [all,self_mem_nhdsWithin] with y hy h
  have eq : beyond s q x = eligible s q y := by
    ext p
    simp only [beyond,eligible,mem_filter]
    exact ⟨fun ⟨a,b⟩ => ⟨a,hy p a b⟩,fun ⟨a,b⟩ => ⟨a,lt_of_lt_of_le h b⟩⟩
  rw [eq]
  rfl

omit hc in
theorem jump_iff {x : ℝ} (h : (eligible s q x).Nonempty) :
    cost s q c x < after s q c x ↔
      ¬ ∃ p ∈ beyond s q x, cost s q c x = ↑(c p x) := by
  have sub : beyond s q x ⊆ eligible s q x := by
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨a,b.le⟩
  unfold cost after
  rw [← same_price (c := fun p => c p x) sub h]
  exact ⟨fun lt => lt.ne', fun ne => lt_of_le_of_ne (price_anti _ sub) (Ne.symm ne)⟩

omit hc in
theorem infinite_jump (x : ℝ) : after s q c x = ⊤ ↔ beyond s q x = ∅ := price_top

end TST.V10.Frontier
