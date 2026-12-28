module

public import TST.V10.CostLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Frontier
open Finset
open scoped Classical

open Filter Topology
variable {P X : Type*} [TopologicalSpace X] (s : Finset P)
  (F : P → Set X) (c : P → X → ℝ)

def localCost (x : X) := price (s.filter (fun p => x ∈ F p)) (fun p => c p x)

variable (closed : ∀ p ∈ s, IsClosed (F p)) (hc : ∀ p ∈ s, ContinuousOn (c p) (F p))
  {x : X}
include closed hc

theorem local_test (h : localCost s F c x < ⊤) :
    ContinuousAt (localCost s F c) x ↔
      ∀ᶠ y in 𝓝 x, ∃ p ∈ s, x ∈ F p ∧ localCost s F c x = ↑(c p x) ∧ y ∈ F p := by
  have lower (p) (hp : p ∈ s) (hx : x ∈ F p) :
      localCost s F c x ≤ ↑(c p x) :=
    price_le.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩,le_rfl⟩
  have absent (p) (hp : p ∈ s) (hx : x ∉ F p) : ∀ᶠ y in 𝓝 x, y ∉ F p :=
    (closed p hp).isOpen_compl.mem_nhds hx
  have along (p) (hp : p ∈ s) (hx : x ∈ F p) :
      Tendsto (fun y => (c p y : WithTop ℝ)) (𝓝[F p] x) (𝓝 (↑(c p x) : WithTop ℝ)) :=
    WithTop.continuous_coe.continuousAt.tendsto.comp (hc p hp x hx)
  constructor
  · intro cont
    have all : ∀ᶠ y in 𝓝 x, ∀ p ∈ s, y ∈ F p → localCost s F c y = ↑(c p y) →
        x ∈ F p ∧ localCost s F c x = ↑(c p x) := by
      apply (eventually_all_finset s).mpr
      intro p hp
      by_cases hx : x ∈ F p
      · rcases (lower p hp hx).eq_or_lt with e|lt
        · exact Eventually.of_forall fun _ _ _ => ⟨hx,e⟩
        · have near := (cont.tendsto.mono_left (nhdsWithin_le_nhds (s := F p))).eventually_lt
            (along p hp hx) lt
          filter_upwards [eventually_nhdsWithin_iff.mp near] with y hy
          exact fun a b => ((hy a).ne b).elim
      · filter_upwards [absent p hp hx] with y hy
        exact fun a => (hy a).elim
    filter_upwards [all,cont.eventually (gt_mem_nhds h)] with y hy finite
    have ne : (s.filter (fun p => y ∈ F p)).Nonempty :=
      nonempty_iff_ne_empty.mpr fun e => finite.ne (price_top.mpr e)
    obtain ⟨p,hp,e⟩ := exists_mem_eq_inf _ ne (fun p => (c p y : WithTop ℝ))
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact ⟨p,a,(hy p a b e).1,(hy p a b e).2,b⟩
  · intro cover
    apply tendsto_order.mpr
    constructor
    · intro a ha
      have all : ∀ᶠ y in 𝓝 x, ∀ p ∈ s, y ∈ F p → a < (c p y : WithTop ℝ) := by
        apply (eventually_all_finset s).mpr
        intro p hp
        by_cases hx : x ∈ F p
        · exact eventually_nhdsWithin_iff.mp ((along p hp hx).eventually
            (lt_mem_nhds (ha.trans_le (lower p hp hx))))
        · filter_upwards [absent p hp hx] with y hy
          exact fun a => (hy a).elim
      filter_upwards [all] with y hy
      exact (Finset.lt_inf_iff (ha.trans h)).mpr fun p hp =>
        hy p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    · intro a ha
      have all : ∀ᶠ y in 𝓝 x, ∀ p ∈ s, x ∈ F p → localCost s F c x = ↑(c p x) →
          y ∈ F p → (c p y : WithTop ℝ) < a := by
        apply (eventually_all_finset s).mpr
        intro p hp
        by_cases opt : x ∈ F p ∧ localCost s F c x = ↑(c p x)
        · have ev := eventually_nhdsWithin_iff.mp ((along p hp opt.1).eventually
            (gt_mem_nhds (opt.2 ▸ ha : (c p x : WithTop ℝ) < a)))
          exact ev.mono fun _ hy _ _ => hy
        · exact Eventually.of_forall fun _ hx e => (opt ⟨hx,e⟩).elim
      filter_upwards [all,cover] with y hy hcov
      obtain ⟨p,hp,hx,e,a'⟩ := hcov
      exact lt_of_le_of_lt (price_le.mpr ⟨p,mem_filter.mpr ⟨hp,a'⟩,le_rfl⟩) (hy p hp hx e a')

omit closed hc in
/-- Each row of an affine constraint along a ray is a residual plus t times a slope. -/
theorem affine_ray {J : Type*} (rows : Finset J) (a d : J → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (∀ j ∈ rows, a j + t * d j ≤ 0) ↔
      ∀ j ∈ rows, a j ≤ 0 ∧ (a j = 0 → d j ≤ 0) := by
  have all : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j ∈ rows, a j + t * d j ≤ 0 ↔
      a j ≤ 0 ∧ (a j = 0 → d j ≤ 0) := by
    apply (eventually_all_finset rows).mpr
    intro j _
    have ct : ContinuousWithinAt (fun t => a j + t * d j) (Set.Ioi 0) 0 :=
      (continuous_const.add (continuous_id.mul continuous_const)).continuousWithinAt
    rcases lt_trichotomy (a j) 0 with lt|eq|gt
    · filter_upwards [ct.eventually (gt_mem_nhds (show a j + 0 * d j < 0 by simpa using lt))] with t ht
      exact iff_of_true (le_of_lt ht) ⟨lt.le,fun h => (lt.ne h).elim⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [eq,zero_add,le_refl,true_implies,true_and]
      have pos : 0 < t := ht
      exact ⟨fun h => le_of_not_gt fun hd => (mul_pos pos hd).not_ge h,
        fun h => mul_nonpos_of_nonneg_of_nonpos pos.le h⟩
    · filter_upwards [ct.eventually (lt_mem_nhds (show 0 < a j + 0 * d j by simpa using gt))] with t ht
      exact iff_of_false (not_le_of_gt ht) (fun h => gt.not_ge h.1)
  exact all.mono fun _ h => forall_congr' fun j => forall_congr' fun hj => h j hj

omit closed hc in
theorem ray_limit {J : Type*} (rows : P → Finset J) (a d : P → J → ℝ)
    (f : P → ℝ → ℝ) (cont : ∀ p ∈ s, ContinuousOn (f p)
      {t | ∀ j ∈ rows p, a p j + t * d p j ≤ 0}) :
    Tendsto (fun t => price (s.filter fun p => ∀ j ∈ rows p, a p j + t * d p j ≤ 0)
      (fun p => f p t)) (𝓝[>] (0:ℝ))
      (𝓝 (price (s.filter fun p => ∀ j ∈ rows p, a p j ≤ 0 ∧ (a p j = 0 → d p j ≤ 0))
        (fun p => f p 0))) := by
  let T := s.filter fun p => ∀ j ∈ rows p, a p j ≤ 0 ∧ (a p j = 0 → d p j ≤ 0)
  have lim : Tendsto (fun t => price T (fun p => f p t)) (𝓝[>] (0:ℝ))
      (𝓝 (price T (fun p => f p 0))) := by
    apply Tendsto.finset_inf_nhds_apply (f := fun p t => (f p t : WithTop ℝ))
    intro p hp
    obtain ⟨hs,h⟩ := mem_filter.mp hp
    apply WithTop.continuous_coe.continuousAt.tendsto.comp
    have mem : ∀ j ∈ rows p, a p j + 0 * d p j ≤ 0 := by
      intro j hj
      simpa using (h j hj).1
    apply (cont p hs 0 mem).mono_of_mem_nhdsWithin
    exact (affine_ray (rows p) (a p) (d p)).mono fun _ ht => ht.mpr h
  apply lim.congr'
  have all := (eventually_all_finset s).mpr (fun p _ => affine_ray (rows p) (a p) (d p))
  filter_upwards [all] with t ht
  exact congrArg (fun u => price u (fun p => f p t)) (filter_congr fun p hp => (ht p hp).symm)

end TST.V10.Frontier
