module

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace TST.BoundaryContracts

open Metric Filter Set
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cône contingent à droite, écrit avec le pas s − t. -/
def Tangent (C : Set E) (t : ℝ) (y v : E) : Prop :=
  ∀ ε > (0 : ℝ), ∃ᶠ s in 𝓝[>] t, infDist (y + (s - t) • v) C < ε * (s - t)

private theorem slope_bound {C : Set E} {x : ℝ → E} {t : ℝ} {u v y : E}
    (motion : HasDerivWithinAt x u (Ici t) t) (nearest : infDist (x t) C = dist (x t) y)
    (tan : Tangent C t y v) {r : ℝ} (hr : dist u v < r) :
    ∃ᶠ s in 𝓝[>] t, (s - t)⁻¹ * (infDist (x s) C - infDist (x t) C) < r := by
  let ε := (r - dist u v) / 2
  have ep : 0 < ε := by unfold ε; linarith
  have err := ((motion.mono Ioi_subset_Ici_self).isLittleO.bound ep)
  apply ((tan ε ep).and_eventually (err.and self_mem_nhdsWithin)).mono
  rintro s ⟨step, err, hs⟩
  have dt : 0 < s - t := sub_pos.mpr hs
  rw [Real.norm_eq_abs, abs_of_pos dt] at err
  have d : dist (x s) (y + (s - t) • v) ≤
      ε * (s - t) + dist (x t) y + (s - t) * dist u v := by
    rw [dist_eq_norm, show x s - (y + (s - t) • v) =
      (x s - x t - (s - t) • u) + (x t - y) + (s - t) • (u - v) by rw [smul_sub]; abel]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_add_le _ _).trans (add_le_add err (le_of_eq (dist_eq_norm _ _).symm))
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos dt, dist_eq_norm]
  have upper : infDist (x s) C ≤ infDist (y + (s - t) • v) C + dist (x s) (y + (s - t) • v) :=
    infDist_le_infDist_add_dist
  rw [inv_mul_lt_iff₀ dt, nearest]
  unfold ε at step d
  linarith

/-- Critère de tangence sur un segment. La constante spatiale est uniforme sur
chaque boule et sur le segment considéré, sans borne globale sur tout l'espace. -/
theorem invariant [ProperSpace E] {C : Set E} (closed : IsClosed C)
    {a b : ℝ} {x : ℝ → E} {F : ℝ → E → E}
    (cont : ContinuousOn x (Icc a b)) (initial : x a ∈ C)
    (motion : ∀ t ∈ Ico a b, HasDerivWithinAt x (F t (x t)) (Ici t) t)
    (lip : ∀ R : ℝ, ∃ K : ℝ, ∀ t ∈ Ico a b, ∀ y ∈ closedBall (x a) R,
      ∀ z ∈ closedBall (x a) R, dist (F t y) (F t z) ≤ K * dist y z)
    (tan : ∀ t ∈ Ico a b, ∀ y ∈ C, Tangent C t y (F t y)) :
    ∀ t ∈ Icc a b, x t ∈ C := by
  have ne : C.Nonempty := ⟨_, initial⟩
  obtain ⟨R, bound⟩ := (isCompact_Icc.image_of_continuousOn cont).isBounded.subset_closedBall (x a)
  obtain ⟨K, hl⟩ := lip (2 * R)
  let d := fun t => infDist (x t) C
  have dc : ContinuousOn d (Icc a b) := (continuous_infDist_pt C).comp_continuousOn cont
  have slope (t : ℝ) (ht : t ∈ Ico a b) (r : ℝ) (hr : K * d t < r) :
      ∃ᶠ s in 𝓝[>] t, (s - t)⁻¹ * (d s - d t) < r := by
    obtain ⟨y, hy, eq⟩ := closed.exists_infDist_eq_dist ne (x t)
    have hx : dist (x t) (x a) ≤ R := bound ⟨t, Ico_subset_Icc_self ht, rfl⟩
    have dy : dist (x t) y ≤ R := eq ▸ (infDist_le_dist_of_mem initial).trans hx
    have hx' : x t ∈ closedBall (x a) (2 * R) := by
      rw [mem_closedBall]
      linarith [dist_nonneg (x := x t) (y := x a)]
    have hy' : y ∈ closedBall (x a) (2 * R) := by
      rw [mem_closedBall]
      linarith [dist_triangle y (x t) (x a), dist_comm y (x t)]
    apply slope_bound (motion t ht) eq (tan t ht y hy)
    exact (hl t ht _ hx' _ hy').trans_lt (by simpa [d, eq] using hr)
  have h := le_gronwallBound_of_liminf_deriv_right_le (δ := 0) (K := K) (ε := 0)
    dc slope (le_of_eq (infDist_zero_of_mem initial)) (fun _ _ => le_add_of_nonneg_right le_rfl)
  intro t ht
  apply (closed.mem_iff_infDist_zero ne).mpr
  have upper := h t ht
  rw [gronwallBound_ε0_δ0] at upper
  exact le_antisymm upper infDist_nonneg

theorem interior_tangent {C : Set E} {y : E} (hy : y ∈ interior C) (t : ℝ) (v : E) :
    Tangent C t y v := by
  intro ε ep
  have h : Continuous (fun s : ℝ => y + (s - t) • v) := by fun_prop
  have near : ∀ᶠ s in 𝓝[>] t, y + (s - t) • v ∈ C := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    apply (h.tendsto t).eventually
    simpa using mem_interior_iff_mem_nhds.mp hy
  apply Filter.Eventually.frequently
  filter_upwards [near, self_mem_nhdsWithin] with s hs ht
  rw [infDist_zero_of_mem hs]
  exact mul_pos ep (sub_pos.mpr ht)

omit [NormedSpace ℝ E] in
/-- Une régularité locale conjointe suffit à l'estimation spatiale sur chaque boule. -/
theorem local_bound [ProperSpace E] (F : ℝ → E → E) (a b : ℝ) (c : E)
    (lip : LocallyLipschitz (Function.uncurry F)) (R : ℝ) :
    ∃ K : ℝ, ∀ t ∈ Ico a b, ∀ y ∈ closedBall c R, ∀ z ∈ closedBall c R,
      dist (F t y) (F t z) ≤ K * dist y z := by
  have compact : IsCompact (Icc a b ×ˢ closedBall c R) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨K, h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact compact
    lip.locallyLipschitzOn
  refine ⟨K, fun t ht y hy z hz => ?_⟩
  simpa [Prod.dist_eq] using h.dist_le_mul (t, y) ⟨Ico_subset_Icc_self ht, hy⟩
    (t, z) ⟨Ico_subset_Icc_self ht, hz⟩

/-- 6.4. Chaque contrainte est exprimée dans l'espace commun (par exemple
un cylindre sur un module). P indexe les segments et les entrées externes.
La qualification des intersections est explicite. -/
theorem composition [ProperSpace E] {I P : Type*} (C : I → Set E)
    (closed : ∀ i, IsClosed (C i)) (a b : P → ℝ) (x : P → ℝ → E) (F : P → ℝ → E → E)
    (allowed : I → P → ℝ → E → Prop)
    (cont : ∀ p, ContinuousOn (x p) (Icc (a p) (b p)))
    (motion : ∀ p t, t ∈ Ico (a p) (b p) → HasDerivWithinAt (x p) (F p t (x p t)) (Ici t) t)
    (lip : ∀ p R, ∃ K : ℝ, ∀ t ∈ Ico (a p) (b p), ∀ y ∈ closedBall (x p (a p)) R,
      ∀ z ∈ closedBall (x p (a p)) R, dist (F p t y) (F p t z) ≤ K * dist y z)
    (ports : ∀ p t, t ∈ Ico (a p) (b p) → ∀ y ∈ ⋂ i, C i, ∀ i, allowed i p t y)
    (cert : ∀ i p t, t ∈ Ico (a p) (b p) → ∀ y ∈ ⋂ j, C j, y ∈ frontier (C i) →
      allowed i p t y → Tangent (C i) t y (F p t y))
    (qualified : ∀ t y, y ∈ ⋂ i, C i → ∀ v,
      (∀ i, Tangent (C i) t y v) → Tangent (⋂ i, C i) t y v)
    (reset : E → E → Prop) (safe : ∀ y z, reset y z → y ∈ ⋂ i, C i → z ∈ ⋂ i, C i)
    {start stop : E} (initial : start ∈ ⋂ i, C i)
    (path : Relation.ReflTransGen (fun y z => reset y z ∨
      ∃ p t, t ∈ Icc (a p) (b p) ∧ y = x p (a p) ∧ z = x p t) start stop) :
    stop ∈ ⋂ i, C i := by
  induction path with
  | refl => exact initial
  | tail _ edge ih =>
    rcases edge with jump | ⟨p, t, ht, rfl, rfl⟩
    · exact safe _ _ jump ih
    · refine invariant (isClosed_iInter closed) (cont p) ih (motion p) (lip p) ?_ t ht
      intro s hs y hy
      apply qualified s y hy
      intro i
      by_cases inside : y ∈ interior (C i)
      · exact interior_tangent inside _ _
      · exact cert i p s hs y hy ⟨subset_closure (mem_iInter.mp hy i), inside⟩ (ports p s hs y hy i)

end TST.BoundaryContracts
