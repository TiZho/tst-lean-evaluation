module

public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Order.MonotoneConvergence

@[expose] public section

namespace TST.DissipativeStability

open Filter Set
open scoped NNReal Topology

variable {X : Type*} [MetricSpace X] [CompactSpace X]

/-- Sur le domaine compact positivement invariant, chaque point limite possède
un antécédent dans le même ensemble limite pour toute durée positive. -/
theorem omega_image (φ : Flow ℝ≥0 X) (x : X) (s : ℝ≥0) :
    φ s '' omegaLimit atTop φ {x} = omegaLimit atTop φ {x} := by
  let W := omegaLimit atTop φ {x}
  have forward := Flow.isInvariant_omegaLimit atTop φ {x}
    (fun t => tendsto_atTop_mono (fun _ => le_add_self) tendsto_id)
  apply Subset.antisymm (image_subset_iff.mpr (forward s))
  intro y hy
  have cluster := (mem_omegaLimit_singleton_iff_mapClusterPt atTop φ x y).mp hy
  obtain ⟨t, hty, ht⟩ := cluster.exists_seq_tendsto
  let back (n : ℕ) := t n - s
  have late : Tendsto back atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [ht.eventually_ge_atTop (b + s)] with n hn
    exact le_tsub_of_add_le_right hn
  obtain ⟨z, _, k, inc, hz⟩ := isCompact_univ.tendsto_subseq
    (x := fun n => φ (back n) x) (fun _ => mem_univ _)
  have hzW : z ∈ W := (mem_omegaLimit_singleton_iff_mapClusterPt atTop φ x z).mpr
    (hz.mapClusterPt.of_comp (late.comp inc.tendsto_atTop))
  refine ⟨z, hzW, tendsto_nhds_unique ((φ.continuous_toFun s).continuousAt.tendsto.comp hz) ?_⟩
  apply (hty.comp inc.tendsto_atTop).congr'
  filter_upwards [(ht.comp inc.tendsto_atTop).eventually_ge_atTop s] with n hn
  change φ (t (k n)) x = φ s (φ (t (k n) - s) x)
  change s ≤ t (k n) at hn
  rw [← φ.map_add, add_tsub_cancel_of_le hn]

/-- 3.2. X représente le sous-niveau compact muni du semi-flot non forcé.
La détectabilité porte sur les ensembles invariants au sens de l'égalité des images. -/
theorem asymptotic_stability (φ : Flow ℝ≥0 X) (V D : X → ℝ) (e : X)
    (continuousV : Continuous V) (at_eq : V e = 0) (definite : ∀ x ≠ e, 0 < V x)
    (loss : ∀ x, 0 ≤ D x)
    (energy : ∀ (x : X) (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun r : ℝ => V (φ r.toNNReal x)) (-D (φ t.toNNReal x)) (Ici 0) t)
    (detect : ∀ S : Set X, (∀ t, φ t '' S = S) → S ⊆ {x | D x = 0} → S ⊆ {e}) :
    (∀ N ∈ 𝓝 e, ∀ᶠ x in 𝓝 e, ∀ t, φ t x ∈ N) ∧
    (∀ x, Tendsto (fun t => φ t x) atTop (𝓝 e)) := by
  have nonneg (x : X) : 0 ≤ V x := by
    by_cases h : x = e
    · simp [h, at_eq]
    · exact (definite x h).le
  have down (x : X) : Antitone (fun t => V (φ t x)) := by
    have anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0:ℝ))
      (fun r hr => (energy x r hr).continuousWithinAt)
      (fun r hr => (energy x r (interior_subset hr)).mono interior_subset)
      (fun r _ => neg_nonpos.mpr (loss (φ r.toNNReal x)))
    intro a b hab
    simpa using anti a.property b.property hab
  constructor
  · intro N hN
    obtain ⟨O, hON, hO, he⟩ := mem_nhds_iff.mp hN
    by_cases empty : Oᶜ = ∅
    · have all : O = univ := compl_empty_iff.mp empty
      exact Eventually.of_forall fun x t => hON (all ▸ mem_univ _)
    obtain ⟨m, hm, least⟩ := hO.isClosed_compl.isCompact.exists_isMinOn
      (nonempty_iff_ne_empty.mpr empty) continuousV.continuousOn
    have below : V e < V m := at_eq ▸ definite m (fun h => hm (h ▸ he))
    filter_upwards [continuousV.continuousAt.eventually_lt continuousAt_const below] with x hx
    intro t
    apply hON
    by_contra outside
    have h : V (φ t x) ≤ V x := by simpa using down x (show (0:ℝ≥0) ≤ t from zero_le)
    exact (not_lt_of_ge (least outside)) (lt_of_le_of_lt h hx)
  · intro x
    let W := omegaLimit atTop φ {x}
    let l := ⨅ t, V (φ t x)
    have limit : Tendsto (fun t => V (φ t x)) atTop (𝓝 l) :=
      tendsto_atTop_ciInf (down x) ⟨0, by rintro _ ⟨t, rfl⟩; exact nonneg _⟩
    have level (y : X) (hy : y ∈ W) : V y = l := by
      obtain ⟨t, ht, late⟩ :=
        ((mem_omegaLimit_singleton_iff_mapClusterPt atTop φ x y).mp hy).exists_seq_tendsto
      exact tendsto_nhds_unique (continuousV.continuousAt.tendsto.comp ht) (limit.comp late)
    have inv : ∀ s, φ s '' W = W := omega_image φ x
    have zero_loss : W ⊆ {y | D y = 0} := by
      intro y hy
      have constant (r : ℝ) : V (φ r.toNNReal y) = l := by
        apply level
        rw [← inv r.toNNReal]
        exact mem_image_of_mem _ hy
      have dz := energy y 0 le_rfl
      have flat : HasDerivWithinAt (fun r : ℝ => V (φ r.toNNReal y)) 0 (Ici 0) 0 :=
        (hasDerivWithinAt_const 0 (Ici (0:ℝ)) l).congr (fun r _ => constant r) (constant 0)
      have eq := (dz.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (flat.derivWithin (uniqueDiffWithinAt_Ici 0))
      simpa using eq
    have contained := detect W inv zero_loss
    apply tendsto_nhds.mpr
    intro O hO he
    have maps := eventually_mapsTo_of_isOpen_of_omegaLimit_subset atTop φ {x} hO
      (contained.trans (singleton_subset_iff.mpr he))
    exact maps.mono fun t ht => ht (mem_singleton x)

/-- Quand le sous-niveau contient un voisinage de e, la stabilité relative
et l'attraction sur le sous-niveau donnent les deux garanties dans l'espace ambiant. -/
theorem local_of_invariant_neighborhood {Y : Type*} [TopologicalSpace Y] {Ω : Set Y}
    (e : Ω) (neighborhood : Ω ∈ 𝓝 (e : Y)) (φ : Flow ℝ≥0 Ω)
    (stable : ∀ N ∈ 𝓝 e, ∀ᶠ x in 𝓝 e, ∀ t, φ t x ∈ N)
    (attract : ∀ x, Tendsto (fun t => φ t x) atTop (𝓝 e)) :
    (∀ N ∈ 𝓝 (e : Y), ∀ᶠ y in 𝓝 (e : Y), ∃ h : y ∈ Ω, ∀ t, (φ t ⟨y, h⟩ : Y) ∈ N) ∧
    (∀ᶠ y in 𝓝 (e : Y), ∃ h : y ∈ Ω, Tendsto (fun t => (φ t ⟨y, h⟩ : Y)) atTop (𝓝 (e : Y))) := by
  have nhds := map_nhds_subtype_coe_eq_nhds e.property neighborhood
  constructor
  · intro N hN
    rw [← nhds]
    change ∀ᶠ (x : Ω) in 𝓝 e, ∃ h : (x : Y) ∈ Ω, ∀ t, (φ t ⟨x, h⟩ : Y) ∈ N
    exact (stable (Subtype.val ⁻¹' N) (continuous_subtype_val.continuousAt hN)).mono
      fun x hx => ⟨x.property, hx⟩
  · filter_upwards [neighborhood] with y hy
    exact ⟨hy, tendsto_subtype_rng.mp (attract ⟨y, hy⟩)⟩

end TST.DissipativeStability
