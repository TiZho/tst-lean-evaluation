module

public import TST.StockAccounting
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace TST.NetworkFlows

open Finset Set

/-- 4.2. Le débit stationnaire commun est borné par le goulot de la chaîne. -/
theorem series_bound {ι : Type*} [Fintype ι] [Nonempty ι] {f : ℝ} (c : ι → ℝ)
    (bounds : ∀ i, f ≤ c i) : f ≤ univ.inf' univ_nonempty c :=
  le_inf' _ _ fun i _ => bounds i

theorem parallel_bound {ι : Type*} [Fintype ι] (f c : ι → ℝ)
    (bounds : ∀ i, f i ≤ c i) : ∑ i, f i ≤ ∑ i, c i :=
  sum_le_sum fun i _ => bounds i

theorem parallel_attainable {ι : Type*} [Fintype ι] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    IsGreatest {q | ∃ f : ι → ℝ, (∀ i, f i ∈ Icc 0 (c i)) ∧ q = ∑ i, f i} (∑ i, c i) :=
  ⟨⟨c, fun i => ⟨hc i, le_rfl⟩, rfl⟩, by rintro q ⟨f, hf, rfl⟩; exact parallel_bound f c fun i => (hf i).2⟩

/-- Bilan sortant d'un sommet pour un multigraphe orienté. -/
def netOut {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V)
    (f : E → ℝ) (i : V) : ℝ :=
  ∑ e, ((if src e = i then f e else 0) - (if dst e = i then f e else 0))

def crosses {V E : Type*} [Fintype E] [DecidableEq V] (U : Finset V)
    (src dst : E → V) (f : E → ℝ) : ℝ :=
  ∑ e, if src e ∈ U ∧ dst e ∉ U then f e else 0

/-- 4.3. La conservation aux sommets donne l'identité de coupe. -/
theorem cut_identity {V E : Type*} [Fintype E] [DecidableEq V] (U : Finset V)
    (src dst : E → V) (f : E → ℝ) :
    ∑ i ∈ U, netOut src dst f i = crosses U src dst f - crosses U dst src f := by
  unfold netOut crosses
  rw [sum_comm, ← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  rw [sum_sub_distrib]
  by_cases hs : src e ∈ U <;> by_cases hd : dst e ∈ U <;> simp [hs, hd]

theorem stationary_cut {V E : Type*} [Fintype E] [DecidableEq V] (U : Finset V)
    (src dst : E → V) (f c : E → ℝ) (supply : V → ℝ)
    (stationary : ∀ i ∈ U, supply i = netOut src dst f i)
    (bounds : ∀ e, f e ∈ Icc 0 (c e)) :
    (∑ i ∈ U, supply i) = crosses U src dst f - crosses U dst src f ∧
    (∑ i ∈ U, supply i) ≤ crosses U src dst c := by
  rw [sum_congr rfl stationary, cut_identity]
  refine ⟨rfl, (sub_le_self _ ?_).trans ?_⟩
  · exact sum_nonneg fun e _ => by split <;> simp [*, (bounds e).1]
  · apply sum_le_sum
    intro e _
    split <;> simp [*, (bounds e).2]

/-- En régime dynamique, la coupe contribue au débit du stock régional. -/
theorem regional_balance {V E : Type*} [Fintype E] [DecidableEq V] (U : Finset V)
    (src dst : E → V) (flow : E → ℝ) (net : V → ℝ) (s : V → ℝ → ℝ) (t : ℝ)
    (nodal : ∀ i ∈ U, HasDerivAt (s i) (net i - netOut src dst flow i) t) :
    HasDerivAt (fun r => ∑ i ∈ U, s i r)
      ((∑ i ∈ U, net i) + crosses U dst src flow - crosses U src dst flow) t := by
  have d := HasDerivAt.fun_sum nodal
  rw [sum_sub_distrib, cut_identity] at d
  exact d.congr_deriv (by ring)

noncomputable def deadline {ι : Type*} [Fintype ι] (s : ι → ℝ → ℝ) (C : ι → ℝ) (δ : ℝ) :=
  (∑ i, (C i - s i 0)) / δ

def BelowThrough {ι : Type*} (s : ι → ℝ → ℝ) (C : ι → ℝ) (t : ℝ) :=
  ∀ r ∈ Icc 0 t, ∀ i, s i r < C i

/-- 5.4. Tant que tous les stocks sont sous le seuil, les débits nets
assurent une croissance d'au moins δ. Un changement de régime sort de ces hypothèses. -/
theorem saturation_deadline {ι : Type*} [Fintype ι] [Nonempty ι]
    (s : ι → ℝ → ℝ) (C : ι → ℝ) (inflow outflow capacity : ℝ → ℝ) {δ : ℝ}
    (hδ : 0 < δ) (initial : ∀ i, s i 0 ≤ C i)
    (cont : ∀ i, ContinuousOn (s i) (Icc 0 (deadline s C δ)))
    (rate : ∀ t ∈ Ioo 0 (deadline s C δ), BelowThrough s C t →
      HasDerivAt (fun r => ∑ i, s i r) (inflow t - outflow t) t)
    (cap : ∀ t ∈ Ioo 0 (deadline s C δ), BelowThrough s C t → outflow t ≤ capacity t)
    (over : ∀ t ∈ Ioo 0 (deadline s C δ), BelowThrough s C t → δ ≤ inflow t - capacity t) :
    ∃ t ∈ Icc 0 ((∑ i, (C i - s i 0)) / δ), ∃ i, s i t = C i := by
  classical
  let T := (∑ i, (C i - s i 0)) / δ
  have hT : 0 ≤ T := div_nonneg (sum_nonneg fun i _ => sub_nonneg.mpr (initial i)) hδ.le
  by_contra! none
  have safe (t : ℝ) (ht : t ∈ Icc 0 T) (i : ι) : s i t < C i := by
    by_contra! crossed
    obtain ⟨r, hr, hit⟩ := intermediate_value_Icc ht.1 ((cont i).mono (Icc_subset_Icc_right ht.2))
      (show C i ∈ Icc (s i 0) (s i t) from ⟨initial i, crossed⟩)
    exact none r ⟨hr.1, hr.2.trans ht.2⟩ i hit
  have below t (ht : t ∈ Ioo 0 T) : BelowThrough s C t :=
    fun r hr => safe r ⟨hr.1, hr.2.trans ht.2.le⟩
  have deriv t (ht : t ∈ Ioo 0 T) := rate t ht (below t ht)
  have increase := (convex_Icc (0:ℝ) T).mul_sub_le_image_sub_of_le_deriv
    (f := fun t => ∑ i, s i t) (continuousOn_finsetSum _ fun i _ => cont i)
    (fun t ht => (deriv t (by simpa using ht)).differentiableAt.differentiableWithinAt)
    (C := δ) (fun t ht => by
      have inside : t ∈ Ioo 0 T := by simpa using ht
      rw [(deriv t inside).deriv]
      linarith [cap t inside (below t inside), over t inside (below t inside)])
    0 ⟨le_rfl, hT⟩ T ⟨hT, le_rfl⟩ hT
  have strict := sum_lt_sum_of_nonempty (s := (univ : Finset ι)) univ_nonempty
    (fun i _ => safe T ⟨hT, le_rfl⟩ i)
  have reserve : δ * T = (∑ i, C i) - ∑ i, s i 0 := by
    dsimp [T]; rw [sum_sub_distrib]; field_simp
  linarith

/-- 5.10. Le domaine réalisable est tout l'intervalle, extrémités comprises. -/
theorem shared_budget (c₀ c₁ c₂ q : ℝ) (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) :
    (∃ f₁ ∈ Icc 0 c₁, ∃ f₂ ∈ Icc 0 c₂, f₁ + f₂ = q ∧ f₁ + f₂ ≤ c₀) ↔
    q ∈ Icc 0 (min (c₁ + c₂) c₀) := by
  constructor
  · rintro ⟨a, ha, b, hb, rfl, total⟩
    exact ⟨add_nonneg ha.1 hb.1, le_min (add_le_add ha.2 hb.2) total⟩
  · rintro ⟨hq, hq'⟩
    obtain ⟨localCap, shared⟩ := le_min_iff.mp hq'
    refine ⟨min q c₁, ⟨le_min hq h₁, min_le_right ..⟩, q - min q c₁,
      ⟨sub_nonneg.mpr (min_le_left ..), ?_⟩, by ring, by linarith⟩
    rcases le_total q c₁ with h | h <;> simp [*, add_comm]

end TST.NetworkFlows
