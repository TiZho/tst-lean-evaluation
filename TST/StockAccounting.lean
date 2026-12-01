module

public import TST.Balance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace TST.StockAccounting

open Filter Set MeasureTheory
open scoped Topology
open Balance

/-- 2.2. Le registre est le débit net du canal, après transferts, conversions,
apports et sorties. Le potentiel possède sa propre différentielle. -/
theorem compatibility {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {z : ℝ → E} {η : E → F} {H : E → ℝ}
    {t : ℝ} {velocity : E} {Dη : E →L[ℝ] F} {DH : E →L[ℝ] ℝ}
    (motion : HasDerivAt z velocity t) (stock : HasFDerivAt η Dη (z t))
    (potential : HasFDerivAt H DH (z t)) (register : F) :
    (HasDerivAt (η ∘ z) register t ↔ Dη velocity = register) ∧
    HasDerivAt (H ∘ z) (DH velocity) t := by
  have d := stock.comp_hasDerivAt t motion
  exact ⟨⟨fun h => d.unique h, fun h => h ▸ d⟩, potential.comp_hasDerivAt t motion⟩

theorem integrated_stock {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {stock account : ℝ → F} {rate : ℝ → F} {a b : ℝ} (initial : stock a = account a)
    (hs : ∀ t ∈ uIcc a b, HasDerivAt stock (rate t) t)
    (ha : ∀ t ∈ uIcc a b, HasDerivAt account (rate t) t)
    (integrable : IntervalIntegrable rate volume a b) : stock b = account b := by
  have eq := (intervalIntegral.integral_eq_sub_of_hasDerivAt hs integrable).symm.trans
    (intervalIntegral.integral_eq_sub_of_hasDerivAt ha integrable)
  rwa [initial, sub_left_inj] at eq

/-- 2.5. Changement commun d'unité et conservation des trois statuts du ratio. -/
def scale (w : Window) (a : ℝ) (ha : 0 < a) : Window where
  input := a * w.input
  resolved := a * w.resolved
  delta := a * w.delta
  input_nonneg := mul_nonneg ha.le w.input_nonneg
  resolved_nonneg := mul_nonneg ha.le w.resolved_nonneg
  balance := by rw [w.balance, mul_sub]

theorem unit_invariance (w : Window) {a : ℝ} (ha : 0 < a) (s C : ℝ) :
    (scale w a ha).ratio = w.ratio ∧ (a * s) / (a * C) = s / C := by
  have cancel (x y : ℝ) : (a * x) / (a * y) = x / y := mul_div_mul_left _ _ ha.ne'
  simp [scale, Window.ratio, ha, ha.ne', cancel, mul_pos_iff_of_pos_left]

def transit (w : Window) (c : ℝ) (hc : 0 ≤ c) : Window where
  input := w.input + c
  resolved := w.resolved + c
  delta := w.delta
  input_nonneg := add_nonneg w.input_nonneg hc
  resolved_nonneg := add_nonneg w.resolved_nonneg hc
  balance := by rw [w.balance]; ring

theorem transit_ratio (w : Window) {c : ℝ} (hc : 0 ≤ c) (h : 0 < w.resolved + c) :
    (transit w c hc).delta = w.delta ∧
    (transit w c hc).ratio = .finite ((w.input + c) / (w.resolved + c)) ∧
    (w.input + c) / (w.resolved + c) - 1 = w.delta / (w.resolved + c) := by
  refine ⟨rfl, finite_ratio _ h, ?_⟩
  rw [w.balance]
  field_simp [h.ne']
  ring

theorem transit_limit (w : Window) :
    Tendsto (fun c : ℝ => (w.input + c) / (w.resolved + c)) atTop (𝓝 1) := by
  have den : Tendsto (fun c : ℝ => w.resolved + c) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have vanishes : Tendsto (fun c : ℝ => w.delta / (w.resolved + c)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop den
  have limit := tendsto_const_nhds (x := (1:ℝ)) |>.add vanishes
  apply (show Tendsto (fun c : ℝ => 1 + w.delta / (w.resolved + c)) atTop (𝓝 1) by simpa using limit).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with c hc
  have eq := (transit_ratio w hc.le (add_pos_of_nonneg_of_pos w.resolved_nonneg hc)).2.2
  linarith

/-- 2.7. Chaque arête conserve le débit du même canal entre sa source et sa cible. -/
theorem internal_cancellation {V A F : Type*} [Fintype V] [Fintype A] [DecidableEq V]
    [AddCommGroup F] (source target : A → V) (flow : A → F) :
    (∑ v, ∑ e, ((if target e = v then flow e else 0) -
      (if source e = v then flow e else 0))) = 0 := by
  rw [Finset.sum_comm]
  simp [Finset.sum_sub_distrib]

theorem conversion_cancellation {V A : Type*} [Fintype V] [Fintype A]
    (weight : V → ℝ) (N : V → A → ℝ) (rate : A → ℝ)
    (conserved : ∀ e, ∑ v, weight v * N v e = 0) :
    ∑ v, weight v * (∑ e, N v e * rate e) = 0 := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, conserved, zero_mul, Finset.sum_const_zero]

/-- 2.9. Le dénominateur est la capacité du stock mesuré. -/
theorem capacity_bridge (w : Window) {s₀ s₁ C : ℝ} (_hC : 0 < C) (h : 0 < w.resolved)
    (net : s₁ - s₀ = w.delta) :
    s₁ / C - s₀ / C = (w.input / w.resolved - 1) * (w.resolved / C) := by
  rw [← sub_div, net, accumulation w h, mul_div_assoc]

theorem varying_capacity (s₀ s₁ : ℝ) {C₀ C₁ : ℝ} (h₀ : 0 < C₀) (h₁ : 0 < C₁) :
    s₁ / C₁ - s₀ / C₀ = ((s₁ - s₀) - (s₀ / C₀) * (C₁ - C₀)) / C₁ := by
  field_simp [h₀.ne', h₁.ne']
  ring

/-- 2.11. La positivité sur le cône est exactement la condition du cône dual. -/
theorem scalarization {E : Type*} [AddCommGroup E] [Module ℝ E] (K : Set E)
    (w : E →ₗ[ℝ] ℝ) (dual : ∀ x ∈ K, 0 ≤ w x) {a b : E} (ordered : b - a ∈ K) :
    w a ≤ w b := by simpa using dual _ ordered

theorem scalarization_loses_order :
    let w := fun p : ℝ × ℝ => p.1 + p.2
    w (1,-1) = w (0,0) ∧ ¬ ((0:ℝ) ≤ 1 ∧ (0:ℝ) ≤ -1) := by norm_num

theorem full_queue :
    (95 - 90 - 5 : ℝ) = 0 ∧ (95 / 95 : ℝ) = 1 ∧ (1 : ℝ) < 95 / 90 ∧ (90 / 95 : ℝ) = 18 / 19 := by norm_num

end TST.StockAccounting
