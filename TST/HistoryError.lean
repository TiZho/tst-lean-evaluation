module

public import TST.StockAccounting
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section
namespace TST.HistoryError

open Set MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem increasing {d L ε : ℝ} (hd : 0 ≤ d) (hl : 0 ≤ L) (he : 0 ≤ ε) :
    Monotone (gronwallBound d L ε) := by
  intro x y h
  by_cases z : L = 0
  · subst L
    rw [gronwallBound_K0]
    dsimp
    gcongr
  · rw [gronwallBound_of_K_ne_0 z]
    dsimp
    gcongr

private theorem shift (d L ε c t : ℝ) :
    gronwallBound (d+c) L ε t = gronwallBound d L ε t + c * Real.exp (L*t) := by
  by_cases z : L = 0
  · simp [z, gronwallBound_K0]; ring
  · rw [gronwallBound_of_K_ne_0 z, gronwallBound_of_K_ne_0 z]
    ring

/-- Comparaison intégrale avec un gain sur tout le passé. Une barrière
majorante qui touche la norme de l'erreur ne peut partir strictement au-dessus. -/
theorem comparison (e w : ℝ → E) (d L ε T : ℝ) (hl : 0 ≤ L) (he : 0 ≤ ε)
    (init : ‖e 0‖ ≤ d) (cont : ContinuousOn e (Icc 0 T))
    (balance : ∀ t ∈ Icc 0 T, e t = e 0 + ∫ s in 0..t, w s)
    (gain : ∀ᵐ s ∂volume, s ∈ Ioc 0 T → ∀ B : ℝ,
      (∀ u ∈ Icc 0 s, ‖e u‖ ≤ B) → ‖w s‖ ≤ L*B + ε) :
    ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t, ‖e s‖ ≤ gronwallBound d L ε t := by
  intro t ht s hs
  have hd := (norm_nonneg _).trans init
  have cg (a : ℝ) : Continuous (gronwallBound a L ε) :=
    continuous_iff_continuousAt.mpr fun u => (hasDerivAt_gronwallBound a L ε u).continuousAt
  let f := fun u => (‖e u‖ - gronwallBound d L ε u) / Real.exp (L*u)
  have cf : ContinuousOn f (Icc 0 T) :=
    (cont.norm.sub (cg d).continuousOn).div (by fun_prop) (fun _ _ => Real.exp_ne_zero _)
  obtain ⟨p, hp, best⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩ cf
  let c := f p
  have upper (u) (hu : u ∈ Icc 0 T) : ‖e u‖ ≤ gronwallBound (d+c) L ε u := by
    have h : f u ≤ c := best hu
    rw [shift]
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ (Real.exp_pos _)).mp h)
  have touch : ‖e p‖ = gronwallBound (d+c) L ε p := by
    rw [shift]
    simp [c, f]
  have nonpos : c ≤ 0 := by
    by_contra! hc
    let G := gronwallBound (d+c) L ε
    have mono : Monotone G := increasing (add_nonneg hd hc.le) hl he
    have ci : Continuous (fun u => L * G u + ε) :=
      (continuous_const.mul (cg _)).add continuous_const
    have b : ‖∫ u in 0..p, w u‖ ≤ ∫ u in 0..p, L * G u + ε := by
      apply intervalIntegral.norm_integral_le_of_norm_le hp.1 _ (ci.intervalIntegrable _ _)
      filter_upwards [gain] with u gu hu
      exact gu ⟨hu.1, hu.2.trans hp.2⟩ _ fun v hv =>
        (upper v ⟨hv.1, hv.2.trans (hu.2.trans hp.2)⟩).trans (mono hv.2)
    unfold G at b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => hasDerivAt_gronwallBound (d+c) L ε u) (ci.intervalIntegrable _ _),
      gronwallBound_x0] at b
    have tri := norm_add_le (e 0) (∫ u in 0..p, w u)
    rw [← balance p hp, touch] at tri
    linarith
  have h := upper s ⟨hs.1, hs.2.trans ht.2⟩
  rw [shift] at h
  exact (h.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg nonpos (Real.exp_pos _).le))).trans (increasing hd hl he hs.2)

/-- 19.3. Équation de différence après annulation de la commande commune.
Le résidu r est évalué sur l'histoire exacte. -/
theorem volterra (A : E →L[ℝ] E) (K : ℝ → E →L[ℝ] E) (e r : ℝ → E)
    (h d ε T : ℝ) (hh : 0 ≤ h) (he : 0 ≤ ε) (init : ‖e 0‖ ≤ d)
    (ik : IntervalIntegrable (fun s => ‖K s‖) volume 0 h)
    (cont : ContinuousOn e (Icc 0 T))
    (err : ∀ᵐ s ∂volume, s ∈ Ioc 0 T → ‖r s‖ ≤ ε)
    (balance : ∀ t ∈ Icc 0 T, e t = e 0 + ∫ s in 0..t,
      A (e s) + (∫ u in 0..min s h, K u (e (s-u))) + r s) :
    ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 t,
      ‖e s‖ ≤ gronwallBound d (‖A‖ + ∫ u in 0..h, ‖K u‖) ε t := by
  apply comparison _ _ _ _ _ _ (add_nonneg (norm_nonneg _)
    (intervalIntegral.integral_nonneg hh (fun _ _ => norm_nonneg _))) he init cont balance
  filter_upwards [err] with s rs hs B past
  have now := past s ⟨hs.1.le, le_rfl⟩
  have bp := (norm_nonneg _).trans now
  have lo := le_min hs.1.le hh
  have hi := min_le_right s h
  have small : IntervalIntegrable (fun u => ‖K u‖) volume 0 (min s h) :=
    ik.mono_set (by rw [uIcc_of_le lo, uIcc_of_le hh]; exact Icc_subset_Icc_right hi)
  have mem : ‖∫ u in 0..min s h, K u (e (s-u))‖ ≤ (∫ u in 0..h, ‖K u‖) * B := by
    calc
      _ ≤ ∫ u in 0..min s h, ‖K u‖ * B := by
        apply intervalIntegral.norm_integral_le_of_norm_le lo _ (small.mul_const B)
        exact Filter.Eventually.of_forall fun u hu => ((K u).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (past _ ⟨sub_nonneg.mpr (hu.2.trans (min_le_left _ _)),
            sub_le_self _ hu.1.le⟩) (norm_nonneg _))
      _ ≤ _ := by
        rw [intervalIntegral.integral_mul_const]
        exact mul_le_mul_of_nonneg_right (intervalIntegral.integral_mono_interval le_rfl lo hi
          (Filter.Eventually.of_forall fun _ => norm_nonneg _) ik) bp
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left now (norm_nonneg _))) mem)) (rs hs))

end TST.HistoryError
