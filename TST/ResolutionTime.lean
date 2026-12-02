module

public import TST.ContractionError
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
namespace TST.ResolutionTime
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {V : ℝ → ℝ} {t a p : ℝ}

theorem integrated (ht : 0 ≤ t) (ac : AbsolutelyContinuousOnInterval V 0 t)
    (rate : ∀ᵐ s, s ∈ Icc 0 t → deriv V s ≤ a) : V t - V 0 ≤ a*t := by
  have h := intervalIntegral.integral_mono_ae_restrict ht ac.intervalIntegrable_deriv
    (intervalIntegrable_const : IntervalIntegrable (fun _ => a) volume 0 t)
    ((ae_restrict_iff' measurableSet_Icc).mpr rate)
  simpa [ac.integral_deriv_eq_sub, mul_comm] using h

/-- 7.8. Comparaison sur les segments précédant l'atteinte. -/
theorem power (ht : 0 ≤ t) (ac : AbsolutelyContinuousOnInterval V 0 t)
    (pos : ∀ s ∈ Icc 0 t, 0 < V s) (ne : p ≠ 1)
    (rate : ∀ᵐ s, s ∈ Icc 0 t → deriv V s ≤ -a * V s ^ p) :
    (V t ^ (1-p) - V 0 ^ (1-p)) / (1-p) ≤ -a*t := by
  have nz : 1-p ≠ 0 := sub_ne_zero.mpr ne.symm
  let f := fun x : ℝ => x^(1-p) / (1-p)
  let S := V '' uIcc 0 t
  have compact : IsCompact S := isCompact_uIcc.image_of_continuousOn ac.continuousOn
  have cv : Convex ℝ S := (isPreconnected_uIcc.image V ac.continuousOn).convex
  have smooth : ContDiffOn ℝ 1 f S := by
    apply ContDiffOn.div_const
    apply contDiffOn_id.rpow_const_of_ne
    rintro _ ⟨s,hs,rfl⟩
    exact (pos s (by simpa [uIcc_of_le ht] using hs)).ne'
  obtain ⟨K,hK⟩ := smooth.exists_lipschitzOnWith (by decide) cv compact
  have hc := hK.comp_absolutelyContinuousOnInterval (mapsTo_image V _) ac
  rw [sub_div]
  apply integrated ht hc
  filter_upwards [rate, ac.ae_differentiableAt] with s hs ds mem
  have ps := pos s mem
  have dv := (ds (by simpa [uIcc_of_le ht] using mem)).hasDerivAt
  have d := ((dv.rpow_const (p := 1-p) (Or.inl ps.ne')).div_const (1-p)).deriv
  change deriv (fun x => V x^(1-p)/(1-p)) s ≤ _
  rw [d, show 1-p-1 = -p by ring, Real.rpow_neg ps.le]
  have pp := Real.rpow_pos_of_pos ps p
  rw [show deriv V s * (1-p) * (V s ^ p)⁻¹ / (1-p) = deriv V s / V s ^ p by field_simp]
  exact (div_le_iff₀ pp).mpr (hs mem)

theorem finite_hit (ha : 0 < a) (hp : p < 1) (init : 0 ≤ V 0)
    (T : ℝ) (time : T = V 0 ^ (1-p) / (a*(1-p)))
    (nn : ∀ s ∈ Icc 0 T, 0 ≤ V s)
    (before : (∀ s ∈ Icc 0 T, 0 < V s) → AbsolutelyContinuousOnInterval V 0 T ∧
      ∀ᵐ s, s ∈ Icc 0 T → deriv V s ≤ -a * V s ^ p) :
    ∃ s ∈ Icc 0 T, V s = 0 := by
  have pp := sub_pos.mpr hp
  have ht : 0 ≤ T := by rw [time]; positivity
  by_contra! bad
  have pos := fun s hs => lt_of_le_of_ne (nn s hs) (Ne.symm (bad s hs))
  obtain ⟨ac,rate⟩ := before pos
  have h := (div_le_iff₀ pp).mp (power ht ac pos hp.ne rate)
  have eq := (eq_div_iff (mul_pos ha pp).ne').mp time
  linarith [Real.rpow_pos_of_pos (pos T ⟨ht,le_rfl⟩) (1-p)]

theorem algebraic (ht : 0 ≤ t) (ha : 0 < a) (hp : 1 < p) (init : 0 < V 0)
    (before : V t ≠ 0 → (∀ s ∈ Icc 0 t, 0 < V s) ∧ AbsolutelyContinuousOnInterval V 0 t ∧
      ∀ᵐ s, s ∈ Icc 0 t → deriv V s ≤ -a * V s ^ p) :
    V t ≤ (V 0 ^ (1-p) + a*(p-1)*t)^((1-p)⁻¹) := by
  have base : 0 < V 0 ^ (1-p) + a*(p-1)*t := by positivity
  by_cases zero : V t = 0
  · rw [zero]; positivity
  obtain ⟨pos,ac,rate⟩ := before zero
  apply (Real.le_rpow_inv_iff_of_neg (pos t ⟨ht,le_rfl⟩) base (sub_neg.mpr hp)).mpr
  have h := (div_le_iff_of_neg (sub_neg.mpr hp)).mp (power ht ac pos hp.ne' rate)
  linarith

theorem exponential (ht : 0 ≤ t) (ac : AbsolutelyContinuousOnInterval V 0 t)
    (rate : ∀ᵐ s, s ∈ Icc 0 t → deriv V s ≤ -a * V s) :
    V t ≤ V 0 * Real.exp (-a*t) := by
  let f := fun s : ℝ => Real.exp (a*s)
  have smooth : ContDiffOn ℝ 1 f (uIcc 0 t) := by unfold f; fun_prop
  have h := integrated (a := 0) ht (ac.mul smooth.absolutelyContinuousOnInterval) (by
    filter_upwards [rate, ac.ae_differentiableAt] with s hs ds mem
    have d := ((ds (by simpa [uIcc_of_le ht] using mem)).hasDerivAt.mul
      (((hasDerivAt_id s).const_mul a).exp)).deriv
    change deriv (V * f) s ≤ 0
    unfold f
    simp only [id_eq, mul_one] at d
    rw [d]
    linarith [mul_le_mul_of_nonneg_right (hs mem) (Real.exp_pos (a*s)).le])
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simpa [f] using h

/-- 9.5. Les bornes de vitesse ne sont requises que jusqu'au premier zéro. -/
theorem first_zero (m : ℝ → ℝ) (l u : ℝ) (h0 : 0 < m 0) (hl : 0 < l) (hu : 0 < u)
    (cont : ContinuousOn m (Icc 0 (m 0 / l)))
    (before : ∀ t ∈ Icc 0 (m 0 / l), (∀ s ∈ Ico 0 t, m s ≠ 0) →
      AbsolutelyContinuousOnInterval m 0 t ∧
      ∀ᵐ s, s ∈ Icc 0 t → -u ≤ deriv m s ∧ deriv m s ≤ -l) :
    ∃ t ∈ Icc (m 0 / u) (m 0 / l), m t = 0 ∧ ∀ s ∈ Ico 0 t, m s ≠ 0 := by
  let T := m 0 / l
  have ht : 0 ≤ T := (div_pos h0 hl).le
  let Z := Icc 0 T ∩ m ⁻¹' {0}
  have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have ne : Z.Nonempty := by
    by_contra empty
    obtain ⟨ac,rate⟩ := before T ⟨ht,le_rfl⟩ (fun s hs eq => empty ⟨s,Ico_subset_Icc_self hs,eq⟩)
    have h := integrated ht ac (rate.mono fun _ h hs => (h hs).2)
    have eq : T*l = m 0 := div_mul_cancel₀ _ hl.ne'
    obtain ⟨s,hs,zero⟩ := intermediate_value_Icc' ht cont (show 0 ∈ Icc (m T) (m 0) by
      constructor <;> linarith)
    exact empty ⟨s,hs,zero⟩
  obtain ⟨s,⟨hs,zero⟩,least⟩ := compact.exists_isLeast ne
  change m s = 0 at zero
  have early : ∀ v ∈ Ico 0 s, m v ≠ 0 := fun v hv eq =>
    not_le.mpr hv.2 (least ⟨⟨hv.1,hv.2.le.trans hs.2⟩,eq⟩)
  obtain ⟨ac,rate⟩ := before s hs early
  have lower := intervalIntegral.integral_mono_ae_restrict hs.1
    (intervalIntegrable_const : IntervalIntegrable (fun _ => -u) volume 0 s)
    ac.intervalIntegrable_deriv
    ((ae_restrict_iff' measurableSet_Icc).mpr (rate.mono fun _ h hv => (h hv).1))
  simp [ac.integral_deriv_eq_sub, zero] at lower
  exact ⟨s,⟨(div_le_iff₀ hu).mpr (by linarith),hs.2⟩,zero,early⟩

/-- 10.3. La trajectoire de la politique est sûre et la cible est absorbante. -/
theorem safe_hit {X : Type*} (x : ℝ → X) (C O : Set X) (ha : 0 < a) (hp : p < 1)
    (init : 0 ≤ V 0) (T : ℝ) (time : T = V 0 ^ (1-p) / (a*(1-p)))
    (safe : ∀ s ∈ Icc 0 T, x s ∈ C) (nn : ∀ s ∈ Icc 0 T, 0 ≤ V s)
    (target : ∀ s ∈ Icc 0 T, V s = 0 → x s ∈ O)
    (stay : ∀ s ∈ Icc 0 T, x s ∈ O → ∀ v ∈ Icc s T, x v ∈ O)
    (before : (∀ s ∈ Icc 0 T, 0 < V s) → AbsolutelyContinuousOnInterval V 0 T ∧
      ∀ᵐ s, s ∈ Icc 0 T → deriv V s ≤ -a * V s ^ p) :
    (∀ s ∈ Icc 0 T, x s ∈ C) ∧ ∃ s ∈ Icc 0 T, ∀ v ∈ Icc s T, x v ∈ O := by
  obtain ⟨s,hs,z⟩ := finite_hit ha hp init T time nn before
  exact ⟨safe,s,hs,stay s hs (target s hs z)⟩

/-- 9.6. Chaque segment est paramétré par le temps depuis son début. -/
inductive Evolution (a μ V₀ : ℝ) : ℝ → ℕ → ℝ → Prop
  | start : Evolution a μ V₀ 0 0 V₀
  | flow {t n} (f : ℝ → ℝ) (s : ℝ) : Evolution a μ V₀ t n (f 0) → 0 ≤ s →
      AbsolutelyContinuousOnInterval f 0 s → (∀ᵐ u, u ∈ Icc 0 s → deriv f u ≤ -a*f u) →
      Evolution a μ V₀ (t+s) n (f s)
  | jump {t n v w} : Evolution a μ V₀ t n v → w ≤ μ*v → Evolution a μ V₀ t (n+1) w

theorem jumps {μ v w : ℝ} {n : ℕ} (hm : 0 ≤ μ) (h : Evolution a μ v t n w) :
    w ≤ μ^n * Real.exp (-a*t) * v := by
  induction h with
  | start => simp
  | flow f s _ hs ac rate ih =>
    refine ((exponential hs ac rate).trans
      (mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_add, Real.exp_add]
    ring
  | jump _ bound ih =>
    refine (bound.trans (mul_le_mul_of_nonneg_left ih hm)).trans_eq ?_
    rw [pow_succ]
    ring

theorem dwell {μ v w τ N : ℝ} {n : ℕ} (hm : 1 ≤ μ) (hv : 0 ≤ v) (ha : 0 < a)
    (delay : Real.log μ / a < τ) (count : (n : ℝ) ≤ N + t/τ)
    (h : Evolution a μ v t n w) :
    0 < a - Real.log μ/τ ∧ w ≤ μ^N * Real.exp (-(a-Real.log μ/τ)*t) * v := by
  have mp := zero_lt_one.trans_le hm
  have tp := (div_nonneg (Real.log_nonneg hm) ha.le).trans_lt delay
  refine ⟨sub_pos.mpr ((div_lt_iff₀ tp).mpr (by linarith [(div_lt_iff₀ ha).mp delay])),
    (jumps mp.le h).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ hv
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos mp, Real.rpow_def_of_pos mp,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have bound := mul_le_mul_of_nonneg_left count (Real.log_nonneg hm)
  simp only [div_eq_mul_inv] at bound ⊢
  linarith

end TST.ResolutionTime
