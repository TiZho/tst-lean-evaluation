module
public import TST.LangevinCutoff
public import TST.LangevinCompensation

@[expose] public section
noncomputable section
namespace TST.Langevin
open GaussianModel Finset
open scoped BoundedContinuousFunction NNReal
variable {d : ℕ}

private theorem dsum {n : ℕ} (f : Fin n → Space d → ℝ)
    (df : ∀ k, Differentiable ℝ (f k)) (i : Fin d) :
    partialD i (fun x => ∑ k, f k x) = fun x => ∑ k, partialD i (f k) x := by
  funext x
  simp [partialD, fderiv_fun_sum (u := univ) (fun k _ => df k x)]

private theorem dscale (c : ℝ) {f : Space d → ℝ} (df : Differentiable ℝ f) (i : Fin d) :
    partialD i (fun x => c * f x) = fun x => c * partialD i f x := by
  funext x
  exact congrArg (fun F : Space d →L[ℝ] ℝ => F (coord i)) ((df x).hasFDerivAt.const_mul c).fderiv

private theorem generator_sum (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ)
    {n : ℕ} (f : Fin n → Space d → ℝ) (hf : ∀ k, ContDiff ℝ 2 (f k)) (c : ℝ) (x : Space d) :
    langevinGenerator J R H (fun y => c * ∑ k, f k y) x =
      c * ∑ k, langevinGenerator J R H (f k) x := by
  have df k := (hf k).differentiable (by norm_num)
  have pd (i : Fin d) (k) : Differentiable ℝ (partialD i (f k)) :=
    (((hf k).fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      one_ne_zero).clm_apply (differentiable_const _)
  have ds := Differentiable.fun_sum (u := univ) (fun k _ => df k)
  simp only [langevinGenerator, dscale c ds, dsum f df,
    dscale c (Differentiable.fun_sum (u := univ) (fun k _ => pd _ k)), dsum _ (pd _)]
  rw [sum_comm (f := fun k i => ∑ j, _)]
  simp_rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin d)))]
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

private theorem compact_sum {n : ℕ} (f : Fin n → Space d → ℝ) (hf : ∀ k, HasCompactSupport (f k))
    (s : Finset (Fin n)) : HasCompactSupport (fun x => ∑ k ∈ s, f k x) := by
  induction s using Finset.induction_on with
  | empty => simp [HasCompactSupport, tsupport, Function.support]
  | insert k s hk ih =>
    simp only [sum_insert hk]
    exact (hf k).add ih

/-- Average a finite family of backward tests with the same horizon. -/
def meanBackwardTest {T : ℝ} {n : ℕ} (w : Fin n → BackwardTest d T) : BackwardTest d T where
  value t := (n : ℝ)⁻¹ • ∑ k, (w k).value t
  velocity t := (n : ℝ)⁻¹ • ∑ k, (w k).velocity t
  smooth t ht := by
    change ContDiff ℝ 2 (fun x => (n : ℝ)⁻¹ * (∑ k, (w k).value t) x)
    simp only [_root_.sum_apply]
    exact contDiff_const.mul (ContDiff.sum fun k _ => (w k).smooth t ht)
  compact t ht := by
    change HasCompactSupport (fun x => (n : ℝ)⁻¹ * (∑ k, (w k).value t) x)
    simp only [_root_.sum_apply]
    exact (compact_sum _ (fun k => (w k).compact t ht) univ).mul_left
  velocity_compact t ht := by
    change HasCompactSupport (fun x => (n : ℝ)⁻¹ * (∑ k, (w k).velocity t) x)
    simp only [_root_.sum_apply]
    exact (compact_sum _ (fun k => (w k).velocity_compact t ht) univ).mul_left
  timeDeriv t ht := (HasDerivWithinAt.fun_sum (u := univ) (fun k _ => (w k).timeDeriv t ht)).const_smul (n : ℝ)⁻¹

theorem meanBackwardTest_residual {T : ℝ} {n : ℕ} (w : Fin n → BackwardTest d T)
    (J R : Matrix (Fin d) (Fin d) ℝ) (H : Space d → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : Space d) :
    (meanBackwardTest w).residual (langevinGenerator J R H) t x =
      (n : ℝ)⁻¹ * ∑ k, (w k).residual (langevinGenerator J R H) t x := by
  unfold BackwardTest.residual meanBackwardTest
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, _root_.sum_apply]
  have e : (⇑(∑ k, (w k).value t) : Space d → ℝ) = fun y => ∑ k, (w k).value t y :=
    funext fun _ => sum_apply ..
  rw [e]
  change _ + langevinGenerator J R H (fun y => (n : ℝ)⁻¹ * ∑ k, (w k).value t y) x = _
  rw [generator_sum J R H (fun k => (w k).value t) (fun k => (w k).smooth t ht)]
  rw [sum_add_distrib, mul_add]

private theorem abs_double_sum {f C : Fin d → Fin d → ℝ} (h : ∀ i j, |f i j| ≤ C i j) :
    |∑ i, ∑ j, f i j| ≤ ∑ i, ∑ j, C i j :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h i j))

/-- Uniform one-annulus bound for the cutoff error, even with linear drift growth. -/
theorem annular_error_bounded (J R : Matrix (Fin d) (Fin d) ℝ) {H : Space d → ℝ}
    {K : ℝ≥0} (lip : LipschitzWith K (gradient H)) (M G : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (hr : 0 < r), 1 ≤ r → ∀ (f : Space d → ℝ) (x : Space d),
      ‖x‖ ≤ 2*r → |f x| ≤ M → (∀ i, |partialD i f x| ≤ G) →
      let χ := spatialCutoff (d := d) r hr
      |f x * langevinGenerator J R H χ x + ∑ i, ∑ j, R i j *
        (partialD j χ x * partialD i f x + partialD j f x * partialD i χ x)| ≤ C := by
  choose A B bounds using (spatialCutoff_derivative_bounds (d := d))
  let D := ‖gradient H 0‖ + 2 * (K : ℝ)
  let P (i j : Fin d) := |J i j - R i j| * (D * |A i j|) + |R i j| * |B i j|
  let Q (i j : Fin d) := |R i j| * (|A j i| * |G| + |G| * |A i j|)
  refine ⟨|M| * (∑ i, ∑ j, P i j) + ∑ i, ∑ j, Q i j, by dsimp [P,Q,D]; positivity, ?_⟩
  intro r hr hr₁ f x hx hf hg χ
  have inv₁ : r⁻¹ ≤ 1 := (inv_le_one₀ hr).mpr hr₁
  have grad (j) : |partialD j H x| ≤ D * r := by
    rw [← gradient_coordinate]
    have a := (PiLp.norm_apply_le (gradient H x) j)
    have b := lip.dist_le_mul x 0
    rw [dist_zero_right, dist_eq_norm] at b
    have e := norm_le_insert' (gradient H x) (gradient H 0)
    change ‖gradient H x j‖ ≤ _
    apply a.trans
    unfold D
    nlinarith [norm_nonneg (gradient H 0), mul_le_mul_of_nonneg_left hx K.coe_nonneg,
      mul_le_mul_of_nonneg_left hr₁ (norm_nonneg (gradient H 0))]
  have first (i j) : |partialD i χ x| ≤ r⁻¹ * |A i j| :=
    ((bounds i j r hr x).1).trans (by gcongr; exact le_abs_self _)
  have simple (i j) : |partialD i χ x| ≤ |A i j| := (first i j).trans
    (mul_le_of_le_one_left (abs_nonneg _) inv₁)
  have second (i j) : |partialD j (partialD i χ) x| ≤ |B i j| := by
    apply ((bounds i j r hr x).2).trans
    calc
      _ ≤ r⁻¹ ^ 2 * |B i j| := by gcongr; exact le_abs_self _
      _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (inv_nonneg.mpr hr.le) inv₁)
  have L : |langevinGenerator J R H χ x| ≤ ∑ i, ∑ j, P i j := by
    apply abs_double_sum
    intro i j
    apply (abs_add_le ..).trans
    simp only [abs_mul, P]
    have h := mul_le_mul (grad j) (first i j) (abs_nonneg _) (by dsimp [D]; positivity)
    have can : D * r * (r⁻¹ * |A i j|) = D * |A i j| := by field_simp
    rw [can] at h
    exact add_le_add (mul_le_mul_of_nonneg_left h (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (second i j) (abs_nonneg _))
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul (hf.trans (le_abs_self _)) L (abs_nonneg _) (abs_nonneg _)
  · apply abs_double_sum
    intro i j
    unfold Q
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (abs_add_le ..).trans
    simp only [abs_mul]
    exact add_le_add (mul_le_mul (simple j i) ((hg i).trans (le_abs_self _)) (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul ((hg j).trans (le_abs_self _)) (simple i j) (abs_nonneg _) (abs_nonneg _))

private theorem separated_radii {a : ℝ} (ha : 0 < a) {k l : ℕ} (h : k < l) :
    2 * (a * 3^k) < a * 3^l := by
  have p : (3 : ℝ)^(k+1) ≤ 3^l := pow_le_pow_right₀ (by norm_num) h
  rw [pow_succ] at p
  nlinarith [mul_le_mul_of_nonneg_left p ha.le, mul_pos ha (pow_pos (by norm_num : (0:ℝ)<3) k)]

/-- A bounded global backward family with bounded first derivatives can be made
compact at arbitrarily small extra cost, without decay of the family at infinity. -/
theorem compact_backward_of_locally_differentiable_family {T : ℝ}
    (J R : Matrix (Fin d) (Fin d) ℝ) {H : Space d → ℝ} {K : ℝ≥0}
    (lip : LipschitzWith K (gradient H)) (u v : ℝ → Space d →ᵇ ℝ)
    (space : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ))
    (time : ∀ r (hr : 0 < r), ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun s => spatialCutoff r hr * u s) (spatialCutoff r hr * v t) (Set.Icc 0 T) t)
    {M G ε : ℝ} (hε : 0 ≤ ε)
    (bounded : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M)
    (grad : ∀ t ∈ Set.Icc 0 T, ∀ x i, |partialD i (u t) x| ≤ G)
    (base : ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x + langevinGenerator J R H (u t) x| ≤ ε)
    (terminal : HasCompactSupport (u T : Space d → ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ w : BackwardTest d T, (∀ x, w.value T x = u T x) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x, |w.residual (langevinGenerator J R H) t x| ≤ ε + η := by
  obtain ⟨C,hC,err⟩ := annular_error_bounded J R lip M G
  obtain ⟨a,ha,keep⟩ := spatialCutoff_preserves_terminal terminal
  obtain ⟨n,hn⟩ := exists_nat_gt (C / η)
  have hn' : 0 < (n : ℝ) := (div_nonneg hC hη.le).trans_lt hn
  let r (k : Fin n) : ℝ := max a 1 * 3^(k : ℕ)
  have r₁ (k : Fin n) : max a 1 ≤ r k := le_mul_of_one_le_right
    (le_max_of_le_right zero_le_one) (one_le_pow₀ (by norm_num))
  have pos (k : Fin n) : 0 < r k := ha.trans_le ((le_max_left ..).trans (r₁ k))
  let w (k : Fin n) := localizedBackwardTest (r k) (pos k) u v space (time _ (pos k))
  refine ⟨meanBackwardTest w, ?_, ?_⟩
  · intro x
    have e (k : Fin n) : (w k).value T x = u T x :=
      keep _ (pos k) ((le_max_left ..).trans (r₁ k)) x
    change (n : ℝ)⁻¹ * (∑ k, (w k).value T) x = _
    simp [sum_apply, e, hn'.ne']
  intro t ht x
  let L := langevinGenerator J R H
  let active (k : Fin n) := r k ≤ ‖x‖ ∧ ‖x‖ ≤ 2*r k
  classical
  have unique {k l : Fin n} (hk : active k) (hl : active l) : k = l := by
    have exclude {i j : Fin n} (hi : active i) (hj : active j) (lt : i < j) : False := by
      have sep : 2*r i < r j := separated_radii (ha.trans_le (le_max_left ..)) lt
      exact (not_lt_of_ge (hj.1.trans hi.2)) sep
    rcases lt_trichotomy k l with h|h|h
    · exact (exclude hk hl h).elim
    · exact h
    · exact (exclude hl hk h).elim
  have bonus : (∑ k, if active k then C else 0) ≤ C := by
    by_cases ex : ∃ k, active k
    · obtain ⟨k,hk⟩ := ex
      rw [sum_eq_single k]
      · simp [hk]
      · intro l _ hl
        exact ite_eq_right (fun h => hl (unique h hk))
      · simp
    · simpa [not_exists.mp ex] using hC
  have bound (k : Fin n) : |(w k).residual L t x| ≤ ε + (if active k then C else 0) := by
    by_cases h : active k
    · rw [ite_eq_left h]
      apply localizedBackwardTest_bound (pos k) u v space (time _ (pos k)) J R H ht hε hC (fun y _ => base t ht y)
      exact fun y _ hy => err _ (pos k) ((le_max_right ..).trans (r₁ k)) _ y hy
        (bounded t ht y) (grad t ht y)
    · rw [ite_eq_right h, add_zero]
      have reg := localizedBackwardTest_regions (pos k) u v space (time _ (pos k)) J R H t x
      by_cases inside : ‖x‖ < r k
      · change |(localizedBackwardTest (r k) (pos k) u v space (time _ (pos k))).residual _ t x| ≤ ε
        rw [reg.1 inside]
        exact base t ht x
      · have out : 2*r k < ‖x‖ := lt_of_not_ge (fun hh => h ⟨le_of_not_gt inside, hh⟩)
        change |(localizedBackwardTest (r k) (pos k) u v space (time _ (pos k))).residual _ t x| ≤ ε
        rw [reg.2 out, abs_zero]
        exact hε
  rw [meanBackwardTest_residual _ J R H ht, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn'.le)]
  have total := (abs_sum_le_sum_abs (fun k => (w k).residual L t x) univ).trans
    (sum_le_sum fun k _ => bound k)
  rw [sum_add_distrib] at total
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at total
  change (n : ℝ)⁻¹ * |∑ k, (w k).residual L t x| ≤ _
  rw [inv_mul_eq_div, div_le_iff₀ hn']
  nlinarith [(div_lt_iff₀ hη).mp hn]

/-- A bounded global backward family with bounded first derivatives can be made
compact at arbitrarily small extra cost, without decay of the family at infinity. -/
theorem compact_backward_of_bounded_family {T : ℝ}
    (J R : Matrix (Fin d) (Fin d) ℝ) {H : Space d → ℝ} {K : ℝ≥0}
    (lip : LipschitzWith K (gradient H)) (u v : ℝ → Space d →ᵇ ℝ)
    (space : ∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ))
    (time : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (v t) (Set.Icc 0 T) t)
    {M G ε : ℝ} (hε : 0 ≤ ε)
    (bounded : ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M)
    (grad : ∀ t ∈ Set.Icc 0 T, ∀ x i, |partialD i (u t) x| ≤ G)
    (base : ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x + langevinGenerator J R H (u t) x| ≤ ε)
    (terminal : HasCompactSupport (u T : Space d → ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ w : BackwardTest d T, (∀ x, w.value T x = u T x) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x, |w.residual (langevinGenerator J R H) t x| ≤ ε + η :=
  compact_backward_of_locally_differentiable_family J R lip u v space
    (fun _ _ t ht => (time t ht).const_mul _) hε bounded grad base terminal hη

/-- For Lipschitz gradients it suffices to construct backward families on the
whole space with bounded values and first derivatives and the given terminal test. -/
theorem backward_approximation_of_global_families (J R : Matrix (Fin d) (Fin d) ℝ)
    {H : Space d → ℝ} {K : ℝ≥0} (lip : LipschitzWith K (gradient H)) (T : ℝ)
    (families : ∀ f : Space d → ℝ, ContDiff ℝ 2 f → HasCompactSupport f → ∀ e > (0 : ℝ),
      ∃ (u v : ℝ → Space d →ᵇ ℝ) (M G : ℝ),
        (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (u t : Space d → ℝ)) ∧
        (∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (v t) (Set.Icc 0 T) t) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ M) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x i, |partialD i (u t) x| ≤ G) ∧
        (∀ t ∈ Set.Icc 0 T, ∀ x, |v t x + langevinGenerator J R H (u t) x| ≤ e) ∧
        (u T : Space d → ℝ) = f) : HasBackwardApproximation (langevinGenerator J R H) T := by
  intro f hf hc ε hε
  obtain ⟨u,v,M,G,space,time,bounded,grad,base,finish⟩ := families f hf hc (ε/2) (half_pos hε)
  obtain ⟨w, terminal, defect⟩ := compact_backward_of_bounded_family J R lip u v space time
    (half_pos hε).le bounded grad base (finish ▸ hc) (half_pos hε)
  refine ⟨w, fun x => ?_, fun t ht x => (defect t ht x).trans_eq (add_halves ε)⟩
  rw [terminal x, congrFun finish x, sub_self, abs_zero]
  exact hε.le

end TST.Langevin
