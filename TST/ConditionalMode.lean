module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
noncomputable section
namespace TST.ConditionalMode
open Filter Set Metric ContinuousLinearMap
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Effort conditionnel en coordonnées duales et blocs de sa dérivée. -/
def effort (H : E × F → ℝ) (p : E × F) := fderiv ℝ H p ∘L inr ℝ E F

def vertical (H : E × F → ℝ) (p : E × F) := fderiv ℝ (effort H) p ∘L inr ℝ E F

def cross (H : E × F → ℝ) (p : E × F) := fderiv ℝ (effort H) p ∘L inl ℝ E F

private theorem effort_smooth {H : E × F → ℝ} {p} (h : ContDiffAt ℝ 2 H p) :
    ContDiffAt ℝ 1 (effort H) p :=
  (h.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_comp contDiffAt_const

variable [FiniteDimensional ℝ F] [CompleteSpace F]
local notation "Bilin" => F →L[ℝ] F →L[ℝ] ℝ

private theorem invertible_of_positive (B : Bilin) (h : ∀ v ≠ 0, 0 < B v v) : B.IsInvertible := by
  have inj : Function.Injective B := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra hn
    simpa [hv] using h v hn
  have dim := (InnerProductSpace.toDual ℝ F).toLinearEquiv.finrank_eq
  exact ⟨(B.toLinearMap.linearEquivOfInjective inj dim).toContinuousLinearEquiv, rfl⟩

/-- Un minorant m de la raideur verticale et une borne M sur le couplage
croisé donnent une sensibilité au plus M/m. -/
theorem gain_bound (B : Bilin) (C : E →L[ℝ] F →L[ℝ] ℝ) {m M : ℝ} (hm : 0 < m)
    (lower : ∀ v, m * ‖v‖ * ‖v‖ ≤ B v v) (upper : ‖C‖ ≤ M) :
    ‖(-B.inverse) ∘L C‖ ≤ M / m := by
  have inv := invertible_of_positive B fun v hv =>
    lt_of_lt_of_le (mul_pos (mul_pos hm (norm_pos_iff.mpr hv)) (norm_pos_iff.mpr hv)) (lower v)
  have bound : ‖B.inverse‖ ≤ m⁻¹ := by
    apply B.inverse.opNorm_le_bound (inv_nonneg.mpr hm.le)
    intro w
    let v := B.inverse w
    by_cases hz : v = 0
    · change ‖v‖ ≤ _
      rw [hz, norm_zero]
      exact mul_nonneg (inv_nonneg.mpr hm.le) (norm_nonneg w)
    have h := (lower v).trans ((le_abs_self _).trans ((B v).le_opNorm v))
    rw [show B v = w from inv.self_apply_inverse w] at h
    have small := le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)
    change ‖v‖ ≤ m⁻¹ * ‖w‖
    rwa [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]
  calc
    _ ≤ ‖-B.inverse‖ * ‖C‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ m⁻¹ * M := by
      rw [ContinuousLinearMap.opNorm_neg]
      exact mul_le_mul bound upper (ContinuousLinearMap.opNorm_nonneg C) (inv_nonneg.mpr hm.le)
    _ = _ := (div_eq_inv_mul M m).symm

omit [CompleteSpace F] in
private theorem eventually_positive (B : Bilin) (h : ∀ v ≠ 0, 0 < B v v) :
    ∀ᶠ A in 𝓝 B, ∀ v ≠ 0, 0 < A v v := by
  let U := sphere (0 : F) 1
  let bad : Set (Bilin × U) := {q | q.1 (q.2 : F) (q.2 : F) ≤ 0}
  have closed : IsClosed bad := isClosed_le (by fun_prop) continuous_const
  have outside : B ∉ Prod.fst '' bad := by
    rintro ⟨⟨A,v⟩, hv, rfl⟩
    have norm_one : ‖(v : F)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have nonzero : (v : F) ≠ 0 := by intro eqn; simp [eqn] at norm_one
    exact (h v nonzero).not_ge hv
  filter_upwards [((isClosedMap_fst_of_compactSpace _ closed).isOpen_compl.mem_nhds outside)]
    with A hA
  intro v hv
  have hn := norm_pos_iff.mpr hv
  let u : U := ⟨‖v‖⁻¹ • v, by simp [U, norm_smul, hn.ne']⟩
  have hu : 0 < A (u : F) (u : F) := by
    by_contra! hle
    exact hA ⟨(A,u), hle, rfl⟩
  simpa [u, smul_eq_mul, hn] using hu

private theorem monotone_segment {f g : ℝ → ℝ}
    (d : ∀ t ∈ Icc 0 1, HasDerivAt f (g t) t)
    (pos : ∀ t ∈ Icc 0 1, 0 ≤ g t) : MonotoneOn f (Icc 0 1) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => pos t (interior_subset ht))

omit [FiniteDimensional ℝ F] [CompleteSpace F] in
private theorem minimum_on_slice (H : E × F → ℝ) (x : E) (y : F)
    (zero : effort H (x,y) = 0)
    (nearby : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 H (x,z) ∧ ∀ v ≠ 0, 0 < vertical H (x,z) v v) :
    IsLocalMin (fun z => H (x,z)) y := by
  obtain ⟨r, hr, ball⟩ := Metric.mem_nhds_iff.mp nearby
  filter_upwards [ball_mem_nhds y hr] with z hz
  let path := AffineMap.lineMap (k := ℝ) y z
  let velocity := z - y
  let q := fun t => (x, path t)
  have dq (t) : HasDerivAt q (0, velocity) t :=
    (hasDerivAt_const t x).prodMk AffineMap.hasDerivAt_lineMap
  have inside (t : ℝ) (ht : t ∈ Icc 0 1) := ball ((convex_ball y r).lineMap_mem
    (mem_ball_self hr) hz ht)
  let g := fun t => effort H (q t) velocity
  have first (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt (fun s => H (q s)) (g t) t :=
    ((inside t ht).1.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t (dq t)
  have second (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt g (vertical H (q t) velocity velocity) t := by
    have regular : ContDiffAt ℝ 1 (effort H) (q t) := effort_smooth (inside t ht).1
    have de : HasDerivAt (fun s => effort H (q s)) (fderiv ℝ (effort H) (q t) (0,velocity)) t := by
      simpa only [Function.comp_def] using
        (regular.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (dq t)
    have d := de.clm_apply (hasDerivAt_const t velocity)
    change HasDerivAt (fun s => effort H (q s) velocity) ((fderiv ℝ (effort H) (q t) (0,velocity)) velocity) t
    simpa only [map_zero, add_zero] using d
  have mg := monotone_segment second fun t ht => by
    by_cases h : velocity = 0
    · simp [h]
    · exact ((inside t ht).2 velocity h).le
  have mH := monotone_segment first fun t ht => by
    have e := mg (by simp : (0 : ℝ) ∈ Icc 0 1) ht ht.1
    simpa [g, q, path, zero] using e
  simpa [q, path] using mH (by simp) (by simp) (zero_le_one : (0 : ℝ) ≤ 1)

variable [CompleteSpace E]

/-- 15.6. Graphe local exact des points stationnaires, sensibilité le long de la
branche et maximum local de la densité proportionnelle à exp(−H). -/
theorem local_mode (H : E × F → ℝ) (p : E × F) (smooth : ContDiffAt ℝ 2 H p)
    (critical : effort H p = 0) (pos : ∀ v ≠ 0, 0 < vertical H p v v) :
    ∃ f : E → F, f p.1 = p.2 ∧
      (∀ᶠ q in 𝓝 p, effort H q = 0 ↔ f q.1 = q.2) ∧
      ∀ᶠ x in 𝓝 p.1, ContDiffAt ℝ 1 f x ∧ effort H (x,f x) = 0 ∧
        HasFDerivAt f (-(vertical H (x,f x)).inverse ∘L cross H (x,f x)) x ∧
        IsLocalMax (fun y => Real.exp (-H (x,y))) (f x) := by
  have hG := effort_smooth smooth
  have inv := invertible_of_positive (vertical H p) pos
  let f := hG.implicitFunction one_ne_zero inv
  have base : f p.1 = p.2 := hG.implicitFunction_apply_self one_ne_zero inv
  have graph : ∀ᶠ q in 𝓝 p, effort H q = 0 ↔ f q.1 = q.2 := by
    simpa only [critical] using hG.eventually_apply_eq_iff_implicitFunction one_ne_zero inv
  have root : ∀ᶠ x in 𝓝 p.1, effort H (x,f x) = 0 := by
    simpa only [critical] using hG.eventually_apply_implicitFunction one_ne_zero inv
  have hf : ContDiffAt ℝ 1 f p.1 := hG.contDiffAt_implicitFunction one_ne_zero inv
  have along : Tendsto (fun x => (x,f x)) (𝓝 p.1) (𝓝 p) := by
    simpa only [id_eq, base, Prod.mk.eta] using (continuousAt_id.prodMk hf.continuousAt).tendsto
  have contK : ContinuousAt (vertical H) p :=
    hG.continuousAt_fderiv (by decide) |>.clm_comp continuousAt_const
  have good : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ 2 H q ∧ ∀ v ≠ 0, 0 < vertical H q v v :=
    (smooth.eventually (by decide)).and (contK.tendsto.eventually (eventually_positive _ pos))
  refine ⟨f, base, graph, ?_⟩
  filter_upwards [hf.eventually (by decide), root.eventually_nhds, along.eventually good.eventually_nhds]
    with x hfx roots near
  let q := (x,f x)
  have hx := mem_of_mem_nhds roots
  obtain ⟨hs, hp⟩ := mem_of_mem_nhds near
  have df := (hfx.differentiableAt one_ne_zero).hasFDerivAt
  have dG := ((effort_smooth hs).differentiableAt one_ne_zero).hasFDerivAt
  have localEq : (fun t => effort H (t, f t)) =ᶠ[𝓝 x] (fun _ => 0) := roots
  have composite : HasFDerivAt (fun t => effort H (t,f t))
      ((fderiv ℝ (effort H) q).comp ((ContinuousLinearMap.id ℝ E).prod (fderiv ℝ f x))) x := by
    simpa only [Function.comp_def, id_eq] using dG.comp x ((hasFDerivAt_id x).prodMk df)
  have eqn := (composite.congr_of_eventuallyEq localEq.symm).unique
    (hasFDerivAt_const (0 : F →L[ℝ] ℝ) x)
  have invq := invertible_of_positive (vertical H q) hp
  have deriv : fderiv ℝ f x = -(vertical H q).inverse ∘L cross H q := by
    ext1 v
    have hv := DFunLike.congr_fun eqn v
    have cancel : cross H q v + vertical H q (fderiv ℝ f x v) = 0 := by
      change fderiv ℝ (effort H) q (v,0) + fderiv ℝ (effort H) q (0,fderiv ℝ f x v) = 0
      rw [← map_add]
      simpa using hv
    have sol := congrArg (vertical H q).inverse (eq_neg_of_add_eq_zero_right cancel)
    simpa [invq.inverse_apply_self] using sol
  have minimum := minimum_on_slice H x (f x) hx
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually near)
  refine ⟨hfx, hx, deriv ▸ df, ?_⟩
  filter_upwards [minimum] with y hy using Real.exp_le_exp.mpr (neg_le_neg hy)

end TST.ConditionalMode
