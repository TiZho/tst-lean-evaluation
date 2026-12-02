module

public import TST.ContractionError
public import TST.Memory
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
namespace TST.QuadraticGuards
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

theorem support_plane [CompleteSpace E] (H : E → ℝ) (p σ z : E)
    (cv : ConvexOn ℝ univ H) (grad : HasGradientAt H σ p) :
    H p + ⟪σ,z-p⟫ ≤ H z := by
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p z
  have dp : HasDerivAt (⇑L) (z-p) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const (z-p)).add_const p using 1 <;>
      first | rfl | simp
  have h : HasGradientAt H σ (L 0) := by simpa [L] using grad
  have b := (cv.comp_affineMap L).le_slope_of_hasDerivAt (by simp) (by simp)
    zero_lt_one (h.hasFDerivAt.comp_hasDerivAt 0 dp)
  simp [L,slope,InnerProductSpace.toDual_apply_apply] at b
  linarith

/-- 7.1. Convexité sous forme d'inégalité de support au point de référence. -/
theorem relative [CompleteSpace E] [CompleteSpace U] (H : E → ℝ) (x : ℝ → E)
    (t : ℝ) (p τ σ : E) (u w : U) (J R : E →L[ℝ] E) (G : U →L[ℝ] E)
    (skew : PortHamiltonian.Skew J) (pos : ∀ v, 0 ≤ ⟪v,R v⟫)
    (support : ∀ z, H p + ⟪σ,z-p⟫ ≤ H z) (eq : J σ - R σ + G w = 0)
    (grad : HasGradientAt H τ (x t)) (dx : HasDerivAt x (J τ - R τ + G u) t) :
    let V := fun z => H z - H p - ⟪σ,z-p⟫
    0 ≤ V (x t) ∧ HasDerivAt (V ∘ x)
      (⟪G.adjoint τ - G.adjoint σ,u-w⟫ - ⟪τ-σ,R (τ-σ)⟫) t ∧ 0 ≤ ⟪τ-σ,R (τ-σ)⟫ := by
  intro V
  have vel : J τ - R τ + G u = J (τ-σ) - R (τ-σ) + G (u-w) := by
    rw [map_sub, map_sub, map_sub]
    calc
      _ = J τ - R τ + G u - (J σ - R σ + G w) := by rw [eq, sub_zero]
      _ = _ := by abel
  have d := ((grad.hasFDerivAt.comp_hasDerivAt t dx).sub_const (H p)).sub
    ((hasDerivAt_const t σ).inner ℝ (dx.sub_const p))
  simp only [InnerProductSpace.toDual_apply_apply, inner_zero_left, add_zero,
    ← inner_sub_left] at d
  rw [vel, inner_add_right, inner_sub_right, PortHamiltonian.internal_power_zero skew] at d
  refine ⟨by unfold V; linarith [support (x t)], ?_, pos _⟩
  rw [← map_sub, ContinuousLinearMap.adjoint_inner_left]
  convert d using 1 <;> first | rfl | ring

/-- 7.2. B est le propagateur (en particulier exp(tA)), S la racine de Q.
Le plus petit majorant est la formulation sans division du supremum. -/
theorem transient [Nontrivial E] (S : E ≃L[ℝ] E) (B : E →L[ℝ] E) :
    let F := S.toContinuousLinearMap.comp (B.comp S.symm.toContinuousLinearMap)
    IsLeast {g : ℝ | ∀ x, ‖S (B x)‖^2 ≤ g * ‖S x‖^2} (‖F‖^2) := by
  intro F
  constructor
  · intro x
    have h := F.le_opNorm (S x)
    have eq : F (S x) = S (B x) := by simp [F]
    rw [eq] at h
    rw [← mul_pow]
    gcongr
  · intro g hg
    have all (v : E) : ‖F v‖^2 ≤ g * ‖v‖^2 := by simpa [F] using hg (S.symm v)
    obtain ⟨v,hv⟩ := exists_ne (0 : E)
    have gp : 0 ≤ g := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans (all v))
      (sq_pos_of_pos (norm_pos_iff.mpr hv))
    have bound : ‖F‖ ≤ Real.sqrt g := F.opNorm_le_bound (Real.sqrt_nonneg _) fun x => by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [mul_pow, Real.sq_sqrt gp]
      exact all x
    nlinarith [Real.sq_sqrt gp, norm_nonneg F]

open NormedSpace

theorem propagator [CompleteSpace E] (A : E →L[ℝ] E) (x : ℝ → E) (t : ℝ)
    (motion : ∀ s ∈ uIcc 0 t, HasDerivAt x (A (x s)) s) :
    x t = exp (t • A) (x 0) := by
  let B := fun s : ℝ => exp ((t-s) • A)
  have d (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt (fun u => B u (x u)) 0 s := by
    have db : HasDerivAt B (-(B s * A)) s := by
      simpa [B,Function.comp_def] using
        (hasDerivAt_exp_smul_const A (t-s)).scomp s ((hasDerivAt_id s).const_sub t)
    have eq : (-(B s * A)) (x s) + B s (A (x s)) = 0 := neg_add_cancel _
    simpa only [eq] using db.clm_apply (motion s hs)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt d intervalIntegrable_const
  simp only [intervalIntegral.integral_zero,B,sub_self,sub_zero,zero_smul,exp_zero] at h
  exact sub_eq_zero.mp h.symm

theorem safe_horizon [CompleteSpace E] [Nontrivial E] (S : E ≃L[ℝ] E)
    (A : E →L[ℝ] E) (x : ℝ → E) (T : ℝ)
    (motion : ∀ s ∈ Icc 0 T, HasDerivAt x (A (x s)) s)
    (margin : ∀ t ∈ Icc 0 T,
      ‖S.toContinuousLinearMap.comp ((exp (t • A)).comp S.symm.toContinuousLinearMap)‖^2 *
        ‖S (x 0)‖^2 < 1) : ∀ t ∈ Icc 0 T, ‖S (x t)‖^2 < 1 := by
  intro t ht
  rw [propagator A x t (by
    rw [uIcc_of_le ht.1]
    exact fun s hs => motion s ⟨hs.1,hs.2.trans ht.2⟩)]
  exact ((transient S (exp (t • A))).1 (x 0)).trans_lt (margin t ht)

/-- 7.3. En coordonnées v = √K ξ, A est la garde conjuguée par K⁻¹ᐟ². -/
theorem anisotropic [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (symm : A.IsSymmetric)
    (l : ℝ) (upper : ∀ k, Module.End.HasEigenvalue A k → k ≤ l) (v : E) :
    ⟪v,A v⟫ ≤ l * ‖v‖^2 ∧ (A v = l • v → ⟪v,A v⟫ = l * ‖v‖^2) := by
  constructor
  · let b := symm.eigenvectorBasis rfl
    rw [← b.sum_sq_inner_right v, Finset.mul_sum, ← b.sum_inner_mul_inner v (A v)]
    apply Finset.sum_le_sum
    intro i _
    rw [← symm, symm.apply_eigenvectorBasis rfl i, real_inner_smul_left,
      real_inner_comm (b i) v]
    nlinarith [mul_nonneg (sub_nonneg.mpr (upper _ (symm.hasEigenvalue_eigenvalues rfl i)))
      (sq_nonneg ⟪b i,v⟫)]
  · intro eq
    rw [eq, real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem physical_guard [FiniteDimensional ℝ E] (S : E ≃L[ℝ] E) (Q : E →ₗ[ℝ] E)
    (self : ∀ v w, ⟪S v,w⟫ = ⟪v,S w⟫) (symm : Q.IsSymmetric) (l : ℝ)
    (upper : ∀ k, Module.End.HasEigenvalue (GraphDiffusion.normalized S.symm Q) k → k ≤ l)
    (x : E) : ⟪x,Q x⟫ ≤ l * ‖S x‖^2 ∧
      (GraphDiffusion.normalized S.symm Q (S x) = l • S x → ⟪x,Q x⟫ = l * ‖S x‖^2) := by
  let A := GraphDiffusion.normalized S.symm Q
  have inv (v w : E) : ⟪S.symm v,w⟫ = ⟪v,S.symm w⟫ := by
    simpa using (self (S.symm v) (S.symm w)).symm
  have sa : A.IsSymmetric := by
    intro v w
    change ⟪S.symm (Q (S.symm v)),w⟫ = ⟪v,S.symm (Q (S.symm w))⟫
    rw [inv,symm,inv]
  have eq : ⟪S x,A (S x)⟫ = ⟪x,Q x⟫ := by
    change ⟪S x,S.symm (Q (S.symm (S x)))⟫ = _
    rw [self,S.apply_symm_apply,S.symm_apply_apply]
  simpa only [eq] using anisotropic A sa l upper (S x)

end TST.QuadraticGuards
