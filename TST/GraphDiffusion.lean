module

public import TST.PortHamiltonian
public import TST.EnergyModes
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.ODE.Gronwall

@[expose] public section

namespace TST.GraphDiffusion

open Filter Set
open scoped RealInnerProductSpace Topology

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- 5.2. L'adjoint de l'incidence est sa transposée en coordonnées euclidiennes. -/
theorem flux_decomposition [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (B : E →ₗ[ℝ] F) :
    B.adjoint.rangeᗮ = B.ker ∧ IsCompl B.adjoint.range B.ker ∧
    ∀ x y, B x = B y ↔ x - y ∈ B.ker := by
  have eq : B.adjoint.rangeᗮ = B.ker := by simp [LinearMap.orthogonal_range]
  exact ⟨eq, eq ▸ B.adjoint.range.isCompl_orthogonal, fun x y => by simp [LinearMap.mem_ker, sub_eq_zero]⟩

/-- 5.3. Les capteurs identifient le flux sur l'espace linéaire complet. -/
theorem sensors {Y : Type*} [AddCommGroup Y] [Module ℝ Y] (B : E →ₗ[ℝ] F) (L : E →ₗ[ℝ] Y) :
    Function.Injective (fun x => (B x, L x)) ↔ B.ker ⊓ L.ker = ⊥ := by
  change Function.Injective (B.prod L) ↔ _
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_prod]

/-- 5.8. La forme linéaire de masse annule chaque colonne d'incidence. -/
theorem diffusion [CompleteSpace E] [CompleteSpace F] (B : E →L[ℝ] F) (W : E →L[ℝ] E)
    (mass : F →L[ℝ] ℝ) (conserves : ∀ q, mass (B q) = 0)
    (positive : ∀ q, 0 ≤ ⟪q, W q⟫) {H : F → ℝ} {h : ℝ → F} {t : ℝ} {τ : F} {flow : E}
    (gradient : HasGradientAt H τ (h t)) (motion : HasDerivAt h (B flow) t)
    (law : flow = -W (B.adjoint τ)) :
    HasDerivAt h (-(B (W (B.adjoint τ)))) t ∧
    HasDerivAt (H ∘ h) (-⟪τ, B (W (B.adjoint τ))⟫) t ∧
    -⟪τ, B (W (B.adjoint τ))⟫ ≤ 0 ∧ HasDerivAt (mass ∘ h) 0 t := by
  subst flow
  refine ⟨by simpa using motion, ?_, ?_, ?_⟩
  · simpa [InnerProductSpace.toDual_apply_apply] using gradient.hasFDerivAt.comp_hasDerivAt t motion
  · rw [← B.adjoint_inner_left]
    exact neg_nonpos.mpr (positive _)
  · simpa only [conserves] using mass.hasFDerivAt.comp_hasDerivAt t motion

/-- Borne de Rayleigh sur l'orthogonal du noyau, issue du théorème spectral. -/
theorem spectral_gap [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (symm : A.IsSymmetric)
    (psd : ∀ v, 0 ≤ ⟪v, A v⟫) {g : ℝ}
    (gap : ∀ k > 0, Module.End.HasEigenvalue A k → g ≤ k) {v : E} (orth : v ∈ A.kerᗮ) :
    g * ‖v‖^2 ≤ ⟪v, A v⟫ := by
  let b := symm.eigenvectorBasis rfl
  let κ := symm.eigenvalues rfl
  rw [← b.sum_sq_inner_right v, Finset.mul_sum, ← b.sum_inner_mul_inner v (A v)]
  apply Finset.sum_le_sum
  intro i _
  have eig : A (b i) = κ i • b i := symm.apply_eigenvectorBasis rfl i
  have kn : 0 ≤ κ i := by
    have := psd (b i)
    simpa [eig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one] using this
  have pair : ⟪b i, A v⟫ = κ i * ⟪b i, v⟫ := by rw [← symm, eig, real_inner_smul_left]
  rw [pair, real_inner_comm (b i) v]
  rcases kn.eq_or_lt with hz | hp
  · have zero : b i ∈ A.ker := by simp [LinearMap.mem_ker, eig, ← hz]
    have := (Submodule.mem_orthogonal _ _).mp orth (b i) zero
    simp [this]
  · have le := gap _ hp (symm.hasEigenvalue_eigenvalues rfl i)
    nlinarith [mul_nonneg (sub_nonneg.mpr le) (sq_nonneg ⟪b i, v⟫)]

/-- Dans les coordonnées y = K^(1/2) h, la masse fixe impose une contrainte
affine orthogonale au noyau du Laplacien conjugué. -/
theorem mass_constraint (A : E →ₗ[ℝ] E) {q x y : E} (connected : A.ker = ℝ ∙ q) :
    x - y ∈ A.kerᗮ ↔ ⟪q, x⟫ = ⟪q, y⟫ := by
  rw [connected, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, sub_eq_zero]

/-- La projection sur le noyau donne l'unique minimum sur la classe de masse. -/
theorem constrained_minimum [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (y₀ : E) :
    let p := A.ker.starProjection y₀
    p - y₀ ∈ A.kerᗮ ∧ ∀ z, z - y₀ ∈ A.kerᗮ →
      ‖p‖^2 / 2 ≤ ‖z‖^2 / 2 ∧ (‖p‖^2 / 2 = ‖z‖^2 / 2 ↔ z = p) := by
  let p := A.ker.starProjection y₀
  have hp := A.ker.sub_starProjection_mem_orthogonal y₀
  refine ⟨by simpa [neg_sub] using A.kerᗮ.neg_mem hp, ?_⟩
  intro z hz
  have diff : z - p ∈ A.kerᗮ := by simpa [p] using A.kerᗮ.add_mem hz hp
  have orth := (Submodule.mem_orthogonal _ _).mp diff p (A.ker.starProjection_apply_mem y₀)
  have pyth := norm_add_sq_real p (z - p)
  rw [add_sub_cancel, orth] at pyth
  change ‖p‖^2 / 2 ≤ _ ∧ (_ ↔ z = p)
  refine ⟨by nlinarith [sq_nonneg ‖z - p‖], ⟨fun h => ?_, by rintro rfl; rfl⟩⟩
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith

/-- 5.9. Le taux vaut pour toute borne inférieure positive du spectre positif,
en particulier pour sa plus petite valeur propre. -/
theorem quadratic_convergence [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E) (symm : A.IsSymmetric)
    (psd : ∀ v, 0 ≤ ⟪v, A v⟫) {g : ℝ} (positive : 0 < g)
    (gap : ∀ k > 0, Module.End.HasEigenvalue A k → g ≤ k) (y : ℝ → E)
    (motion : ∀ t ≥ 0, HasDerivAt y (-A (y t)) t)
    (mass : ∀ t ≥ 0, y t - y 0 ∈ A.kerᗮ) :
    let p := A.ker.starProjection (y 0)
    (∀ t ≥ 0, ‖y t - p‖^2 / 2 ≤ Real.exp (-2*g*t) * (‖y 0 - p‖^2 / 2)) ∧
    Tendsto y atTop (𝓝 p) := by
  let p := A.ker.starProjection (y 0)
  let V (t : ℝ) := ‖y t - p‖^2 / 2
  have zero : A p = 0 := A.ker.starProjection_apply_mem _
  have deriv t (ht : 0 ≤ t) : HasDerivAt V (-⟪y t - p, A (y t - p)⟫) t := by
    have d := (motion t ht).sub_const p
    have prod := (d.inner ℝ d).div_const 2
    simpa [V, real_inner_self_eq_norm_sq, map_sub, zero, real_inner_comm (y t - p) (A (y t)),
      inner_neg_right, inner_neg_left] using prod
  have decay t (ht : 0 ≤ t) : V t ≤ Real.exp (-2*g*t) * V 0 := by
    have estimate := le_gronwallBound_of_liminf_deriv_right_le (f := V) (a := 0) (b := t) (ε := 0)
      (fun r hr => (deriv r hr.1).continuousAt.continuousWithinAt)
      (f' := fun r => -⟪y r - p, A (y r - p)⟫)
      (fun r hr _ h => (deriv r hr.1).hasDerivWithinAt.liminf_right_slope_le h)
      (le_refl (V 0)) (K := -2*g) (fun r hr => ?_) t ⟨ht, le_rfl⟩
    · simpa [gronwallBound_ε0, mul_comm] using estimate
    · have horth : y r - p ∈ A.kerᗮ := by
        simpa [p] using A.kerᗮ.add_mem (mass r hr.1) (A.ker.sub_starProjection_mem_orthogonal (y 0))
      have h := spectral_gap A symm psd gap horth
      dsimp [V]
      linarith
  refine ⟨decay, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have exp0 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (show -2*g < 0 by linarith))
  have V0 : Tendsto V atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun t => by dsimp [V]; positivity)
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => decay t ht)
    (by simpa using exp0.mul_const (V 0))
  have sq0 : Tendsto (fun t => ‖y t - p‖^2) atTop (𝓝 0) := by
    convert V0.mul_const 2 using 1 <;> simp [V]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using sq0.sqrt

/-- Le spectre positif fini possède un plus petit élément dès qu'il est non vide. -/
theorem least_positive [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] E)
    (existsMode : ∃ k > 0, Module.End.HasEigenvalue A k) :
    ∃ g, IsLeast {k | 0 < k ∧ Module.End.HasEigenvalue A k} g := by
  classical
  let modes := {k | 0 < k ∧ Module.End.HasEigenvalue A k}
  have fin : modes.Finite := (Module.End.finite_hasEigenvalue A).subset fun _ h => h.2
  have ne : fin.toFinset.Nonempty := fin.toFinset_nonempty.mpr existsMode
  exact ⟨fin.toFinset.min' ne, fin.mem_toFinset.mp (Finset.min'_mem _ ne),
    fun _ h => Finset.min'_le _ _ (fin.mem_toFinset.mpr h)⟩

/-- La décomposition de 3.4 construit le facteur symétrique inversible de K. -/
theorem energy_factor [FiniteDimensional ℝ E] (K : E →ₗ[ℝ] E)
    (symm : K.IsSymmetric) (pos : ∀ x ≠ 0, 0 < ⟪x, K x⟫) :
    ∃ S : E ≃L[ℝ] E, (∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) ∧
      (∀ x, 0 ≤ ⟪x, S x⟫) ∧ (∀ x, S (S x) = K x) ∧ ∀ x, ‖S x‖^2 = ⟪x, K x⟫ := by
  let b := symm.eigenvectorBasis rfl
  let κ := symm.eigenvalues rfl
  have hp : ∀ i, 0 < κ i := (EnergyModes.modal_decomposition symm pos rfl 0).1
  let U := b.toBasis.constr ℝ (fun i => Real.sqrt (κ i) • b i)
  have action i : U (b i) = Real.sqrt (κ i) • b i := b.toBasis.constr_basis ℝ _ i
  have square : U.comp U = K := by
    apply b.toBasis.ext
    intro i
    change U (U (b i)) = K (b i)
    rw [action, map_smul, action, smul_smul, Real.mul_self_sqrt (hp i).le]
    exact (symm.apply_eigenvectorBasis rfl i).symm
  have sq x : U (U x) = K x := DFunLike.congr_fun square x
  have form (x y : E) : ⟪U x, y⟫ = ∑ i, Real.sqrt (κ i) * ⟪b i, x⟫ * ⟪b i, y⟫ := by
    nth_rw 1 [← b.sum_repr' x]
    rw [map_sum, sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, action, real_inner_smul_left, real_inner_smul_left]
    ring
  have self (x y : E) : ⟪U x, y⟫ = ⟪x, U y⟫ := by
    rw [real_inner_comm (U y) x, form, form]
    exact Finset.sum_congr rfl fun i _ => by ring
  have inj : Function.Injective U := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra ne
    have h := pos x ne
    rw [← sq, hx, map_zero, inner_zero_right] at h
    exact lt_irrefl _ h
  let S := (LinearEquiv.ofBijective U ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩).toContinuousLinearEquiv
  refine ⟨S, self, ?_, sq, ?_⟩
  · intro x
    change 0 ≤ ⟪x, U x⟫
    rw [← self, form]
    apply Finset.sum_nonneg
    intro i _
    rw [mul_assoc]
    exact mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _)
  · intro x
    change ‖U x‖^2 = _
    rw [← real_inner_self_eq_norm_sq, self, sq]

/-- Changement de coordonnées pour K = S² avec S symétrique inversible. -/
def normalized (S : E ≃L[ℝ] E) (L : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  S.toLinearEquiv.toLinearMap.comp (L.comp S.toLinearEquiv.toLinearMap)

theorem physical_convergence [FiniteDimensional ℝ E] (S : E ≃L[ℝ] E) (L : E →ₗ[ℝ] E)
    (self : ∀ x y, ⟪S x, y⟫ = ⟪x, S y⟫) (symm : L.IsSymmetric)
    (psd : ∀ v, 0 ≤ ⟪v, L v⟫) (q : E) (connected : L.ker = ℝ ∙ q)
    {g : ℝ} (positive : 0 < g) (gap : ∀ k > 0, Module.End.HasEigenvalue (normalized S L) k → g ≤ k)
    (h : ℝ → E) (motion : ∀ t ≥ 0, HasDerivAt h (-L (S (S (h t)))) t)
    (mass : ∀ t ≥ 0, ⟪q, h t⟫ = ⟪q, h 0⟫) :
    ∃ p, ⟪q, p⟫ = ⟪q, h 0⟫ ∧
      (∀ z, ⟪q, z⟫ = ⟪q, h 0⟫ → ‖S p‖^2 / 2 ≤ ‖S z‖^2 / 2 ∧
        (‖S p‖^2 / 2 = ‖S z‖^2 / 2 ↔ z = p)) ∧
      (∀ t ≥ 0, ‖S (h t - p)‖^2 / 2 ≤ Real.exp (-2*g*t) * (‖S (h 0 - p)‖^2 / 2)) ∧
      Tendsto h atTop (𝓝 p) := by
  let A := normalized S L
  have action (x : E) : A x = S (L (S x)) := rfl
  have sa : A.IsSymmetric := by
    intro x y
    rw [action, action, self, symm, self]
  have pa (x : E) : 0 ≤ ⟪x, A x⟫ := by rw [action, ← self]; exact psd _
  have ker (x : E) : x ∈ A.ker ↔ S x ∈ L.ker := by
    simp [LinearMap.mem_ker, action]
  have constraint (x z : E) : S x - S z ∈ A.kerᗮ ↔ ⟪q, x⟫ = ⟪q, z⟫ := by
    rw [← mass_constraint L connected, ← map_sub, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    constructor
    · intro hz v hv
      have := hz (S.symm v) ((ker _).mpr (by simpa using hv))
      rwa [← self, S.apply_symm_apply] at this
    · intro hz v hv
      rw [← self]
      exact hz _ ((ker _).mp hv)
  let y := fun t => S (h t)
  have dy t (ht : 0 ≤ t) : HasDerivAt y (-A (y t)) t := by
    simpa [y, action, Function.comp_def] using S.hasFDerivAt.comp_hasDerivAt t (motion t ht)
  obtain ⟨bound, limit⟩ := quadratic_convergence A sa pa positive gap y dy
    (fun t ht => (constraint _ _).mpr (mass t ht))
  let p := S.symm (A.ker.starProjection (y 0))
  have sp : S p = A.ker.starProjection (y 0) := S.apply_symm_apply _
  obtain ⟨feasible, least⟩ := constrained_minimum A (y 0)
  refine ⟨p, (constraint _ _).mp (by rwa [sp]), ?_, ?_, ?_⟩
  · intro z hz
    simpa [← sp] using least (S z) ((constraint _ _).mpr hz)
  · simpa [map_sub, sp, y] using bound
  · simpa [p, y, Function.comp_def] using S.symm.continuous.continuousAt.tendsto.comp limit

end TST.GraphDiffusion
