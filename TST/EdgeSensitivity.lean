module

public import TST.PerronRadius
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Data.Matrix.Basis

@[expose] public section

namespace TST.EdgeSensitivity

open Matrix Filter Set
open scoped Matrix.Norms.Operator Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private theorem mulVec_derivative {M : ℝ → Matrix V V ℝ} {D : Matrix V V ℝ}
    {v : ℝ → V → ℝ} {d : V → ℝ} {t : ℝ} (hm : HasDerivAt M D t) (hv : HasDerivAt v d t) :
    HasDerivAt (fun s => M s *ᵥ v s) (M t *ᵥ d + D *ᵥ v t) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have term j := ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hm i) j).mul (hasDerivAt_pi.mp hv j))
  simpa [mulVec, dotProduct, Finset.sum_add_distrib, add_comm] using
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => term j)

/-- 5.6. Dérivée de la solution v = (I − M)⁻¹b lorsque M et b varient. -/
theorem load_derivative {M : ℝ → Matrix V V ℝ} {D : Matrix V V ℝ}
    {b : ℝ → V → ℝ} {d : V → ℝ} {t : ℝ} (hm : HasDerivAt M D t) (hb : HasDerivAt b d t)
    (stable : Cascade.radius (M t) < 1) :
    let Z := (1 - M t)⁻¹
    HasDerivAt (fun s => (1 - M s)⁻¹ *ᵥ b s) (Z *ᵥ (D *ᵥ (Z *ᵥ b t)) + Z *ᵥ d) t := by
  have unit : (1:ℝ) ∈ resolventSet ℝ (M t) := by
    rw [spectrum.mem_resolventSet_iff, map_one]
    exact IsUnit.of_mul_eq_one _ (Cascade.powers_summable stable).one_sub_mul_tsum_pow
  have dz := (spectrum.hasFDerivAt_resolvent unit).comp_hasDerivAt t hm
  have dz' : HasDerivAt (fun s => (1 - M s)⁻¹)
      ((1 - M t)⁻¹ * D * (1 - M t)⁻¹) t := by
    simpa [Function.comp_def, resolvent, Matrix.nonsing_inv_eq_ringInverse,
      ContinuousLinearMap.mulLeftRight_apply] using! dz
  simpa [mulVec_mulVec, Matrix.mul_assoc, add_comm] using mulVec_derivative dz' hb

theorem edge_load (M : Matrix V V ℝ) (b : V → ℝ) (i j k : V) (stable : Cascade.radius M < 1) :
    let Z := (1 - M)⁻¹
    HasDerivAt (fun t : ℝ => ((1 - (M + t • Matrix.single j k 1))⁻¹ *ᵥ b) i)
      (Z i j * (Z *ᵥ b) k) 0 := by
  let D : Matrix V V ℝ := Matrix.single j k 1
  have hm : HasDerivAt (fun t : ℝ => M + t • D) D 0 := by
    simpa only [one_smul, id_eq] using! ((hasDerivAt_id (0:ℝ)).smul_const D).const_add M
  have d := load_derivative hm (hasDerivAt_const (0:ℝ) b) (by simpa using stable)
  simpa [← Matrix.mulVec_mulVec, D, Matrix.single_mulVec_eq, Matrix.mulVec_smul, Matrix.mulVec_single_one, mul_comm] using
    hasDerivAt_pi.mp d i

section Eigenvalue

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Une branche propre continue en vecteur suffit. Le quotient des différences
élimine le vecteur propre perturbé, y compris pour une dérivée unilatérale. -/
theorem eigenvalue_derivative {s : Set ℝ} (A D : E →L[ℝ] E) (w : E →L[ℝ] ℝ)
    (mu : ℝ → ℝ) (z : ℝ → E) (left : ∀ x, w (A x) = mu 0 * w x)
    (pair : w (z 0) ≠ 0) (continuousZ : ContinuousWithinAt z s 0)
    (eigen : ∀ᶠ t in 𝓝[s] 0, A (z t) + t • D (z t) = mu t • z t) :
    HasDerivWithinAt mu (w (D (z 0)) / w (z 0)) s 0 := by
  let l := 𝓝[s \ {0}] (0 : ℝ)
  have incl : l ≤ 𝓝[s] 0 := nhdsWithin_mono _ sdiff_subset
  have hz := continuousZ.tendsto.mono_left incl
  have hw := w.continuous.continuousAt.tendsto.comp hz
  have hd := (w.comp D).continuous.continuousAt.tendsto.comp hz
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  apply (hd.div hw pair).congr'
  filter_upwards [eigen.filter_mono incl, hw.eventually_ne pair,
    (self_mem_nhdsWithin : s \ {0} ∈ l)] with t ht hn hs
  have eq := congrArg w ht
  simp only [map_add, map_smul, smul_eq_mul, left] at eq
  have nt : t ≠ 0 := hs.2
  change w (D (z t)) / w (z t) = slope mu 0 t
  change w (z t) ≠ 0 at hn
  rw [slope_def_field, sub_zero, div_eq_div_iff hn nt]
  nlinarith

/-- La simplicité algébrique rend l'espace propre unidimensionnel. -/
theorem simple_eigenspace [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (mu : ℝ) (r : E)
    (simple : A.toLinearMap.charpoly.rootMultiplicity mu = 1) (right : A r = mu • r)
    (nonzero : r ≠ 0) : ∀ z, A z = mu • z → ∃ c : ℝ, c • r = z := by
  let f := A.toLinearMap
  have eq : ℝ ∙ r = Module.End.eigenspace f mu := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (Submodule.span_singleton_le_iff_mem _ _).mpr (Module.End.mem_eigenspace_iff.mpr right)
    · rw [finrank_span_singleton nonzero, ← simple]
      exact LinearMap.finrank_eigenspace_le _ _
  intro z hz
  apply Submodule.mem_span_singleton.mp
  rw [eq]
  exact Module.End.mem_eigenspace_iff.mpr hz

/-- Construction locale du couple propre par le théorème des fonctions implicites.
La normalisation w(z) = w(r) fixe l'échelle du vecteur propre. -/
theorem simple_branch [FiniteDimensional ℝ E] (A D : E →L[ℝ] E) (w : E →L[ℝ] ℝ)
    (mu : ℝ) (r : E) (right : A r = mu • r) (left : ∀ x, w (A x) = mu * w x)
    (pair : w r ≠ 0) (simple : A.toLinearMap.charpoly.rootMultiplicity mu = 1) :
    ∃ branch : ℝ → ℝ × E, branch 0 = (mu, r) ∧ ContinuousAt branch 0 ∧
      (∀ᶠ t in 𝓝 0, w (branch t).2 = w r ∧
        A (branch t).2 + t • D (branch t).2 = (branch t).1 • (branch t).2) ∧
      HasDerivAt (fun t => (branch t).1) (w (D r) / w r) 0 ∧
      (∀ᶠ p : ℝ × (ℝ × E) in 𝓝 (0, (mu, r)), w p.2.2 = w r →
        A p.2.2 + p.1 • D p.2.2 = p.2.1 • p.2.2 → branch p.1 = p.2) := by
  let u : ℝ × (ℝ × E) := (0, mu, r)
  let T := ContinuousLinearMap.fst ℝ ℝ (ℝ × E)
  let Y := ContinuousLinearMap.snd ℝ ℝ (ℝ × E)
  let L := (ContinuousLinearMap.fst ℝ ℝ E).comp Y
  let X := (ContinuousLinearMap.snd ℝ ℝ E).comp Y
  let F (p : ℝ × (ℝ × E)) := (w p.2.2, A p.2.2 + p.1 • D p.2.2 - p.2.1 • p.2.2)
  let J := (w.comp X).prod (A.comp X + T.smulRight (D r) - (mu • X + L.smulRight r))
  have jac : HasStrictFDerivAt F J u := by
    have d := ((w.comp X).hasStrictFDerivAt (x := u)).prodMk
      (((A.comp X).hasStrictFDerivAt.add (T.hasStrictFDerivAt.smul (D.comp X).hasStrictFDerivAt)).sub
        (L.hasStrictFDerivAt.smul X.hasStrictFDerivAt))
    simpa [F, J, T, X, L, Y, u, Pi.add_def, Pi.sub_def, Pi.smul_def, Function.comp_def] using d
  let P := J.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × E))
  have inject : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a, z⟩ h
    have weight : w z = 0 := congrArg Prod.fst h
    have eq := congrArg Prod.snd h
    change A z + (0:ℝ) • D r - (mu • z + a • r) = 0 at eq
    simp only [zero_smul, add_zero, sub_eq_zero] at eq
    have scalar := congrArg w eq
    simp [left, weight] at scalar
    have ha : a = 0 := scalar.resolve_right pair
    obtain ⟨c, hc⟩ := simple_eigenspace A mu r simple right (fun hr => pair (by simp [hr])) z (by simpa [ha] using eq)
    have hcz := congrArg w hc
    simp [weight] at hcz
    have hc0 : c = 0 := hcz.resolve_right pair
    simp [ha, ← hc, hc0]
  have invert : P.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective P
    (LinearMap.ker_eq_bot.mpr inject) (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp inject)), rfl⟩
  let branch := jac.implicitFunctionOfProdDomain invert
  have base : branch 0 = (mu, r) :=
    (jac.eventually_apply_eq_iff_implicitFunctionOfProdDomain invert).self_of_nhds.mp rfl
  have cb : ContinuousAt branch 0 := (jac.hasStrictFDerivAt_implicitFunctionOfProdDomain invert).continuousAt
  have localEq : ∀ᶠ t in 𝓝 (0:ℝ), w (branch t).2 = w r ∧
        A (branch t).2 + t • D (branch t).2 = (branch t).1 • (branch t).2 := by
    filter_upwards [jac.eventually_apply_implicitFunctionOfProdDomain invert] with t ht
    simpa [F, u, right, Prod.ext_iff, sub_eq_zero, branch] using ht
  refine ⟨branch, base, cb, localEq, ?_, ?_⟩
  · rw [← hasDerivWithinAt_univ]
    have d := eigenvalue_derivative (s := univ) A D w (fun t => (branch t).1) (fun t => (branch t).2)
      (by simpa [base] using left) (by simpa [base] using pair) cb.snd.continuousWithinAt
      (by simpa using localEq.mono fun t ht => ht.2)
    simpa [base] using d
  · filter_upwards [jac.eventually_apply_eq_iff_implicitFunctionOfProdDomain invert] with p hp
    intro hw he
    apply hp.mp
    simp [F, u, right, hw, he]

/-- La compacité de la sphère permet d'identifier uniformément la branche
simple avec la plus grande valeur propre réelle sur les perturbations admissibles. -/
theorem maximal_derivative [FiniteDimensional ℝ E] (A D : E →L[ℝ] E) (w : E →L[ℝ] ℝ)
    (m : ℝ → ℝ) (r : E) (s : Set ℝ) (hs : 0 ∈ s)
    (right : A r = m 0 • r) (left : ∀ x, w (A x) = m 0 * w x)
    (pair : w r ≠ 0) (simple : A.toLinearMap.charpoly.rootMultiplicity (m 0) = 1)
    (maximal : ∀ t ∈ s, ∀ a x, x ≠ 0 → A x + t • D x = a • x → a ≤ m t)
    (attained : ∀ t ∈ s, 0 ≤ m t ∧ ∃ x, x ≠ 0 ∧ A x + t • D x = m t • x) :
    HasDerivWithinAt m (w (D r) / w r) s 0 := by
  obtain ⟨b, base, cb, eig, db, uniq⟩ := simple_branch A D w (m 0) r right left pair simple
  let f (t : ℝ) (x : E) := A x + t • D x
  have scale (t c : ℝ) (x : E) : f t (c • x) = c • f t x := by
    simp [f, smul_add, smul_smul, mul_comm]
  have uniform : ∀ᶠ t in 𝓝 (0:ℝ), ∀ x ∈ Metric.sphere (0:E) 1,
      f t x = ‖f t x‖ • x → (b t).1 ≤ ‖f t x‖ → (b t).1 = ‖f t x‖ := by
    apply (isCompact_sphere (0:E) 1).eventually_forall_of_forall_eventually
    intro x hx
    have ne : x ≠ 0 := by rintro rfl; simp at hx
    have cf : ContinuousAt (fun p : ℝ × E => f p.1 p.2) (0,x) := by unfold f; fun_prop
    by_cases he : f 0 x = ‖f 0 x‖ • x
    swap
    · have neq := (cf.sub (cf.norm.smul continuousAt_snd)).eventually_ne (sub_ne_zero.mpr he)
      filter_upwards [neq] with p hp eq
      exact (hp (sub_eq_zero.mpr eq)).elim
    have upper := maximal 0 hs _ x ne he
    rcases upper.lt_or_eq with lt | eq
    · have less : ∀ᶠ p : ℝ × E in 𝓝 (0,x), ‖f p.1 p.2‖ < (b p.1).1 :=
        cf.norm.eventually_lt (cb.fst.comp (f := Prod.fst) (x := (0,x)) continuousAt_fst) (by simpa [base] using lt)
      exact less.mono fun _ hp _ ge => (hp.not_ge ge).elim
    have hxEig : A x = m 0 • x := by rw [eq] at he; simpa [f] using he
    obtain ⟨c, hc⟩ := simple_eigenspace A _ r simple right (by intro h; simp [h] at pair) x hxEig
    have cn : c ≠ 0 := by intro h; simp [h] at hc; exact ne hc.symm
    have wn : w x ≠ 0 := by simp [← hc, cn, pair]
    let z (y : E) := (w r / w y) • y
    have zx : z x = r := by
      simp only [z, ← hc, map_smul, smul_eq_mul, smul_smul]
      rw [show w r / (c * w r) * c = 1 by field_simp, one_smul]
    have cz : ContinuousAt z x := by unfold z; fun_prop
    have lim : Tendsto (fun p : ℝ × E => (p.1, ‖f p.1 p.2‖, z p.2))
        (𝓝 (0,x)) (𝓝 (0, m 0, r)) := by
      simpa [eq, zx, Function.comp_def] using
        (continuousAt_fst.prodMk (cf.norm.prodMk (cz.comp (f := Prod.snd) (x := (0,x)) continuousAt_snd))).tendsto
    filter_upwards [lim.eventually uniq, (w.continuous.continuousAt.comp continuousAt_snd).eventually_ne wn]
      with p hp hn eigp _
    have weight : w (z p.2) = w r := by
      change w p.2 ≠ 0 at hn
      simp [z, hn]
    have vec : f p.1 (z p.2) = ‖f p.1 p.2‖ • z p.2 := by
      unfold z
      rw [scale, smul_comm, ← eigp]
    exact congrArg Prod.fst (hp weight vec)
  apply db.hasDerivWithinAt.congr_of_eventuallyEq_of_mem _ hs
  filter_upwards [uniform.filter_mono nhdsWithin_le_nhds, eig.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hb hts
  obtain ⟨hn, x, ne, hx⟩ := attained t hts
  let y := ‖x‖⁻¹ • x
  have unit : ‖y‖ = 1 := by simp [y, norm_smul, ne]
  have ey : f t y = m t • y := by
    change f t x = m t • x at hx
    simp only [y, scale, hx, smul_smul, mul_comm]
  have mag : ‖f t y‖ = m t := by simp [ey, norm_smul, unit, abs_of_nonneg hn]
  have le := maximal t hts _ _ (fun h => pair (by rw [← hb.1, h, map_zero])) hb.2
  have result := ht y (by simpa using unit)
  rw [mag] at result
  exact (result ey le).symm

end Eigenvalue

open PerronRadius

/-- 5.6. Le gain perturbé reste non négatif. Pour un gain initial nul,
la dérivée est donc prise à droite. -/
theorem edge_radius (M : Matrix V V ℝ) (j k : V) (w r : V → ℝ)
    (pos : GraphSpectrum.Nonnegative M) (simple : M.charpoly.rootMultiplicity (rho M) = 1)
    (right : M *ᵥ r = rho M • r) (left : w ᵥ* M = rho M • w) (pair : w ⬝ᵥ r ≠ 0) :
    HasDerivWithinAt (fun t : ℝ => rho (M + t • Matrix.single j k 1))
      (w j * r k / (w ⬝ᵥ r)) (Ici (-M j k)) 0 := by
  have : Nonempty V := ⟨j⟩
  let N := Matrix.single j k (1:ℝ)
  let B (t : ℝ) := M + t • N
  let A := M.toLin'.toContinuousLinearMap
  let D := N.toLin'.toContinuousLinearMap
  let W := (dotProductBilin ℝ ℝ w).toContinuousLinearMap
  let m (t : ℝ) := rho (B t)
  have base : m 0 = rho M := by simp [m, B]
  have act (t : ℝ) (x : V → ℝ) : A x + t • D x = B t *ᵥ x := by
    simp [B, A, D, Matrix.add_mulVec, Matrix.smul_mulVec]
  have positive (t : ℝ) (ht : t ∈ Ici (-M j k)) : GraphSpectrum.Nonnegative (B t) := by
    intro a b
    change 0 ≤ M a b + t * (if j = a ∧ k = b then 1 else 0)
    split
    · rename_i h
      rcases h with ⟨rfl, rfl⟩
      change -M j k ≤ t at ht
      linarith
    · simpa using pos a b
  have coeff : W (D r) = w j * r k := by
    change w ⬝ᵥ (N *ᵥ r) = _
    simp [N, Matrix.single_mulVec_eq, mul_comm]
  rw [← coeff]
  apply maximal_derivative A D W m r (Ici (-M j k)) (neg_nonpos.mpr (pos j k))
  · simpa [base, A] using right
  · intro x
    change w ⬝ᵥ (M *ᵥ x) = m 0 * (w ⬝ᵥ x)
    rw [base, dotProduct_mulVec, left, smul_dotProduct, smul_eq_mul]
  · exact pair
  · simpa [A, base, Matrix.charpoly_toLin'] using simple
  · intro t _ a x ne eig
    exact eigen_le_rho _ ((eigen_iff _ _).mpr ⟨x, ne, (act t x).symm.trans eig⟩)
  · intro t ht
    obtain ⟨x, ne, eig⟩ := (eigen_iff _ _).mp (mem_real_spectrum (B t) (positive t ht))
    exact ⟨rho_nonneg _, x, ne, (act t x).trans eig⟩

theorem interior_edge_radius (M : Matrix V V ℝ) (j k : V) (w r : V → ℝ)
    (pos : GraphSpectrum.Nonnegative M) (interior : 0 < M j k)
    (simple : M.charpoly.rootMultiplicity (rho M) = 1)
    (right : M *ᵥ r = rho M • r) (left : w ᵥ* M = rho M • w) (pair : w ⬝ᵥ r ≠ 0) :
    HasDerivAt (fun t : ℝ => rho (M + t • Matrix.single j k 1)) (w j * r k / (w ⬝ᵥ r)) 0 :=
  (edge_radius M j k w r pos simple right left pair).hasDerivAt (Ici_mem_nhds (neg_lt_zero.mpr interior))

end TST.EdgeSensitivity
