module

public import TST.ContractionError
public import TST.BoundaryContracts

@[expose] public section
namespace TST.SafeControl
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

/-- 9.3. La qualification traduit les inégalités sur les contraintes actives
en tangence. Les segments et resets se composent par BoundaryContracts.composition. -/
theorem active_constraints {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (C : Set E) (closed : IsClosed C) (F : ℝ → E → E)
    (lip : LocallyLipschitz (Function.uncurry F)) (active : I → E → Prop)
    (D : I → E → E →L[ℝ] ℝ) (a b : ℝ) (x : ℝ → E)
    (qual : ∀ t y, y ∈ frontier C → ∀ v, (∀ i, active i y → D i y v ≤ 0) →
      BoundaryContracts.Tangent C t y v)
    (cert : ∀ t ∈ Ico a b, ∀ y ∈ frontier C, ∀ i, active i y → D i y (F t y) ≤ 0)
    (cont : ContinuousOn x (Icc a b)) (initial : x a ∈ C)
    (motion : ∀ t ∈ Ico a b, HasDerivWithinAt x (F t (x t)) (Ici t) t) :
    ∀ t ∈ Icc a b, x t ∈ C := by
  apply BoundaryContracts.invariant closed cont initial motion (BoundaryContracts.local_bound F a b _ lip)
  intro t ht y hy
  by_cases inside : y ∈ interior C
  · exact BoundaryContracts.interior_tangent inside _ _
  · have boundary : y ∈ frontier C := ⟨subset_closure hy,inside⟩
    exact qual t y boundary _ (cert t ht y boundary)

/-- 10.5. Comparaison pour chaque barrière le long de chaque réalisation.
La monotonie suffit si l'inégalité tient sur toute la trajectoire. -/
theorem barrier (b d γ : ℝ → ℝ) (T : ℝ) (mono : Monotone γ) (zero : γ 0 = 0)
    (initial : 0 ≤ b 0) (cont : ContinuousOn b (Icc 0 T))
    (motion : ∀ t ∈ Ico 0 T, HasDerivWithinAt b (d t) (Ici t) t)
    (cert : ∀ t ∈ Ico 0 T, -γ (b t) ≤ d t) : ∀ t ∈ Icc 0 T, 0 ≤ b t := by
  intro t ht
  by_contra! bad
  let ε := -b t / (2 * Real.exp t)
  have ep : 0 < ε := div_pos (neg_pos.mpr bad) (by positivity)
  let B := fun s => ε * Real.exp s
  have db (s) : HasDerivAt B (B s) s := (Real.hasDerivAt_exp s).const_mul ε
  have h := image_le_of_deriv_right_lt_deriv_boundary' cont.neg
    (fun s hs => (motion s hs).neg) (B := B) (B' := B)
    (by simpa [B] using (neg_nonpos.mpr initial).trans ep.le)
    (fun s _ => (db s).continuousAt.continuousWithinAt)
    (fun s _ => (db s).hasDerivWithinAt) (by
      intro s hs eq
      have bp : 0 < B s := mul_pos ep (Real.exp_pos _)
      change -b s = B s at eq
      have g := mono (show b s ≤ 0 by linarith)
      linarith [cert s hs]) ht
  have eq : B t = -b t / 2 := by unfold B ε; field_simp
  change -b t ≤ B t at h
  linarith

/-- La même commande u t doit convenir pour toutes les perturbations
autorisées et toutes les barrières, avant de connaître w t. -/
theorem robust_filter {E I U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : I → E → ℝ) (γ : I → ℝ → ℝ) (F : E → U → W → E)
    (x : ℝ → E) (u : ℝ → U) (w : ℝ → W) (allowed : ℝ → Set W) (T : ℝ)
    (mono : ∀ i, Monotone (γ i)) (zero : ∀ i, γ i 0 = 0)
    (initial : ∀ i, 0 ≤ b i (x 0)) (smooth : ∀ i, Differentiable ℝ (b i))
    (cont : ContinuousOn x (Icc 0 T))
    (dx : ∀ t ∈ Ico 0 T, HasDerivAt x (F (x t) (u t) (w t)) t)
    (env : ∀ t ∈ Ico 0 T, w t ∈ allowed t)
    (cert : ∀ t ∈ Ico 0 T, ∀ v ∈ allowed t, ∀ i,
      -γ i (b i (x t)) ≤ fderiv ℝ (b i) (x t) (F (x t) (u t) v)) :
    ∀ i t, t ∈ Icc 0 T → 0 ≤ b i (x t) := by
  intro i
  exact barrier (b i ∘ x) _ (γ i) T (mono i) (zero i) (initial i)
    ((smooth i).continuous.comp_continuousOn cont)
    (fun s hs => (((smooth i _).hasFDerivAt.comp_hasDerivAt s (dx s hs))).hasDerivWithinAt)
    (fun s hs => cert s hs _ (env s hs) i)

/-- 10.4. On isole les deux contributions qui changent. -/
theorem transfer (f g : ℝ → ℝ) (x y : ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    let V := fun s => f (x-s) + g (y+s)
    let m := deriv g y - deriv f x
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Ioc (0 : ℝ) 1,
      x-s+(y+s) = x+y ∧ |V s - V 0 - s*m| ≤ K*s^2 ∧
        (0 < m → s < m/(K+1) → V 0 < V s) := by
  intro V m
  have smooth : ContDiff ℝ 2 V := by unfold V; fun_prop
  have diff := smooth.differentiable (by norm_num)
  have slope : deriv V 0 = m := by
    have h := (((hf.differentiable (by norm_num) (x-0)).hasDerivAt.comp 0
      ((hasDerivAt_id (0 : ℝ)).const_sub x)).add
      ((hg.differentiable (by norm_num) (y+0)).hasDerivAt.comp 0
        ((hasDerivAt_id (0 : ℝ)).const_add y))).deriv
    change deriv V 0 = _ at h
    simpa [m,sub_eq_add_neg,add_comm] using h
  have reg : ContDiffOn ℝ 1 (deriv V) (Icc 0 1) := (smooth.deriv' (n := 1)).contDiffOn
  obtain ⟨K,lip⟩ := reg.exists_lipschitzOnWith (by decide) (convex_Icc _ _) isCompact_Icc
  refine ⟨K,K.coe_nonneg,fun s hs => ?_⟩
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope V (deriv V) hs.1
    diff.continuous.continuousOn (fun u _ => (diff u).hasDerivAt)
  rw [sub_zero, eq_div_iff hs.1.ne'] at eq
  have b := lip.dist_le_mul u ⟨hu.1.le,hu.2.le.trans hs.2⟩ 0 (by simp)
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hu.1, slope] at b
  have bound : |V s - V 0 - s*m| ≤ K*s^2 := by
    rw [← eq, mul_comm s m, ← sub_mul, abs_mul, abs_of_pos hs.1, pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (b.trans (mul_le_mul_of_nonneg_left hu.2.le K.coe_nonneg)) hs.1.le
  refine ⟨by ring,bound,fun _ small => ?_⟩
  have h := (lt_div_iff₀ (by positivity : 0 < (K : ℝ)+1)).mp small
  nlinarith [(abs_le.mp bound).1, mul_lt_mul_of_pos_left h hs.1]

variable {X U : Type*} (f : X → U → X) (C F : Set X) (allowed : X → U → Prop)

def Plan : X → List U → Prop
  | x, [] => x ∈ C ∧ x ∈ F
  | x, u :: us => x ∈ C ∧ allowed x u ∧ Plan (f x u) us

/-- 10.6. Conserver la queue du plan et ajouter la commande terminale. -/
theorem shift (κ : X → U) (safe : F ⊆ C)
    (terminal : ∀ x ∈ F, allowed x (κ x) ∧ f x (κ x) ∈ F)
    {x : X} {u : U} {us : List U} (h : Plan f C F allowed x (u :: us)) :
    ∃ v, Plan f C F allowed (f x u) (us ++ [v]) ∧ (us ++ [v]).length = (u :: us).length := by
  have extend (xs : List U) : ∀ z, Plan f C F allowed z xs →
      ∃ v, Plan f C F allowed z (xs ++ [v]) := by
    induction xs with
    | nil =>
      intro z hz
      obtain ⟨ok,stay⟩ := terminal z hz.2
      exact ⟨κ z,hz.1,ok,safe stay,stay⟩
    | cons w ws ih =>
      intro z hz
      obtain ⟨v,hv⟩ := ih _ hz.2.2
      exact ⟨v,hz.1,hz.2.1,hv⟩
  obtain ⟨v,hv⟩ := extend us _ h.2.2
  exact ⟨v,hv,by simp⟩

end TST.SafeControl
