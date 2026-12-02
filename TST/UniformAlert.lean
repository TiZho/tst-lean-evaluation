module

public import TST.ContractionError
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

@[expose] public section
namespace TST.UniformAlert
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  (F : Filtration ℕ m)

/-- 8.7. L'indice i désigne l'incrément entre i et i+1. -/
noncomputable def capital (X V : ℕ → Ω → ℝ) (l : ℝ) (n : ℕ) (ω : Ω) :=
  Real.exp (l * ∑ i ∈ Finset.range n, X i ω - l^2/2 * ∑ i ∈ Finset.range n, V i ω)

/-- Localisation du facteur prévisible, qui peut être non borné. -/
private theorem product_integrable (n : ℕ) (B Y P : Ω → ℝ)
    (bm : StronglyMeasurable[F n] B) (iy : Integrable Y μ) (ip : Integrable P μ)
    (bn : ∀ ω, 0 ≤ B ω) (yn : ∀ ω, 0 ≤ Y ω) (pn : ∀ ω, 0 ≤ P ω)
    (bound : B * μ[Y | F n] ≤ᵐ[μ] P) : Integrable (B * Y) μ := by
  let S := fun k : ℕ => {ω | B ω ≤ (k : ℝ)}
  have ms (k) : MeasurableSet[F n] (S k) := measurableSet_le bm.measurable measurable_const
  have cover : AECover μ atTop S :=
    ⟨Eventually.of_forall fun ω => tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (B ω)),
      fun k => F.le n _ (ms k)⟩
  have localBound (k : ℕ) : IntegrableOn (B * Y) (S k) μ ∧
      (∫ ω in S k, (B * Y) ω ∂μ) ≤ ∫ ω, P ω ∂μ := by
    let C := (S k).indicator B
    have cm : StronglyMeasurable[F n] C := bm.indicator (ms k)
    have ci : Integrable (C * Y) μ := iy.bdd_mul (c := k)
      (cm.mono (F.le n)).aestronglyMeasurable (Eventually.of_forall fun ω => by
        by_cases h : ω ∈ S k
        · simpa [C,h,Real.norm_eq_abs,abs_of_nonneg (bn ω)] using (show B ω ≤ k from h)
        · simp [C,h])
    have eq : (S k).indicator (B * Y) = C * Y := by
      ext ω
      by_cases h : ω ∈ S k <;> simp [C,h]
    refine ⟨(integrable_indicator_iff (cover.measurableSet k)).mp (eq.symm ▸ ci),?_⟩
    rw [← integral_indicator (cover.measurableSet k),eq,← integral_condExp (F.le n)]
    apply integral_mono_ae integrable_condExp ip
    filter_upwards [condExp_mul_of_stronglyMeasurable_left cm ci iy,bound] with ω h b
    rw [h]
    by_cases mem : ω ∈ S k
    · simpa [C,mem] using b
    · simpa [C,mem] using pn ω
  exact cover.integrable_of_integral_bounded_of_nonneg_ae _ (fun k => (localBound k).1)
    (Eventually.of_forall fun ω => mul_nonneg (bn ω) (yn ω))
    (Eventually.of_forall fun k => (localBound k).2)

theorem exponential (X V : ℕ → Ω → ℝ) (l : ℝ)
    (adapt : StronglyAdapted F (capital X V l))
    (pred : ∀ n, StronglyMeasurable[F n] (V n))
    (mgf : ∀ n, Integrable (fun ω => Real.exp (l * X n ω)) μ)
    (bound : ∀ n, μ[fun ω => Real.exp (l * X n ω) | F n] ≤ᵐ[μ]
      fun ω => Real.exp (l^2/2 * V n ω)) :
    Supermartingale (capital X V l) F μ := by
  let M := capital X V l
  have step (n : ℕ) (prev : Integrable (M n) μ) : Integrable (M (n+1)) μ ∧
      μ[M (n+1) | F n] ≤ᵐ[μ] M n := by
    unfold M at *
    let B := fun ω => capital X V l n ω * Real.exp (-(l^2/2 * V n ω))
    let Y := fun ω => Real.exp (l * X n ω)
    have bm : StronglyMeasurable[F n] B := (adapt n).mul
      (Real.continuous_exp.comp_stronglyMeasurable ((pred n).const_mul _).neg)
    have eq : capital X V l (n+1) = B * Y := by
      ext ω
      simp only [B,Y,capital,Pi.mul_apply,Finset.sum_range_succ,← Real.exp_add]
      congr 1
      ring
    rw [eq]
    have bn (ω) : 0 ≤ B ω := by unfold B capital; positivity
    have le : B * μ[Y | F n] ≤ᵐ[μ] capital X V l n := by
      filter_upwards [bound n] with ω b
      refine (mul_le_mul_of_nonneg_left b (bn ω)).trans_eq ?_
      simp [B,Real.exp_neg]
    have int := product_integrable μ F n B Y _ bm (mgf n) prev bn
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) le
    exact ⟨int,(condExp_mul_of_stronglyMeasurable_left bm int (mgf n)).le.trans le⟩
  have integrable (n) : Integrable (M n) μ := by
    induction n with
    | zero =>
      have eq : M 0 = fun _ => 1 := by ext; simp [M,capital]
      rw [eq]; exact integrable_const _
    | succ n ih => exact (step n ih).1
  exact supermartingale_nat adapt integrable (fun n => (step n (integrable n)).2)

/-- Inégalité de Ville. Le capital encore en jeu et le seuil payé aux
premiers franchissements ont une somme moyenne au plus égale à un. -/
theorem ville (M : ℕ → Ω → ℝ) (sm : Supermartingale M F μ)
    (nn : ∀ n ω, 0 ≤ M n ω) (init : ∀ ω, M 0 ω = 1) (δ : ℝ) (hp : 0 < δ) :
    μ {ω | ∃ n, 1/δ ≤ M n ω} ≤ ENNReal.ofReal δ := by
  let S := fun n : ℕ => {ω | ∃ k < n, 1/δ ≤ M k ω}
  have mono : Monotone S := by
    rintro n j h ω ⟨k,hk,b⟩
    exact ⟨k,hk.trans_le h,b⟩
  have meas (n) : MeasurableSet[F n] (S (n+1)) := by
    have eq : S (n+1) = ⋃ k : Fin (n+1), {ω | 1/δ ≤ M k ω} := by
      ext ω
      simp only [S,mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨k,h,b⟩ => ⟨⟨k,h⟩,b⟩,fun ⟨k,b⟩ => ⟨k,k.isLt,b⟩⟩
    rw [eq]
    exact MeasurableSet.iUnion fun k => measurableSet_le measurable_const
      ((sm.stronglyMeasurable k.val).measurable.le (F.mono (Nat.lt_succ_iff.mp k.isLt)))
  have empty : S 0 = ∅ := by ext; simp [S]
  have ms (n) : MeasurableSet (S n) := by
    cases n with
    | zero => simp [empty]
    | succ n => exact F.le n _ (meas n)
  have budget (n) : μ.real (S n) * (1/δ) + (∫ ω in (S n)ᶜ, M n ω ∂μ) ≤ 1 := by
    induction n with
    | zero => simp [empty,init]
    | succ n ih =>
      let D := S (n+1) \ S n
      have md : MeasurableSet D := (ms _).diff (ms _)
      have sub := mono (Nat.le_succ n)
      have split : (S n)ᶜ = (S (n+1))ᶜ ∪ D := by ext; simp [D]; grind
      have dis : Disjoint (S (n+1))ᶜ D := Set.disjoint_left.mpr fun _ h k => h k.1
      have mass : μ.real (S (n+1)) = μ.real (S n) + μ.real D := by
        rw [← measureReal_union (Set.disjoint_left.mpr (fun _ h k => k.2 h) : Disjoint (S n) D) md]
        congr 1
        ext; simp [D]; grind
      have pay : μ.real D * (1/δ) ≤ ∫ ω in D, M n ω ∂μ := by
        have h := setIntegral_mono_on (integrable_const (1/δ)).integrableOn
          (sm.integrable n).integrableOn md (by
            rintro ω ⟨⟨k,hk,b⟩,no⟩
            have eq : k = n := by
              by_contra ne
              exact no ⟨k,by omega,b⟩
            simpa [eq] using b)
        simpa using h
      have step := sm.setIntegral_le (Nat.le_succ n) (meas n).compl
      rw [split,setIntegral_union dis md (sm.integrable n).integrableOn
        (sm.integrable n).integrableOn] at ih
      rw [mass,add_mul]
      linarith
  have eq : {ω | ∃ n, 1/δ ≤ M n ω} = ⋃ n, S n := by
    ext ω
    simp only [mem_ofPred_eq,mem_iUnion,S]
    exact ⟨fun ⟨n,b⟩ => ⟨n+1,n,Nat.lt_succ_self n,b⟩,fun ⟨_,n,_,b⟩ => ⟨n,b⟩⟩
  rw [eq]
  apply le_of_tendsto (tendsto_measure_iUnion_atTop mono)
  apply Eventually.of_forall
  intro n
  have b := budget n
  have nonneg : 0 ≤ ∫ ω in (S n)ᶜ, M n ω ∂μ := integral_nonneg (nn n)
  have r : μ.real (S n) ≤ δ := by
    rw [one_div,← div_eq_mul_inv] at b
    simpa using (div_le_iff₀ hp).mp (show μ.real (S n)/δ ≤ 1 by linarith)
  simpa [Measure.real] using ENNReal.ofReal_le_ofReal r

theorem alert (X V : ℕ → Ω → ℝ) (l δ : ℝ) (hp : 0 < δ)
    (adapt : StronglyAdapted F (capital X V l))
    (pred : ∀ n, StronglyMeasurable[F n] (V n))
    (mgf : ∀ n, Integrable (fun ω => Real.exp (l * X n ω)) μ)
    (bound : ∀ n, μ[fun ω => Real.exp (l * X n ω) | F n] ≤ᵐ[μ]
      fun ω => Real.exp (l^2/2 * V n ω)) :
    μ {ω | ∃ n, 1/δ ≤ capital X V l n ω} ≤ ENNReal.ofReal δ :=
  ville μ F _ (exponential μ F X V l adapt pred mgf bound)
    (fun _ _ => (Real.exp_pos _).le) (by simp [capital]) δ hp

end TST.UniformAlert
