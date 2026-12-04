module

public import TSTGaussian

@[expose] public section
noncomputable section
namespace TST.GaussianCoupling
open MeasureTheory ProbabilityTheory Matrix GaussianModel

local notation "γ" => gaussianReal 0 1

/-- 15.3. Les trois couplages du manuscrit ont les mêmes marginales et des
covariances respectives 1, −1 et 0. -/
theorem three_couplings :
    let plus := (γ).map (fun x : ℝ => (x,x))
    let minus := (γ).map (fun x : ℝ => (x,-x))
    let indep := (γ).prod γ
    (∀ P ∈ [plus, minus, indep], (P : Measure (ℝ × ℝ)).fst = γ ∧ P.snd = γ) ∧
    covariance Prod.fst Prod.snd plus = 1 ∧ covariance Prod.fst Prod.snd minus = -1 ∧
    covariance Prod.fst Prod.snd indep = 0 := by
  dsimp only
  have self : covariance id id γ = 1 := by
    rw [covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
    rfl
  constructor
  · intro P hP
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨(Measure.fst_map_prodMk measurable_id measurable_id).trans Measure.map_id,
        (Measure.snd_map_prodMk measurable_id measurable_id).trans Measure.map_id⟩
    · exact ⟨(Measure.fst_map_prodMk measurable_id measurable_neg).trans Measure.map_id,
        (Measure.snd_map_prodMk measurable_id measurable_neg).trans (by simp [gaussianReal_map_neg])⟩
    · exact ⟨Measure.fst_prod, Measure.snd_prod⟩
  refine ⟨?_, ?_, covariance_fst_snd_prod (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)⟩
  · rw [covariance_map_fun (X := Prod.fst) (Y := Prod.snd) (Z := fun x : ℝ => (x,x))
      (by fun_prop) (by fun_prop) (by fun_prop)]
    exact self
  · rw [covariance_map_fun (X := Prod.fst) (Y := Prod.snd) (Z := fun x : ℝ => (x,-x))
      (by fun_prop) (by fun_prop) (by fun_prop)]
    change covariance id (-id) γ = -1
    rw [covariance_neg_right, self]

def correlationMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1, r; r, 1]

private theorem correlation_pos {r : ℝ} (hr : |r| < 1) : (correlationMatrix r).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have coeff : 0 < 1 - r^2 := by
      obtain ⟨lo, hi⟩ := abs_lt.mp hr
      nlinarith [mul_pos (sub_pos.mpr hi) (show 0 < 1 + r by linarith)]
    have form : star x ⬝ᵥ (correlationMatrix r *ᵥ x) =
        (x 0 + r * x 1)^2 + (1 - r^2) * (x 1)^2 := by
      simp [dotProduct, mulVec, Fin.sum_univ_two, correlationMatrix]
      ring
    rw [form]
    by_cases h : x 1 = 0
    · have h0 : x 0 ≠ 0 := fun z => hx (by ext i; fin_cases i <;> assumption)
      simpa [h] using sq_pos_of_ne_zero h0
    · positivity

def correlated (r : ℝ) : Measure (Space 2) :=
  multivariateGaussian 0 (correlationMatrix r)

/-- Pour toute corrélation intérieure, les deux marginales sont normales standard
et la covariance croisée identifie le paramètre. -/
theorem marginals_covariance {r : ℝ} (hr : |r| < 1) :
    (∀ i : Fin 2, (correlated r).map (fun x => x i) = γ) ∧
    covariance (fun x => x 0) (fun x => x 1) (correlated r) = r := by
  have pos := (correlation_pos hr).posSemidef
  constructor
  · intro i
    have h := (measurePreserving_eval_multivariateGaussian (μ := 0) (i := i) pos).map_eq
    fin_cases i <;> simpa [correlated, correlationMatrix] using h
  · exact covariance_eval_multivariateGaussian pos 0 1

theorem distinct_laws {r s : ℝ} (hr : |r| < 1) (hs : |s| < 1) (hne : r ≠ s) :
    correlated r ≠ correlated s := by
  intro eqn
  apply hne
  rw [← (marginals_covariance hr).2, eqn, (marginals_covariance hs).2]

theorem positive_density {r : ℝ} (hr : |r| < 1) :
    ∃ p : Space 2 → ℝ, (∀ x, 0 < p x) ∧
      correlated r = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
  obtain ⟨L, law_eq, _⟩ := gaussian_factor 0 _ (correlation_pos hr)
  refine ⟨_, ?_, law_eq.symm.trans (density L 0)⟩
  intro x
  apply mul_pos (abs_pos.mpr (inv_ne_zero L.toLinearEquiv.isUnit_det'.ne_zero))
  unfold shape productPDF
  exact Finset.prod_pos fun i _ => gaussianPDFReal_pos 0 1 _ one_ne_zero

end TST.GaussianCoupling
