module

public import TST.LagIdentification

@[expose] public section
noncomputable section
namespace TST.DiscreteLag
open MeasureTheory ProbabilityTheory Matrix LagIdentification

variable {ι Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
local notation "M" => Matrix ι ι ℝ
local notation "State" => ι → Ω → ℝ

/-- Raw cross moment. The future coordinate labels the row. -/
def moment (Y X : State) : M := fun i j => ∫ ω, Y i ω * X j ω ∂P

private theorem flip (Y X : State) : (moment P Y X)ᵀ = moment P X Y := by
  ext i j
  simp [moment, mul_comm]

theorem cross_eq_moment [IsProbabilityMeasure P] (Y X : State)
    (hy : ∀ i, MemLp (Y i) 2 P) (hx : ∀ i, MemLp (X i) 2 P)
    (center : ∀ j, (∫ ω, X j ω ∂P) = 0) :
    cross P Y X = moment P Y X := by
  ext i j
  rw [cross, covariance_eq_sub (hy i) (hx j), center, mul_zero, sub_zero]
  rfl

variable [Fintype ι]

def residual (A : M) (X Y : State) : State := Y - propagate A X

/-- Normal equations with the residual term retained. -/
theorem residual_moment (A : M) (X Y Z : State)
    (hx : ∀ i, MemLp (X i) 2 P) (hy : ∀ i, MemLp (Y i) 2 P)
    (hz : ∀ i, MemLp (Z i) 2 P) :
    moment P (residual A X Y) Z = moment P Y Z - A * moment P X Z := by
  ext i j
  have int k : Integrable (fun ω => A i k * (X k ω * Z j ω)) P :=
    ((hx k).integrable_mul (hz j)).const_mul _
  have exp (ω : Ω) : residual A X Y i ω * Z j ω =
      Y i ω * Z j ω - ∑ k, A i k * (X k ω * Z j ω) := by
    simp [residual, propagate, Finset.sum_apply, sub_mul, Finset.sum_mul, mul_assoc]
  simp only [moment, exp, Matrix.sub_apply, Matrix.mul_apply]
  have prod : Integrable (fun ω => Y i ω * Z j ω) P := (hy i).integrable_mul (hz j)
  rw [integral_sub prod (integrable_finsetSum Finset.univ fun k _ => int k),
    integral_finsetSum _ (fun k _ => int k)]
  simp only [integral_const_mul]

/-- At one step the exact discrepancy is the raw cross moment of the
innovation and the present state, even for dependent innovations. -/
theorem lag_decomposition (A : M) (X Y e : State)
    (hx : ∀ i, MemLp (X i) 2 P) (hy : ∀ i, MemLp (Y i) 2 P)
    (step : ∀ i, Y i =ᵐ[P] propagate A X i + e i) :
    moment P Y X = A * moment P X X + moment P e X := by
  have eq : moment P (residual A X Y) X = moment P e X := by
    ext i j
    apply integral_congr_ae
    filter_upwards [step i] with ω hω
    simp only [residual, Pi.sub_apply, hω, Pi.add_apply, add_sub_cancel_left]
  rw [residual_moment P A X Y X hx hy hx] at eq
  exact sub_eq_iff_eq_add'.mp eq

variable [DecidableEq ι]

/-- Identification at a single step requires neither stationarity nor
Gaussian noise. The raw moments coincide with covariances for centered X. -/
theorem reconstruct (A : M) (X Y e : State)
    (hx : ∀ i, MemLp (X i) 2 P) (hy : ∀ i, MemLp (Y i) 2 P)
    (step : ∀ i, Y i =ᵐ[P] propagate A X i + e i)
    (orth : moment P e X = 0) (pos : (moment P X X).PosDef) :
    moment P Y X = A * moment P X X ∧ A = moment P Y X * (moment P X X)⁻¹ := by
  have lag := lag_decomposition P A X Y e hx hy step
  rw [orth, add_zero] at lag
  exact ⟨lag, by rw [lag, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp pos.isUnit)]⟩

/-- Proposition 17.4. Only constancy of the marginal second moment is
needed from stationarity. Each equality holds at every discrete time. -/
theorem stationary_identification [IsProbabilityMeasure P] (A S : M)
    (X e : ℕ → State) (sq : ∀ k i, MemLp (X k i) 2 P)
    (center : ∀ k i, (∫ ω, X k i ω ∂P) = 0)
    (stationary : ∀ k, moment P (X k) (X k) = S) (pos : S.PosDef)
    (step : ∀ k i, X (k+1) i =ᵐ[P] propagate A (X k) i + e k i)
    (orth : ∀ k, moment P (e k) (X k) = 0) (k : ℕ) :
    let C₁ := cross P (X (k+1)) (X k)
    C₁ = moment P (X (k+1)) (X k) ∧ C₁ = A * S ∧ A = C₁ * S⁻¹ := by
  have eq := cross_eq_moment P _ _ (sq (k+1)) (sq k) (center k)
  have res := reconstruct P A _ _ _ (sq k) (sq (k+1)) (step k) (orth k)
    (by rw [stationary]; exact pos)
  rw [stationary k] at res
  exact ⟨eq, by rw [eq]; exact res⟩

/-- One-step mean squared prediction error, summed over coordinates. -/
def risk (X Y : State) (A : M) : ℝ :=
  ∫ ω, ∑ i, (residual A X Y i ω)^2 ∂P

omit [DecidableEq ι] in
private theorem risk_trace (X Y : State) (A : M)
    (hx : ∀ i, MemLp (X i) 2 P) (hy : ∀ i, MemLp (Y i) 2 P) :
    risk P X Y A = (moment P (residual A X Y) (residual A X Y)).trace := by
  have int i : Integrable (fun ω => (residual A X Y i ω)^2) P :=
    ((hy i).sub (propagated_lp P A X hx i)).integrable_sq
  rw [risk, integral_finsetSum _ (fun i _ => int i)]
  simp only [trace, diag_apply, moment, sq]

omit [DecidableEq ι] in
private theorem residual_gap (X e : State) (D : M)
    (hx : ∀ i, MemLp (X i) 2 P) (he : ∀ i, MemLp (e i) 2 P)
    (orth : moment P e X = 0) :
    moment P (residual D X e) (residual D X e) =
      moment P e e + D * moment P X X * Dᵀ := by
  have rev : moment P X e = 0 := by rw [← flip, orth, transpose_zero]
  have hr i : MemLp (residual D X e i) 2 P := (he i).sub (propagated_lp P D X hx i)
  have re : moment P (residual D X e) e = moment P e e := by
    rw [residual_moment P D X e e hx he he, rev, mul_zero, sub_zero]
  have rx : moment P (residual D X e) X = -(D * moment P X X) := by
    rw [residual_moment P D X e X hx he hx, orth, zero_sub]
  rw [residual_moment P D X e _ hx he hr, ← flip P _ e, ← flip P _ X, re, rx,
    flip, transpose_neg, transpose_mul, flip, mul_neg, sub_neg_eq_add, Matrix.mul_assoc]

/-- Exact loss increase for any alternative one-step linear predictor. -/
theorem risk_gap (X Y : State) (B : M)
    (hx : ∀ i, MemLp (X i) 2 P) (hy : ∀ i, MemLp (Y i) 2 P)
    (pos : (moment P X X).PosDef) :
    let A := moment P Y X * (moment P X X)⁻¹
    risk P X Y B = risk P X Y A + ((B-A) * moment P X X * (B-A)ᵀ).trace := by
  intro A
  have orth : moment P (residual A X Y) X = 0 := by
    rw [residual_moment P A X Y X hx hy hx]
    unfold A
    rw [nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp pos.isUnit), sub_self]
  have he i : MemLp (residual A X Y i) 2 P := (hy i).sub (propagated_lp P A X hx i)
  have eq : residual B X Y = residual (B-A) X (residual A X Y) := by
    have lin : propagate (B-A) X = propagate B X - propagate A X := by
      funext i
      simp only [propagate, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.sub_apply]
    rw [residual, residual, residual, lin]
    abel
  rw [risk_trace P X Y B hx hy, risk_trace P X Y A hx hy, eq,
    residual_gap P X _ (B-A) hx he orth, trace_add]

omit [DecidableEq ι] in
private theorem strict_penalty {S D : M} (pos : S.PosDef) (hd : D ≠ 0) :
    0 < (D * S * Dᵀ).trace := by
  have diag (i : ι) : (D * S * Dᵀ) i i = star (D i) ⬝ᵥ (S *ᵥ D i) := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply, dotProduct, mulVec]
  have row : ∃ i, D i ≠ 0 := by
    by_contra! h
    exact hd (by ext i j; exact congrFun (h i) j)
  obtain ⟨i, hi⟩ := row
  simp only [trace, diag_apply, diag]
  exact Finset.sum_pos' (fun j _ => pos.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨i, Finset.mem_univ _, pos.dotProduct_mulVec_pos hi⟩

/-- Without structural assumptions, the moment formula still gives the
unique minimizer of mean squared error among linear predictors. -/
theorem best_linear_predictor (X Y : State)
    (hx : ∀ i, MemLp (X i) 2 P) (hy : ∀ i, MemLp (Y i) 2 P)
    (pos : (moment P X X).PosDef) :
    let A := moment P Y X * (moment P X X)⁻¹
    ∀ B : M, B ≠ A → risk P X Y A < risk P X Y B := by
  intro A B h
  have eq := risk_gap P X Y B hx hy pos
  exact lt_of_lt_of_eq (lt_add_of_pos_right _ (strict_penalty pos (sub_ne_zero.mpr h))) eq.symm

end TST.DiscreteLag
