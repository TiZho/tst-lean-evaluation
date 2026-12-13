module

public import TST.Relaxation

@[expose] public section
noncomputable section
namespace TST.Stiffness
open Matrix

variable {I J L H : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype H]
  [DecidableEq J] [DecidableEq L] [DecidableEq H]

/-- §26.5. Boundary coordinates are on the left, internal coordinates on the right. -/
def effective (K : Matrix (I ⊕ J) (I ⊕ J) ℝ) :=
  K.toBlocks₁₁ - K.toBlocks₁₂ * K.toBlocks₂₂⁻¹ * K.toBlocks₂₁

def internalState (K : Matrix (I ⊕ J) (I ⊕ J) ℝ) (x : I → ℝ) :=
  -((K.toBlocks₂₂⁻¹ * K.toBlocks₂₁) *ᵥ x)

/-- Boundary effort computed from the full stiffness at the relaxed state. -/
def response (K : Matrix (I ⊕ J) (I ⊕ J) ℝ) (x : I → ℝ) :=
  (K *ᵥ Sum.elim x (internalState K x)) ∘ Sum.inl

variable {K : Matrix (I ⊕ J) (I ⊕ J) ℝ}

omit [Fintype I] [Fintype J] [DecidableEq J] in
private theorem symmetric_block (pos : K.PosDef) : K.toBlocks₂₁ = K.toBlocks₁₂ᴴ := by
  ext j i
  exact (congrArg (fun M => M (Sum.inr j) (Sum.inl i)) pos.isHermitian.eq).symm

/-- Apply the minimum and positivity statement of 6.8 to any positive block matrix. -/
theorem relaxed_minimum (pos : K.PosDef) :
    (effective K).PosDef ∧ ∀ x y,
      Relaxation.energy (effective K) x ≤ Relaxation.energy K (Sum.elim x y) ∧
      (Relaxation.energy K (Sum.elim x y) = Relaxation.energy (effective K) x ↔
        y = internalState K x) := by
  have blocks := fromBlocks_toBlocks K
  rw [symmetric_block pos] at blocks
  have h := Relaxation.schur K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₂ (by rwa [blocks])
  dsimp only at h
  rw [blocks] at h
  unfold effective internalState
  rw [symmetric_block pos]
  exact ⟨h.1, fun x y => (h.2 x y).2⟩

omit [DecidableEq J] in
private theorem split_force (K : Matrix (I ⊕ J) (I ⊕ J) ℝ) (x : I → ℝ) (y : J → ℝ) :
    K *ᵥ Sum.elim x y = Sum.elim (K.toBlocks₁₁ *ᵥ x + K.toBlocks₁₂ *ᵥ y)
      (K.toBlocks₂₁ *ᵥ x + K.toBlocks₂₂ *ᵥ y) := by
  conv_lhs => rw [← fromBlocks_toBlocks K, fromBlocks_mulVec]
  rfl

/-- Static equilibrium characterizes both the minimizer and its boundary effort. -/
theorem equilibrium_iff (pos : K.PosDef) (x : I → ℝ) (y : J → ℝ) (τ : I → ℝ) :
    K *ᵥ Sum.elim x y = Sum.elim τ 0 ↔
      y = internalState K x ∧ τ = effective K *ᵥ x := by
  have pd : K.toBlocks₂₂.PosDef := pos.submatrix Sum.inr_injective
  have zero : K.toBlocks₂₁ *ᵥ x + K.toBlocks₂₂ *ᵥ internalState K x = 0 := by
    rw [internalState, mulVec_neg, ← mulVec_mulVec, mulVec_mulVec _ K.toBlocks₂₂,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp pd.isUnit), one_mulVec, add_neg_cancel]
  have force : K.toBlocks₁₁ *ᵥ x + K.toBlocks₁₂ *ᵥ internalState K x = effective K *ᵥ x := by
    rw [effective, sub_mulVec, sub_eq_add_neg, internalState, mulVec_neg]
    simp only [← mulVec_mulVec]
  rw [split_force]
  constructor
  · intro eq
    have low : K.toBlocks₂₁ *ᵥ x + K.toBlocks₂₂ *ᵥ y = 0 := congrArg (· ∘ Sum.inr) eq
    have high : K.toBlocks₁₁ *ᵥ x + K.toBlocks₁₂ *ᵥ y = τ := congrArg (· ∘ Sum.inl) eq
    have hy := pd.mulVec_injective (add_left_cancel (low.trans zero.symm))
    rw [hy, force] at high
    exact ⟨hy, high.symm⟩
  · rintro ⟨rfl, rfl⟩
    rw [zero, force]

theorem relaxed_force (pos : K.PosDef) (x : I → ℝ) :
    K *ᵥ Sum.elim x (internalState K x) = Sum.elim (effective K *ᵥ x) 0 :=
  (equilibrium_iff pos _ _ _).mpr ⟨rfl, rfl⟩

theorem response_eq (pos : K.PosDef) (x : I → ℝ) :
    response K x = effective K *ᵥ x := by
  rw [response, relaxed_force pos]
  rfl

/-- The two internal spaces can differ in type and dimension. -/
theorem same_response_iff {P : Matrix (I ⊕ L) (I ⊕ L) ℝ} (pos : K.PosDef) (other : P.PosDef) :
    (∀ x, response K x = response P x) ↔ effective K = effective P := by
  simp only [response_eq pos, response_eq other, Matrix.ext_iff_mulVec]

/-- Group the boundary with the block retained at the first stage.
The equivalence identifies the two internal blocks in the original coordinates. -/
def regroup (I : Type*) (σ : J ⊕ L ≃ H) : (I ⊕ J) ⊕ L ≃ I ⊕ H :=
  (Equiv.sumAssoc I J L).trans (Equiv.sumCongr (Equiv.refl I) σ)

def stagedState (P : Matrix ((I ⊕ J) ⊕ L) ((I ⊕ J) ⊕ L) ℝ) (x : I → ℝ) :=
  let v := Sum.elim x (internalState (effective P) x)
  Sum.elim v (internalState P v)

theorem staged_force {P : Matrix ((I ⊕ J) ⊕ L) ((I ⊕ J) ⊕ L) ℝ}
    (pos : P.PosDef) (x : I → ℝ) :
    P *ᵥ stagedState P x = Sum.elim (Sum.elim (effective (effective P) *ᵥ x) 0) 0 := by
  unfold stagedState
  dsimp only
  rw [relaxed_force pos, relaxed_force (relaxed_minimum pos).1]

/-- Sequential relaxation gives the joint Schur complement and recovers
the same unique full minimizer after undoing the coordinate permutation. -/
theorem staged_eq_joint {M : Matrix (I ⊕ H) (I ⊕ H) ℝ} (pos : M.PosDef) (σ : J ⊕ L ≃ H) :
    let e := regroup I σ
    let P := M.submatrix e e
    effective (effective P) = effective M ∧
    ∀ x, stagedState P x ∘ e.symm = Sum.elim x (internalState M x) := by
  intro e P
  have pp : P.PosDef := pos.submatrix e.injective
  have both (x : I → ℝ) :
      stagedState P x ∘ e.symm = Sum.elim x (internalState M x) ∧
      effective (effective P) *ᵥ x = effective M *ᵥ x := by
    let z := stagedState P x ∘ e.symm
    let τ := effective (effective P) *ᵥ x
    have parts : z = Sum.elim x (z ∘ Sum.inr) := by
      funext i
      cases i <;> rfl
    have full : M *ᵥ z = Sum.elim τ 0 := by
      have h := staged_force pp x
      unfold P at h
      rw [submatrix_mulVec_equiv] at h
      funext i
      obtain ⟨j, rfl⟩ := e.surjective i
      have hj := congrFun h j
      change (M *ᵥ z) (e j) = Sum.elim (Sum.elim τ 0) 0 j at hj
      rw [hj]
      rcases j with (i | j) | l <;> rfl
    rw [parts] at full
    obtain ⟨inner, outer⟩ := (equilibrium_iff pos _ _ _).mp full
    exact ⟨parts.trans (congrArg (Sum.elim x) inner), outer⟩
  exact ⟨Matrix.ext_iff_mulVec.mpr fun x => (both x).2, fun x => (both x).1⟩

/-- Either order of elimination produces exactly the same boundary matrix. -/
theorem elimination_order {M : Matrix (I ⊕ (J ⊕ L)) (I ⊕ (J ⊕ L)) ℝ} (pos : M.PosDef) :
    let first := regroup I (Equiv.refl (J ⊕ L))
    let second := regroup I (Equiv.sumComm L J)
    effective (effective (M.submatrix first first)) =
      effective (effective (M.submatrix second second)) :=
  (staged_eq_joint pos (Equiv.refl (J ⊕ L))).1.trans
    (staged_eq_joint pos (Equiv.sumComm L J)).1.symm

end TST.Stiffness
