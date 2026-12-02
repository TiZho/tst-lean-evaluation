module

public import TST.ContractionError

@[expose] public section
namespace TST.DynamicIdentification
open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology

variable {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- 11.1. Même champ pour toute commande, sortie conjuguée multipliée par a. -/
theorem scale [CompleteSpace E] [CompleteSpace U] (H : E → ℝ) (x τ : E)
    (grad : HasGradientAt H τ x) (J R : E →L[ℝ] E) (G : U →L[ℝ] E) (u : U)
    (a : ℝ) (pos : 0 < a) :
    HasGradientAt (fun z => a * H z) (a • τ) x ∧
    (a⁻¹ • J) (a • τ) - (a⁻¹ • R) (a • τ) + G u = J τ - R τ + G u ∧
    G.adjoint (a • τ) = a • G.adjoint τ := by
  refine ⟨?_, by simp [smul_smul,pos.ne'], map_smul _ _ _⟩
  change HasFDerivAt _ (InnerProductSpace.toDual ℝ E (a • τ)) x
  rw [map_smul]
  exact grad.hasFDerivAt.const_mul a

/-- 11.6. Les champs incorporent les entrées correspondantes. L'unicité
est formulée dans l'horloge de référence. -/
theorem dilation (ψ : E → U) (D : E → E →L[ℝ] U) (x : ℝ → E) (y : ℝ → U)
    (F : ℝ → E → E) (G : ℝ → U → U) (a T : ℝ) (pos : 0 < a)
    (dx : ∀ t ∈ Icc 0 T, HasDerivAt x (F t (x t)) t)
    (dy : ∀ s ∈ Icc 0 (a*T), HasDerivAt y (G s (y s)) s)
    (proj : ∀ z, HasFDerivAt ψ (D z) z)
    (eq : ∀ t ∈ Icc 0 T, D (x t) (F t (x t)) = a • G (a*t) (ψ (x t)))
    (init : y 0 = ψ (x 0))
    (unique : ∀ v w : ℝ → U, v 0 = w 0 →
      (∀ t ∈ Icc 0 T, HasDerivAt v (a • G (a*t) (v t)) t) →
      (∀ t ∈ Icc 0 T, HasDerivAt w (a • G (a*t) (w t)) t) → EqOn v w (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, y (a*t) = ψ (x t) := by
  apply unique (fun t => y (a*t)) (ψ ∘ x) (by simpa using init)
  · intro t ht
    have mem : a*t ∈ Icc 0 (a*T) :=
      ⟨mul_nonneg pos.le ht.1, mul_le_mul_of_nonneg_left ht.2 pos.le⟩
    simpa [Function.comp_def] using (dy _ mem).scomp t ((hasDerivAt_id t).const_mul a)
  · intro t ht
    rw [Function.comp_apply, ← eq t ht]
    exact (proj _).comp_hasDerivAt t (dx t ht)

theorem event_time (P Q : ℝ → Prop) (a t : ℝ) (pos : 0 < a)
    (same : ∀ s ∈ Icc 0 t, P s ↔ Q (a*s)) (ht : 0 ≤ t) (event : P t)
    (first : ∀ s ∈ Ico 0 t, ¬ P s) : Q (a*t) ∧ ∀ s ∈ Ico 0 (a*t), ¬ Q s := by
  refine ⟨(same t ⟨ht,le_rfl⟩).mp event, fun s hs hit => ?_⟩
  have mem : s/a ∈ Ico 0 t := ⟨div_nonneg hs.1 pos.le,(div_lt_iff₀ pos).mpr (by linarith [hs.2])⟩
  apply first _ mem
  apply (same _ (Ico_subset_Icc_self mem)).mpr
  rwa [mul_div_cancel₀ _ pos.ne']

end TST.DynamicIdentification
