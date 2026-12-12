module

public import TST.Transport
public import TST.RelativeDissipation

@[expose] public section
noncomputable section
namespace TST.JKO
open MeasureTheory GaussianModel RelativeDissipation
open scoped ENNReal

variable {S : Type*} (F : S → ℝ≥0∞) (cost : S → S → ℝ≥0∞) (h : ℝ)

/-- The extended-valued objective also covers singular laws. -/
def objective (old q : S) := F q + cost q old / (2 * ENNReal.ofReal h)

/-- Proposition 22.3. Compare with the stationary competitor.
The inequality itself also holds if the initial energy is infinite. -/
theorem dissipation {old next : S} {domain : Set S} (self : cost old old = 0)
    (ok : old ∈ domain) (opt : IsMinOn (objective F cost h old) domain next) :
    F next + cost next old / (2 * ENNReal.ofReal h) ≤ F old := by
  simpa only [objective, self, ENNReal.zero_div, add_zero] using isMinOn_iff.mp opt old ok

/-- Keeping the terminal energy gives a stronger bound than the
displacement budget alone, without any subtraction of infinities. -/
theorem cumulative {domain : Set S} (q : ℕ → S) (self : ∀ x, cost x x = 0)
    (ok : ∀ k, q k ∈ domain)
    (opt : ∀ k, IsMinOn (objective F cost h (q k)) domain (q (k+1))) (n : ℕ) :
    F (q n) + ∑ k ∈ Finset.range n, cost (q (k+1)) (q k) / (2 * ENNReal.ofReal h)
      ≤ F (q 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_comm (∑ _ ∈ _, _), ← add_assoc]
    exact (add_le_add_left (dissipation F cost h (self _) (ok n) (opt n)) _).trans ih

section Laws
variable {d : ℕ} (G : Matrix (Fin d) (Fin d) ℝ) (p : Measure (Space d))

/-- The actual KL and weighted transport costs from chapters 16 and 22.
The domain can be restricted to the laws allowed by the model. -/
theorem transport_budget {domain : Set (Measure (Space d))} (q : ℕ → Measure (Space d))
    (ok : ∀ k, q k ∈ domain)
    (opt : ∀ k, IsMinOn (objective (fun r => tension r p) (Transport.squared G) h (q k))
      domain (q (k+1))) (n : ℕ) :
    (∑ k ∈ Finset.range n,
      Transport.squared G (q (k+1)) (q k) / (2 * ENNReal.ofReal h)) ≤ tension (q 0) p := by
  exact le_trans le_add_self
    (cumulative (fun r => tension r p) (Transport.squared G) h q
      (Transport.squared_self G) ok opt n)

end Laws
end TST.JKO
