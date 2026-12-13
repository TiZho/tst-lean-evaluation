module

public import TST.Cascade

@[expose] public section
noncomputable section
namespace TST.Parent

section Loop
variable {W P U Y O : Type*}

/-- W is the external excitation. A candidate parent trajectory P includes
its own state and the interface history, under the fixed initialization.
The parent's equations have access to the component only through Y. -/
structure Loop (W P U Y O : Type*) where
  input : W → P → U
  equations : W → P → Y → Prop
  read : W → P → Y → O

variable (L : Loop W P U Y O) {A B : U → Y} {envelope : Set U}

def Solves (R : U → Y) (w : W) (p : P) :=
  L.equations w p (R (L.input w p))

def observable (R : U → Y) (w : W) (p : P) :=
  L.read w p (R (L.input w p))

/-- Even in a multivalued loop the admissible solution sets agree. -/
theorem admissible_solutions (eq : Set.EqOn A B envelope) (w : W) :
    {p | L.input w p ∈ envelope ∧ Solves L A w p} =
    {p | L.input w p ∈ envelope ∧ Solves L B w p} := by
  ext p
  simp only [Set.mem_ofPred_eq, Solves]
  exact and_congr_right fun h => by rw [eq h]

/-- Theorem 27.1. The source solution can be replayed in the second loop.
Only uniqueness in the destination and admissibility of the source input
are needed once the two trajectories have been supplied. -/
theorem replacement (eq : Set.EqOn A B envelope) (p q : W → P)
    (left : ∀ w, Solves L A w (p w)) (right : ∀ w, Solves L B w (q w))
    (inside : ∀ w, L.input w (p w) ∈ envelope)
    (unique : ∀ w, ∃! r, Solves L B w r) :
    p = q ∧ (fun w => observable L A w (p w)) = (fun w => observable L B w (q w)) := by
  have same : p = q := by
    funext w
    have replay : Solves L B w (p w) := by
      unfold Solves
      rw [← eq (inside w)]
      exact left w
    exact (unique w).unique replay (right w)
  subst q
  exact ⟨rfl, funext fun w => congrArg (L.read w (p w)) (eq (inside w))⟩

/-- A memoryless identity feedback has multiple solutions even when the
component is unchanged. -/
theorem multiple_solutions :
    let L : Loop Unit Bool Bool Bool Bool :=
      ⟨fun _ p => p, fun _ p y => p = y, fun _ _ y => y⟩
    Solves L id () false ∧ Solves L id () true ∧
    observable L id () false ≠ observable L id () true :=
  ⟨rfl, rfl, Bool.false_ne_true⟩

end Loop

section Discrete
variable {U Y : Type*}

/-- A component can depend on the current input. The parent supplies the
next input using only earlier outputs, for a fixed external excitation. -/
def CausalOn (R : (ℕ → U) → ℕ → Y) (D : Set (ℕ → U)) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, ∀ n, (∀ k ≤ n, u k = v k) → R u n = R v n

def StrictParent (P : (ℕ → Y) → ℕ → U) : Prop :=
  ∀ y z n, (∀ k < n, y k = z k) → P y n = P z n

theorem discrete_replacement {A B : (ℕ → U) → ℕ → Y} {D : Set (ℕ → U)}
    {P : (ℕ → Y) → ℕ → U} (eq : Set.EqOn A B D) (causal : CausalOn B D)
    (strict : StrictParent P) {u v : ℕ → U} (hu : u ∈ D) (hv : v ∈ D)
    (left : u = P (A u)) (right : v = P (B v)) : u = v ∧ A u = B v := by
  have inputs : u = v := by
    funext n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      refine (congrFun left n).trans ((strict _ _ n ?_).trans (congrFun right n).symm)
      intro k hk
      rw [eq hu]
      exact causal u hu v hv k fun j hj => ih j (hj.trans_lt hk)
  exact ⟨inputs, (eq hu).trans (congrArg B inputs)⟩

end Discrete

section Gain
open Matrix GraphSpectrum Cascade
variable {I T : Type*} [Fintype I]

/-- Entrywise gains, not a scalar aggregate across channels. -/
def interaction (g : I → ℝ) (L : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => g i * L i j

omit [Fintype I] in
theorem interaction_nonnegative {g : I → ℝ} {L : Matrix I I ℝ}
    (hg : 0 ≤ g) (hL : Nonnegative L) : Nonnegative (interaction g L) :=
  fun i j => mul_nonneg (hg i) (hL i j)

variable {U Y : I → Type*} [∀ i, PseudoMetricSpace (U i)] [∀ i, PseudoMetricSpace (Y i)]

/-- Time is restricted to the declared horizon. Input spaces can themselves
be spaces of signals. -/
def error (A B : ∀ i, U i → T → Y i) (u v : ∀ i, U i) (i : I) : ℝ :=
  ⨆ t, dist (A i (u i) t) (B i (v i) t)

variable [Nonempty T] {A B : ∀ i, U i → T → Y i} {u v : ∀ i, U i}
  {ε g : I → ℝ} {L : Matrix I I ℝ}

/-- Insert B at the input of A before invoking the incremental gain of B. -/
theorem error_inequality (hg : 0 ≤ g)
    (budget : ∀ i t, dist (A i (u i) t) (B i (u i) t) ≤ ε i)
    (gain : ∀ i t, dist (B i (u i) t) (B i (v i) t) ≤ g i * dist (u i) (v i))
    (link : ∀ i, dist (u i) (v i) ≤ (L *ᵥ error A B u v) i) :
    error A B u v ≤ ε + interaction g L *ᵥ error A B u v := by
  intro i
  apply ciSup_le
  intro t
  refine (dist_triangle _ (B i (u i) t) _).trans
    ((add_le_add (budget i t) ((gain i t).trans
      (mul_le_mul_of_nonneg_left (link i) (hg i)))).trans_eq ?_)
  simp only [Pi.add_apply, mulVec, dotProduct, interaction, Matrix.of_apply,
    Finset.mul_sum, mul_assoc]

variable [DecidableEq I]

/-- Theorem 27.2. The real error vector is finite. The spectral hypothesis
provides a positive inverse, without asserting existence of the trajectories. -/
theorem resolvent_budget {M : Matrix I I ℝ} {e : I → ℝ} (pos : Nonnegative M)
    (stable : radius M < 1) (bound : e ≤ ε + M *ᵥ e) : e ≤ (1 - M)⁻¹ *ᵥ ε :=
  load_bound pos stable (by rw [add_comm]; exact bound)

theorem network_budget (hg : 0 ≤ g) (hl : Nonnegative L)
    (budget : ∀ i t, dist (A i (u i) t) (B i (u i) t) ≤ ε i)
    (gain : ∀ i t, dist (B i (u i) t) (B i (v i) t) ≤ g i * dist (u i) (v i))
    (link : ∀ i, dist (u i) (v i) ≤ (L *ᵥ error A B u v) i)
    (stable : radius (interaction g L) < 1) :
    error A B u v ≤ (1 - interaction g L)⁻¹ *ᵥ ε :=
  resolvent_budget (interaction_nonnegative hg hl) stable (error_inequality hg budget gain link)

omit [Nonempty T] in
theorem parent_guard {M : Matrix I I ℝ} {e a : I → ℝ} (pos : Nonnegative M)
    (stable : radius M < 1) (bound : e ≤ ε + M *ᵥ e) (weights : 0 ≤ a)
    (nominal actual : T → ℝ) (lip : ∀ t, |nominal t - actual t| ≤ a ⬝ᵥ e)
    (margin : ∀ t, a ⬝ᵥ ((1 - M)⁻¹ *ᵥ ε) < nominal t) : ∀ t, 0 < actual t := by
  have le := resolvent_budget pos stable bound
  have total : a ⬝ᵥ e ≤ a ⬝ᵥ ((1 - M)⁻¹ *ᵥ ε) :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le i) (weights i)
  intro t
  exact (sub_lt_self_iff _).mp ((abs_le.mp (lip t)).2.trans_lt (total.trans_lt (margin t)))

omit [Fintype I] [DecidableEq I] [Nonempty T] in
/-- The same-input and incremental estimates ensure that the supremum
is finite, so it actually dominates each instantaneous output distance. -/
theorem pointwise_error
    (budget : ∀ i t, dist (A i (u i) t) (B i (u i) t) ≤ ε i)
    (gain : ∀ i t, dist (B i (u i) t) (B i (v i) t) ≤ g i * dist (u i) (v i))
    (i : I) (t : T) : dist (A i (u i) t) (B i (v i) t) ≤ error A B u v i := by
  apply le_ciSup (f := fun t => dist (A i (u i) t) (B i (v i) t)) _ t
  refine ⟨ε i + g i * dist (u i) (v i), ?_⟩
  rintro _ ⟨s, rfl⟩
  exact (dist_triangle _ (B i (u i) s) _).trans (add_le_add (budget i s) (gain i s))

/-- End-to-end safety from the local component assumptions. -/
theorem network_guard (hg : 0 ≤ g) (hl : Nonnegative L)
    (budget : ∀ i t, dist (A i (u i) t) (B i (u i) t) ≤ ε i)
    (gain : ∀ i t, dist (B i (u i) t) (B i (v i) t) ≤ g i * dist (u i) (v i))
    (link : ∀ i, dist (u i) (v i) ≤ (L *ᵥ error A B u v) i)
    (stable : radius (interaction g L) < 1)
    {a : I → ℝ} (weights : 0 ≤ a) (nominal actual : T → ℝ)
    (lip : ∀ t, |nominal t - actual t| ≤ ∑ i, a i * dist (A i (u i) t) (B i (v i) t))
    (margin : ∀ t, a ⬝ᵥ ((1 - interaction g L)⁻¹ *ᵥ ε) < nominal t) : ∀ t, 0 < actual t := by
  apply parent_guard (interaction_nonnegative hg hl) stable
    (error_inequality hg budget gain link) weights nominal actual _ margin
  exact fun t => (lip t).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pointwise_error budget gain i t) (weights i))

theorem acyclic_budget {M : Matrix I I ℝ} {e : I → ℝ} (pos : Nonnegative M)
    (acyclic : ∀ i j, M i j ≠ 0 → ¬ Reach M i j) (bound : e ≤ ε + M *ᵥ e) :
    e ≤ ∑ k ∈ Finset.range (Fintype.card I), (M ^ k) *ᵥ ε :=
  dag_propagation M pos acyclic e ε (by rw [add_comm]; exact bound)

/-- A scalar loop strictly below unit gain can attain any prescribed
amplification factor r > 1, even for arbitrarily small positive budgets. -/
theorem scalar_amplification {r ε : ℝ} (hr : 1 < r) (he : 0 < ε) :
    let m := 1 - 1/r
    0 < m ∧ m < 1 ∧ ε < r*ε ∧ ∀ x : ℝ, x = ε + m*x ↔ x = r*ε := by
  have pos : 0 < r := by linarith
  refine ⟨sub_pos.mpr ((div_lt_iff₀ pos).mpr (by simpa using hr)),
    sub_lt_self _ (one_div_pos.mpr pos), by nlinarith, fun x => ?_⟩
  constructor
  · intro h
    field_simp at h
    linarith
  · rintro rfl
    field_simp
    ring

end Gain
end TST.Parent
