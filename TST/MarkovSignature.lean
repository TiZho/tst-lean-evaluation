module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section
noncomputable section
namespace TST

/-- A discrete linear realization. The state spaces of two realizations may
differ, but their input and output spaces must agree. -/
structure LinearSystem (X U Y : Type*) [AddCommGroup X] [Module ℝ X]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y] where
  A : Module.End ℝ X
  B : U →ₗ[ℝ] X
  C : X →ₗ[ℝ] Y
  D : U →ₗ[ℝ] Y

namespace LinearSystem
open Module

variable {X Z U Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]

/-- Cayley–Hamilton for a single orbit. This also covers zero-dimensional states. -/
theorem orbit_mem [FiniteDimensional ℝ X] (A : End ℝ X) (x : X) (P : Submodule ℝ X)
    (h : ∀ i < finrank ℝ X, (A ^ i) x ∈ P) (k : ℕ) : (A ^ k) x ∈ P := by
  let p := Polynomial.X ^ k %ₘ A.charpoly
  rw [A.pow_eq_aeval_mod_charpoly k]
  change (Polynomial.aeval A p) x ∈ P
  by_cases zero : p = 0
  · simp [zero]
  have deg : p.natDegree < finrank ℝ X := by
    rw [← A.charpoly_natDegree]
    exact Polynomial.natDegree_lt_natDegree zero
      (Polynomial.degree_modByMonic_lt _ A.charpoly_monic)
  rw [Polynomial.aeval_eq_sum_range' deg, LinearMap.sum_apply]
  exact P.sum_mem fun i hi => P.smul_mem _ (h i (Finset.mem_range.mp hi))

variable (M : LinearSystem X U Y) (N : LinearSystem Z U Y)

def state (u : ℕ → U) : ℕ → X
  | 0 => 0
  | t+1 => M.A (state u t) + M.B (u t)

def output (u : ℕ → U) (t : ℕ) := M.C (M.state u t) + M.D (u t)

def Equivalent : Prop := M.output = N.output

def markov (k : ℕ) : U →ₗ[ℝ] Y := M.C.comp ((M.A ^ k).comp M.B)

theorem markov_apply (k : ℕ) (u : U) : M.markov k u = M.C ((M.A ^ k) (M.B u)) := rfl

def impulse (v : U) (t : ℕ) : U := if t = 0 then v else 0

theorem impulse_state (v : U) (k : ℕ) :
    M.state (impulse v) (k+1) = (M.A ^ k) (M.B v) := by
  induction k with
  | zero => simp [state, impulse]
  | succ k ih =>
    rw [state, ih, pow_succ', mul_apply_eq_comp]
    simp [impulse]

theorem impulse_response (v : U) :
    M.output (impulse v) 0 = M.D v ∧
    ∀ k, M.output (impulse v) (k+1) = M.markov k v := by
  constructor
  · simp [output, state, impulse]
  · intro k
    rw [output, impulse_state, markov_apply]
    simp [impulse]

/-- Equality of impulse responses determines the response to any input.
The induction tracks every future free output of the current state. -/
theorem equivalent_iff_markov :
    M.Equivalent N ↔ M.D = N.D ∧ ∀ k, M.markov k = N.markov k := by
  constructor
  · intro h
    change M.output = N.output at h
    constructor
    · ext v
      rw [← (M.impulse_response v).1, h, (N.impulse_response v).1]
    · intro k
      ext v
      rw [← (M.impulse_response v).2, h, (N.impulse_response v).2]
  · rintro ⟨direct, params⟩
    funext u t
    have free (k : ℕ) :
        M.C ((M.A ^ k) (M.state u t)) = N.C ((N.A ^ k) (N.state u t)) := by
      induction t generalizing k with
      | zero => simp [state]
      | succ t ih =>
        rw [state, state, map_add, map_add (N.A ^ k), map_add, map_add N.C]
        have prev := ih (k+1)
        rw [pow_succ, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp] at prev
        exact congrArg₂ (· + ·) prev (LinearMap.congr_fun (params k) (u t))
    have current := free 0
    simpa [output, direct] using congrArg (· + N.D (u t)) current

private theorem pair_power (x : X) (z : Z) (k : ℕ) :
    ((M.A.prodMap N.A) ^ k) (x,z) = ((M.A ^ k) x, (N.A ^ k) z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, ih]
    rfl

/-- Theorem 26.3. Apply Cayley–Hamilton to the paired dynamics and the
kernel of the output difference. The direct term is checked separately. -/
theorem finite_markov [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] :
    M.Equivalent N ↔ M.D = N.D ∧
      ∀ k < finrank ℝ X + finrank ℝ Z, M.markov k = N.markov k := by
  rw [equivalent_iff_markov]
  refine ⟨fun h => ⟨h.1, fun k _ => h.2 k⟩, ?_⟩
  rintro ⟨direct, params⟩
  refine ⟨direct, fun k => ?_⟩
  ext v
  let diff : X × Z →ₗ[ℝ] Y := M.C.comp (LinearMap.fst ℝ X Z) - N.C.comp (LinearMap.snd ℝ X Z)
  have eq (i : ℕ) : ((M.A.prodMap N.A) ^ i) (M.B v, N.B v) ∈ LinearMap.ker diff ↔
      M.markov i v = N.markov i v := by
    rw [pair_power, LinearMap.mem_ker]
    exact sub_eq_zero
  apply (eq k).mp
  refine orbit_mem _ _ _ (fun i hi => (eq i).mpr ?_) k
  rw [Module.finrank_prod] at hi
  rw [params i hi]

end LinearSystem
end TST
