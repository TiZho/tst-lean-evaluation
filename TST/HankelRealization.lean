module

public import TST.MarkovSignature

@[expose] public section
noncomputable section
namespace TST.LinearSystem
open Module

variable {X Z U Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Z] [Module ℝ Z]
  [AddCommGroup U] [Module ℝ U] [AddCommGroup Y] [Module ℝ Y]

variable (M : LinearSystem X U Y) (N : LinearSystem Z U Y)

/-- Free output sequence from one state. -/
def observe : X →ₗ[ℝ] (ℕ → Y) := LinearMap.pi fun i => M.C.comp (M.A ^ i)

theorem observe_apply (x : X) (i : ℕ) : M.observe x i = M.C ((M.A ^ i) x) := rfl

/-- History is indexed by lag, most recent input first. -/
def reach (n : ℕ) : (Fin n → U) →ₗ[ℝ] X where
  toFun v := ∑ j : Fin n, (M.A ^ (j : ℕ)) (M.B (v j))
  map_add' v w := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum]

def truncate (n : ℕ) : (ℕ → Y) →ₗ[ℝ] (Fin n → Y) :=
  LinearMap.pi fun i => LinearMap.proj (i : ℕ)

/-- Block Hankel operator: the column and row factors act on signals,
independently of a choice of bases in the input and output spaces. -/
def hankel (n : ℕ) : (Fin n → U) →ₗ[ℝ] (Fin n → Y) :=
  (truncate n).comp (M.observe.comp (M.reach n))

theorem hankel_blocks (n : ℕ) (v : Fin n → U) (i : Fin n) :
    M.hankel n v i = ∑ j : Fin n, M.markov (i.val + j.val) (v j) := by
  change M.C ((M.A ^ i.val) (∑ j : Fin n, (M.A ^ j.val) (M.B (v j)))) = _
  simp only [map_sum, markov_apply, pow_add, mul_apply_eq_comp]

/-- Any truncation gives a lower bound on the state dimension, even
before it is known that the truncation is long enough to attain it. -/
theorem rank_bound [FiniteDimensional ℝ X] (n : ℕ) :
    finrank ℝ (LinearMap.range (M.hankel n)) ≤ finrank ℝ X := by
  let row := (truncate n).comp M.observe
  change finrank ℝ (LinearMap.range (row.comp (M.reach n))) ≤ _
  exact (Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)).trans row.finrank_range_le

/-- Observable responses of reachable states, identifying states with identical
free futures. Each generator is a full column of the infinite Hankel array. -/
def core : Submodule ℝ (ℕ → Y) :=
  Submodule.span ℝ (Set.range fun p : ℕ × U => M.observe ((M.A ^ p.1) (M.B p.2)))

theorem column_mem (j : ℕ) (v : U) : M.observe ((M.A ^ j) (M.B v)) ∈ M.core :=
  Submodule.subset_span ⟨(j,v), rfl⟩

theorem core_le : M.core ≤ LinearMap.range M.observe := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p, rfl⟩
  exact ⟨_, rfl⟩

instance coreFinite [FiniteDimensional ℝ X] : FiniteDimensional ℝ M.core :=
  Submodule.finiteDimensional_of_le M.core_le

theorem core_eq (eq : M.Equivalent N) : M.core = N.core := by
  have same := ((M.equivalent_iff_markov N).mp eq).2
  have h : (fun p : ℕ × U => M.observe ((M.A ^ p.1) (M.B p.2))) =
      (fun p : ℕ × U => N.observe ((N.A ^ p.1) (N.B p.2))) := by
    funext p i
    have e := LinearMap.congr_fun (same (i + p.1)) p.2
    simpa only [markov_apply, pow_add, mul_apply_eq_comp, observe_apply] using e
  unfold core
  rw [h]

theorem reach_single {n : ℕ} (j : Fin n) (v : U) :
    M.reach n (Pi.single j v) = (M.A ^ j.val) (M.B v) := by
  change (∑ i : Fin n, (M.A ^ i.val) (M.B ((Pi.single j v : Fin n → U) i))) = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

/-- The first n columns already span all reachable observable futures. -/
theorem core_range [FiniteDimensional ℝ X] {n : ℕ} (hn : finrank ℝ X ≤ n) :
    M.core = LinearMap.range (M.observe.comp (M.reach n)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨j, v⟩, rfl⟩
    let P := (LinearMap.range (M.observe.comp (M.reach n))).comap M.observe
    change (M.A ^ j) (M.B v) ∈ P
    apply orbit_mem
    intro i hi
    let k : Fin n := ⟨i, hi.trans_le hn⟩
    exact ⟨Pi.single k v, congrArg M.observe (M.reach_single k v)⟩
  · rintro _ ⟨v, rfl⟩
    change M.observe (∑ i : Fin n, (M.A ^ i.val) (M.B (v i))) ∈ M.core
    rw [map_sum]
    exact M.core.sum_mem fun i _ => M.column_mem _ _

/-- The first n rows distinguish every pair of free output sequences. -/
theorem truncate_injective [FiniteDimensional ℝ X] {n : ℕ} (hn : finrank ℝ X ≤ n) :
    Function.Injective ((truncate n).domRestrict M.core) := by
  intro f g h
  apply Subtype.ext
  obtain ⟨x, hx⟩ := M.core_le f.property
  obtain ⟨y, hy⟩ := M.core_le g.property
  have short (i : Fin n) : M.observe x i.val = M.observe y i.val := by
    rw [hx, hy]
    exact congrFun h i
  rw [← hx, ← hy]
  funext k
  apply sub_eq_zero.mp
  have zero : (M.A ^ k) (x-y) ∈ LinearMap.ker M.C := by
    refine orbit_mem _ _ _ (fun i hi => ?_) k
    rw [LinearMap.mem_ker, map_sub, map_sub]
    exact sub_eq_zero.mpr (short ⟨i, hi.trans_le hn⟩)
  simpa only [LinearMap.mem_ker, map_sub, observe_apply] using zero

theorem hankel_rank [FiniteDimensional ℝ X] {n : ℕ} (hn : finrank ℝ X ≤ n) :
    finrank ℝ (LinearMap.range (M.hankel n)) = finrank ℝ M.core := by
  have eq : LinearMap.range (M.hankel n) = LinearMap.range ((truncate n).domRestrict M.core) := by
    rw [hankel, LinearMap.range_comp, LinearMap.range_domRestrict, M.core_range hn]
  rw [eq]
  exact LinearMap.finrank_range_of_inj (M.truncate_injective hn)

/-- Advancing one time step discards the current free output. -/
def shift : End ℝ (ℕ → Y) := LinearMap.pi fun i => LinearMap.proj (i+1)

theorem shift_observe (x : X) : shift (M.observe x) = M.observe (M.A x) := by
  funext i
  change M.C ((M.A ^ (i+1)) x) = _
  rw [pow_succ, mul_apply_eq_comp, observe_apply]

theorem shift_closed : ∀ f ∈ M.core, shift f ∈ M.core := by
  change M.core ≤ M.core.comap shift
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨j, v⟩, rfl⟩
  change shift (M.observe ((M.A ^ j) (M.B v))) ∈ M.core
  rw [shift_observe, ← mul_apply_eq_comp, ← pow_succ']
  exact M.column_mem _ _

/-- Canonical state = reachable free output sequence. The output reads its
first coordinate, and the input contributes the corresponding impulse tail. -/
def minimize : LinearSystem M.core U Y where
  A := shift.restrict M.shift_closed
  B := (M.observe.comp M.B).codRestrict M.core fun v => by
    simpa using M.column_mem 0 v
  C := (LinearMap.proj 0).domRestrict M.core
  D := M.D

theorem minimal_power (v : U) (k : ℕ) :
    ((M.minimize.A ^ k) (M.minimize.B v)).val = M.observe ((M.A ^ k) (M.B v)) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    rfl
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp M.A]
    change shift ((M.minimize.A ^ k) (M.minimize.B v)).val = _
    rw [ih, shift_observe]

theorem minimize_equivalent : M.Equivalent M.minimize := by
  apply (M.equivalent_iff_markov _).mpr
  refine ⟨rfl, fun k => ?_⟩
  ext v
  change M.markov k v = ((M.minimize.A ^ k) (M.minimize.B v)).val 0
  rw [minimal_power, observe_apply, pow_zero]
  rfl

theorem core_bound [FiniteDimensional ℝ X] : finrank ℝ M.core ≤ finrank ℝ X :=
  (Submodule.finrank_mono M.core_le).trans M.observe.finrank_range_le

/-- Theorem 26.4, attainment and lower bound. No competitor is required
to have the same order as the original system. -/
theorem minimal_order [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    (eq : M.Equivalent N) :
    M.Equivalent M.minimize ∧
    finrank ℝ (LinearMap.range (M.hankel (finrank ℝ X))) = finrank ℝ M.core ∧
    finrank ℝ M.core ≤ finrank ℝ Z := by
  refine ⟨M.minimize_equivalent, M.hankel_rank le_rfl, ?_⟩
  rw [M.core_eq N eq]
  exact N.core_bound

/-- At minimal order every state is distinguished by its observable future,
and the entire image of the observation map is reachable. -/
theorem minimal_observe [FiniteDimensional ℝ X] (minimal : finrank ℝ X = finrank ℝ M.core) :
    Function.Injective M.observe ∧ LinearMap.range M.observe = M.core := by
  have full : M.core = LinearMap.range M.observe :=
    Submodule.eq_of_le_of_finrank_le M.core_le (M.observe.finrank_range_le.trans_eq minimal)
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_), full.symm⟩
  have rank := M.observe.finrank_range_add_finrank_ker
  rw [← full, minimal] at rank
  exact Nat.add_left_cancel (rank.trans (Nat.add_zero _).symm)

/-- Theorem 26.4, uniqueness up to similarity. The coordinates are matched
by equality of the entire free output, not by an arbitrary space isomorphism. -/
theorem minimal_similarity [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z]
    (eq : M.Equivalent N) (left : finrank ℝ X = finrank ℝ M.core)
    (right : finrank ℝ Z = finrank ℝ N.core) :
    ∃ e : X ≃ₗ[ℝ] Z, (∀ x, e (M.A x) = N.A (e x)) ∧ (∀ v, e (M.B v) = N.B v) ∧
      (∀ x, M.C x = N.C (e x)) ∧ M.D = N.D := by
  obtain ⟨hi, hx⟩ := M.minimal_observe left
  obtain ⟨hj, hz⟩ := N.minimal_observe right
  have ranges := hx.trans ((M.core_eq N eq).trans hz.symm)
  let a := LinearEquiv.ofInjective M.observe hi
  let b := LinearEquiv.ofInjective N.observe hj
  let change := LinearEquiv.ofEq _ _ ranges
  let e := (a.trans change).trans b.symm
  have matchOutput (x : X) : N.observe (e x) = M.observe x := by
    have same : b (e x) = change (a x) := b.apply_symm_apply _
    exact congrArg Subtype.val same
  obtain ⟨direct, params⟩ := (M.equivalent_iff_markov N).mp eq
  refine ⟨e, fun x => hj ?_, fun v => hj ?_, fun x => ?_, direct⟩
  · rw [matchOutput, ← N.shift_observe, matchOutput, M.shift_observe]
  · rw [matchOutput]
    funext k
    exact LinearMap.congr_fun (params k) v
  · simpa only [observe_apply, pow_zero, one_apply_eq_self] using
      (congrFun (matchOutput x) 0).symm

/-- A two-coordinate realization with a driven but unobserved accumulator.
The first coordinate records the most recent input. -/
def hiddenAccumulator : LinearSystem (ℝ × ℝ) ℝ ℝ where
  A := (0 : Module.End ℝ ℝ).prodMap (LinearMap.id : Module.End ℝ ℝ)
  B := LinearMap.id.prod LinearMap.id
  C := LinearMap.fst ℝ ℝ ℝ
  D := 0

def delay : LinearSystem ℝ ℝ ℝ where
  A := 0
  B := LinearMap.id
  C := LinearMap.id
  D := 0

theorem hidden_equivalent : hiddenAccumulator.Equivalent delay := by
  apply (equivalent_iff_markov _ _).mpr
  refine ⟨rfl, fun k => ?_⟩
  apply LinearMap.ext
  intro v
  cases k with
  | zero => rw [markov_apply, markov_apply, pow_zero, pow_zero]; rfl
  | succ k =>
    rw [markov_apply, markov_apply, pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    rfl

theorem hidden_rank_one :
    finrank ℝ (LinearMap.range (hiddenAccumulator.hankel 2)) = 1 := by
  have two : finrank ℝ (ℝ × ℝ) = 2 := by simp [Module.finrank_prod]
  rw [hiddenAccumulator.hankel_rank two.le, hiddenAccumulator.core_eq delay hidden_equivalent]
  have upper := delay.core_bound
  rw [Module.finrank_self] at upper
  have nonzero : finrank ℝ delay.core ≠ 0 := by
    intro h
    have col := delay.column_mem 0 1
    rw [Submodule.finrank_eq_zero.mp h, Submodule.mem_bot] at col
    have impossible := congrFun col 0
    simp [observe_apply, delay] at impossible
  omega

end TST.LinearSystem
