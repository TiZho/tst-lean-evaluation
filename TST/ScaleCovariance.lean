module

public import TST.CommonProjection
import Mathlib.Analysis.Calculus.Deriv.Mul
public import TST.StockAccounting
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace TST.Scaling
open Set CommonProjection

/-- State, input and observation maps may have different weights. -/
def transform {X Y : Type*} (D : X → Y) (a : ℝ) (x : ℝ → X) (t : ℝ) :=
  D (x (a * t))

section Weights
variable {ι : Type*} [Fintype ι] {ρ σ : ℝ}

def diagonal (r : ι → ℝ) (hρ : 0 < ρ) : (ι → ℝ) ≃L[ℝ] (ι → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => ρ ^ r i * x i
      invFun := fun y i => y i / ρ ^ r i
      left_inv := by
        intro x
        funext i
        exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hρ _).ne'
      right_inv := by
        intro x
        funext i
        exact mul_div_cancel₀ _ (Real.rpow_pos_of_pos hρ _).ne'
      map_add' := by intros; funext; simp [mul_add]
      map_smul' := by intros; funext; simp [mul_left_comm] }

theorem diagonal_mul (r : ι → ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) (x : ι → ℝ) :
    diagonal r hρ (diagonal r hσ x) = diagonal r (mul_pos hρ hσ) x := by
  funext i
  change ρ ^ r i * (σ ^ r i * x i) = (ρ * σ) ^ r i * x i
  rw [Real.mul_rpow hρ.le hσ.le, mul_assoc]

theorem clock_mul (θ : ℝ) (hρ : 0 < ρ) (hσ : 0 < σ) :
    0 < ρ ^ θ ∧ ρ ^ θ * σ ^ θ = (ρ * σ) ^ θ :=
  ⟨Real.rpow_pos_of_pos hρ _, (Real.mul_rpow hρ.le hσ.le).symm⟩

end Weights

variable {a l r t : ℝ}

theorem mem_interval (ha : 0 < a) :
    t ∈ Icc (l / a) (r / a) ↔ a * t ∈ Icc l r := by
  rw [mem_Icc, mem_Icc, div_le_iff₀ ha, le_div_iff₀ ha, mul_comm t a]

theorem transform_time {X Y : Type*} (D : X → Y) (ha : 0 < a) (x : ℝ → X) (s : ℝ) :
    transform D a x (s / a) = D (x s) := by
  rw [transform, mul_div_cancel₀ _ ha.ne']

section Flow
variable {X Y U V O W E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : Model X U O E} {B : Model Y V W E}
  {D : X ≃L[ℝ] Y} {P : U → V} {x : ℝ → X} {u : ℝ → U}

def Covariant (A : Model X U O E) (B : Model Y V W E)
    (D : X ≃L[ℝ] Y) (P : U → V) (a : ℝ) : Prop :=
  ∀ z v, A.valid z v → B.field (D z) (P v) = a • D (A.field z v)

theorem transform_deriv (D : X ≃L[ℝ] Y) (ha : 0 < a) {w : X}
    (dx : HasDerivWithinAt x w (Icc l r) (a * t)) :
    HasDerivWithinAt (transform D a x) (a • D w) (Icc (l / a) (r / a)) t := by
  have dt : HasDerivAt (fun s => a * s) a t := by
    simpa using (hasDerivAt_id' t).const_mul a
  have d := dx.scomp t dt.hasDerivWithinAt (s := Icc (l / a) (r / a))
    (fun _ hs => (mem_interval ha).mp hs)
  simpa only [map_smul, ContinuousLinearEquiv.coe_coe] using!
    D.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t d

theorem transform_segment (ha : 0 < a)
    (valid : ∀ z v, A.valid z v → B.valid (D z) (P v))
    (cov : Covariant A B D P a) (s : Segment A u l r x) :
    Segment B (transform P a u) (l / a) (r / a) (transform D a x) := by
  refine ⟨div_le_div_of_nonneg_right s.ordered ha.le,
    fun _ ht => valid _ _ (s.valid _ ((mem_interval ha).mp ht)), ?_⟩
  intro t ht
  have h := (mem_interval ha).mp ht
  change HasDerivWithinAt _ (B.field (D (x (a * t))) (P (u (a * t)))) _ _
  rw [cov _ _ (s.valid _ h)]
  exact transform_deriv D ha (s.motion _ h)

/-- 31.1, direct implication for arbitrary time-dependent inputs. -/
theorem solution_eq (ha : 0 < a)
    (valid : ∀ z v, A.valid z v → B.valid (D z) (P v))
    (cov : Covariant A B D P a) (uniq : Unique B (transform P a u))
    (s : Segment A u l r x) {y : ℝ → Y}
    (q : Segment B (transform P a u) (l / a) (r / a) y)
    (init : y (l / a) = D (x l)) :
    EqOn y (transform D a x) (Icc (l / a) (r / a)) :=
  uniq q (transform_segment ha valid cov s) (init.trans (transform_time D ha x l).symm)

/-- Local existence prevents a vacuous converse at an admissible pair. -/
theorem covariance_iff (ha : 0 < a)
    (valid : ∀ z v, A.valid z v → B.valid (D z) (P v))
    (localSol : ∀ z v, A.valid z v → ∃ T : ℝ, 0 < T ∧
      ∃ f, Segment A (fun _ => v) 0 T f ∧ f 0 = z) :
    Covariant A B D P a ↔
      ∀ v T f, 0 < T → Segment A (fun _ => v) 0 T f →
        Segment B (fun _ => P v) 0 (T / a) (transform D a f) := by
  constructor
  · intro cov v T f _ s
    simpa only [zero_div] using! transform_segment ha valid cov s
  intro allSol z v hv
  obtain ⟨T, hT, f, s, init⟩ := localSol z v hv
  have pos := div_pos hT ha
  have mem : (0 : ℝ) ∈ Icc 0 (T / a) := ⟨le_rfl, pos.le⟩
  have du := uniqueDiffOn_Icc pos 0 mem
  have d := (allSol v T f hT s).motion 0 mem
  have d' := transform_deriv D ha (t := 0)
    (s.motion (a * 0) (by simp [hT.le]))
  rw [zero_div] at d'
  simpa only [transform, mul_zero, init] using (d.derivWithin du).symm.trans (d'.derivWithin du)

theorem closed_loop (cov : Covariant A B D P a) (π : X → U) (π' : Y → V)
    (policy : ∀ z, π' (D z) = P (π z)) (z : X) (hz : A.valid z (π z)) :
    B.field (D z) (π' (D z)) = a • D (A.field z (π z)) := by
  rw [policy, cov _ _ hz]

end Flow

section Accounts
open Balance StockAccounting
variable {b : ℝ}

/-- Change of variables on the corresponding window, for one gross flow. -/
theorem volume_scale (ha : 0 < a) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume l r)
    (rates : ∀ t ∈ uIcc (l / a) (r / a), g t = a * b * f (a * t)) :
    IntervalIntegrable g MeasureTheory.volume (l / a) (r / a) ∧
    (∫ t in (l / a)..(r / a), g t) = b * ∫ t in l..r, f t := by
  have eq : EqOn g (fun t => a * b * f (a * t)) (uIcc (l / a) (r / a)) :=
    fun ⦃t⦄ ht => rates t ht
  refine ⟨?_, ?_⟩
  · exact ((hf.comp_mul_left (c := a)).const_mul (a * b)).congr
      (eq.symm.mono Ioc_subset_Icc_self)
  rw [intervalIntegral.integral_congr eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left f ha.ne', mul_div_cancel₀ _ ha.ne',
    mul_div_cancel₀ _ ha.ne', smul_eq_mul]
  field_simp

/-- The same finite index set pairs jumps on the two windows. -/
def Gross (a b l r w w' : ℝ) : Prop :=
  ∃ (f g : ℝ → ℝ) (n : ℕ) (d e : Fin n → ℝ),
    IntervalIntegrable f MeasureTheory.volume l r ∧
    w = (∫ t in l..r, f t) + ∑ i, d i ∧
    w' = (∫ t in (l / a)..(r / a), g t) + ∑ i, e i ∧
    (∀ t ∈ uIcc (l / a) (r / a), g t = a * b * f (a * t)) ∧ ∀ i, e i = b * d i

theorem gross_scale (ha : 0 < a) {w w' : ℝ} (h : Gross a b l r w w') : w' = b * w := by
  obtain ⟨f, g, n, d, e, hf, eq, eq', rates, jumps⟩ := h
  rw [eq, eq', (volume_scale ha hf rates).2, mul_add, Finset.mul_sum]
  simp only [jumps]

/-- 31.2. The ratio equality includes the inactive and infinite cases. -/
theorem accounts (ha : 0 < a) (hb : 0 < b) {w w' : Window}
    (incoming : Gross a b l r w.input w'.input)
    (resolved : Gross a b l r w.resolved w'.resolved)
    {s s' C C' : ℝ} (stock : s' = b * s) (cap : C' = b * C) :
    w'.input = b * w.input ∧ w'.resolved = b * w.resolved ∧
    w'.delta = b * w.delta ∧ w'.ratio = w.ratio ∧
    w'.resolved / C' = w.resolved / C ∧ s' / C' = s / C := by
  have hin := gross_scale ha incoming
  have hout := gross_scale ha resolved
  refine ⟨hin, hout, ?_, ?_, ?_, ?_⟩
  · rw [w'.balance, hin, hout, w.balance, mul_sub]
  · simpa only [Window.ratio, hin, hout, scale] using! (unit_invariance w hb s C).1
  · rw [hout, cap, mul_div_mul_left _ _ hb.ne']
  · rw [stock, cap, mul_div_mul_left _ _ hb.ne']

theorem capacity_mismatch (b c s C : ℝ) :
    (b * s) / (c * C) = (b / c) * (s / C) := by
  rw [div_mul_div_comm]

theorem net_insufficient :
    (2 : ℝ) - 1 = 101 - 100 ∧ (2 : ℝ) / 1 ≠ 101 / 100 := by norm_num

end Accounts

section Effort
variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {D : X ≃L[ℝ] Y} {H : X → ℝ} {G : Y → ℝ} {h k : ℝ}

/-- Differentiate the energy identity after composing with the inverse. -/
theorem effort (energy : ∀ x, G (D x) = h * H x + k)
    (dh : Differentiable ℝ H) (y : Y) :
    gradient G y = h • D.symm.toContinuousLinearMap.adjoint (gradient H (D.symm y)) := by
  have eq : G = fun z => (h • (H ∘ D.symm)) z + k := by
    funext z
    simpa using energy (D.symm z)
  have d := (((dh (D.symm y)).hasFDerivAt.comp y
    D.symm.toContinuousLinearMap.hasFDerivAt).const_smul h).add_const k
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
    inner_gradient_left, eq, d.fderiv]
  rfl

/-- 31.3. The derivative of the effort is the stiffness operator.
The identities hold even without positivity of the energy multiplier. -/
theorem effort_stiffness (energy : ∀ x, G (D x) = h * H x + k)
    (dh : Differentiable ℝ H) (x : X) (ddh : DifferentiableAt ℝ (gradient H) x) :
    gradient G (D x) = h • D.symm.toContinuousLinearMap.adjoint (gradient H x) ∧
    fderiv ℝ (gradient G) (D x) =
      h • D.symm.toContinuousLinearMap.adjoint.comp
        ((fderiv ℝ (gradient H) x).comp D.symm.toContinuousLinearMap) := by
  refine ⟨by simpa using effort energy dh (D x), ?_⟩
  have eq : gradient G =
      h • (D.symm.toContinuousLinearMap.adjoint ∘ (gradient H ∘ D.symm)) :=
    funext (effort energy dh)
  have d : DifferentiableAt ℝ (gradient H) (D.symm (D x)) := by simpa
  have comp := d.hasFDerivAt.comp (D x) D.symm.toContinuousLinearMap.hasFDerivAt
  have result := (D.symm.toContinuousLinearMap.adjoint.hasFDerivAt.comp (D x) comp).const_smul h
  rw [eq]
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using! result.fderiv

end Effort

section Events
variable {X Y : Type*} {D : X → Y} {x : ℝ → X} {S : Set X}

theorem guard_iff (inj : Function.Injective D) :
    transform D a x t ∈ D '' S ↔ x (a * t) ∈ S := by
  constructor
  · rintro ⟨z, hz, eq⟩
    exact (inj eq : z = x (a * t)) ▸ hz
  · exact fun h => ⟨_, h, rfl⟩

theorem admissible_iff (ha : 0 < a) (inj : Function.Injective D) :
    MapsTo (transform D a x) (Icc (l / a) (r / a)) (D '' S) ↔ MapsTo x (Icc l r) S := by
  constructor
  · intro h s hs
    have mem : s / a ∈ Icc (l / a) (r / a) :=
      ⟨div_le_div_of_nonneg_right hs.1 ha.le, div_le_div_of_nonneg_right hs.2 ha.le⟩
    simpa only [mul_div_cancel₀ _ ha.ne'] using (guard_iff inj).mp (h mem)
  · exact fun h _ ht => (guard_iff inj).mpr (h ((mem_interval ha).mp ht))

/-- The infimum need not be attained. An empty set of times gives infinity. -/
def firstHit (x : ℝ → X) (S : Set X) : ENNReal :=
  ⨅ s : {s : ℝ // 0 ≤ s ∧ x s ∈ S}, ENNReal.ofReal s.val

theorem never_hit (miss : ∀ s, 0 ≤ s → x s ∉ S) : firstHit x S = ⊤ := by
  apply top_unique
  exact le_iInf fun s => (miss s.val s.property.1 s.property.2).elim

/-- 31.4. No continuity, attainment or finite hitting time is required. -/
theorem firstHit_scale (ha : 0 < a) (inj : Function.Injective D) :
    firstHit (transform D a x) (D '' S) = firstHit x S / ENNReal.ofReal a := by
  have nz := ENNReal.ofReal_ne_zero_iff.mpr ha
  have nt := ENNReal.ofReal_ne_top (r := a)
  apply le_antisymm
  · rw [ENNReal.le_div_iff_mul_le (.inl nz) (.inl nt)]
    refine le_iInf fun s => ?_
    rw [← ENNReal.le_div_iff_mul_le (.inl nz) (.inl nt), ← ENNReal.ofReal_div_of_pos ha]
    have hit : transform D a x (s.val / a) ∈ D '' S := by
      rw [guard_iff inj, mul_div_cancel₀ _ ha.ne']
      exact s.property.2
    exact iInf_le (fun u : {t : ℝ // 0 ≤ t ∧ transform D a x t ∈ D '' S} =>
      ENNReal.ofReal u.val) ⟨_, div_nonneg s.property.1 ha.le, hit⟩
  · refine le_iInf fun s => ?_
    rw [ENNReal.div_le_iff_le_mul (.inl nz) (.inl nt), mul_comm, ← ENNReal.ofReal_mul ha.le]
    exact iInf_le (fun u : {t : ℝ // 0 ≤ t ∧ x t ∈ S} => ENNReal.ofReal u.val)
      ⟨_, mul_nonneg ha.le s.property.1, (guard_iff inj).mp s.property.2⟩

end Events

section Hybrid
variable {X Y U V O W E : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {A : Model X U O E} {B : Model Y V W E}
  {D : X ≃L[ℝ] Y} {P : U → V} {N : O → W} {x : ℝ → X} {u : ℝ → U} {T : ℝ}

/-- The event is the selected event after applying the priority rule. -/
structure HybridScale (A : Model X U O E) (B : Model Y V W E)
    (D : X ≃L[ℝ] Y) (P : U → V) (N : O → W) (a : ℝ) : Prop where
  positive : 0 < a
  valid : ∀ z v, A.valid z v → B.valid (D z) (P v)
  field : Covariant A B D P a
  output : ∀ z v, A.valid z v → B.observe (D z) (P v) = N (A.observe z v)
  guard : ∀ z v, A.valid z v → B.event (D z) (P v) = A.event z v
  reset : ∀ z v e, A.valid z v → A.event z v = some e →
    B.reset (D z) (P v) e = D (A.reset z v e)

def scaleArc (ha : 0 < a) (N : O → W) (s : Arc O E) : Arc W E where
  start := s.start / a
  stop := s.stop / a
  output := fun t => N (s.output ⟨a * t.val, (mem_interval ha).mp t.property⟩)
  event := s.event

variable (p : HybridScale A B D P N a)
include p

theorem scale_leg (s : Leg A u l r T x) :
    Leg B (transform P a u) (l / a) (r / a) (T / a) (transform D a x) := by
  refine ⟨transform_segment p.positive p.valid p.field s.toSegment,
    div_le_div_of_nonneg_right s.bound p.positive.le, ?_, ?_⟩
  · intro t ht
    have mem : a * t ∈ Ico l r := by
      rw [mem_Ico, div_le_iff₀ p.positive, lt_div_iff₀ p.positive, mul_comm t a] at ht
      exact ht
    exact (p.guard _ _ (s.valid _ (Ico_subset_Icc_self mem))).trans (s.quiet _ mem)
  · intro h
    rw [transform_time D p.positive, transform_time P p.positive,
      p.guard _ _ (s.valid r ⟨s.ordered, le_rfl⟩)] at h
    rw [s.stop h]

theorem scale_arc (s : Segment A u l r x) :
    scaleArc p.positive N (arc A u l r x) =
      arc B (transform P a u) (l / a) (r / a) (transform D a x) := by
  unfold arc scaleArc
  congr 1
  · funext t
    exact (p.output _ _ (s.valid _ ((mem_interval p.positive).mp t.property))).symm
  · rw [transform_time D p.positive, transform_time P p.positive,
      p.guard _ _ (s.valid r ⟨s.ordered, le_rfl⟩)]

/-- Transport every segment, including events at the horizon, by induction
on a finite execution. The target trace keeps the same ordered event labels. -/
theorem scale_execution {z : X} {trace : List (Arc O E)}
    (run : Execution A u T l z trace) :
    Execution B (transform P a u) (T / a) (l / a) (D z)
      (trace.map (scaleArc p.positive N)) := by
  induction run with
  | @finish start f s done =>
    have last := p.guard _ _ (s.valid T ⟨s.ordered, le_rfl⟩)
    have result := Execution.finish (scale_leg p s) (by
      rw [transform_time D p.positive, transform_time P p.positive, last, done])
    rw [transform_time D p.positive] at result
    rw [List.map_singleton, scale_arc p s.toSegment]
    exact result
  | @jump start stop f e tail s hit _ ih =>
    have valid := s.valid stop ⟨s.ordered, le_rfl⟩
    have result := Execution.jump (tail := tail.map (scaleArc p.positive N))
      (e := e) (scale_leg p s) (by
        rw [transform_time D p.positive, transform_time P p.positive, p.guard _ _ valid, hit])
      (by
        rw [transform_time D p.positive, transform_time P p.positive, p.reset _ _ _ valid hit]
        exact ih)
    rw [transform_time D p.positive] at result
    rw [List.map_cons, scale_arc p s.toSegment]
    exact result

theorem hybrid_trace (uniq : Unique B (transform P a u)) {z : X}
    {trace : List (Arc O E)} {target : List (Arc W E)}
    (run : Execution A u T l z trace)
    (other : Execution B (transform P a u) (T / a) (l / a) (D z) target) :
    target = trace.map (scaleArc p.positive N) :=
  execution_unique uniq other (scale_execution p run) rfl

end Hybrid

end TST.Scaling
