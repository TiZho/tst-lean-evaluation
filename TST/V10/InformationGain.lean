module

public import TST.V10.Geometry
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace TST.V10.Network
open Finset

variable {I : Type*} [Fintype I] {q p b d u v w z y : I → ℝ} {W : I → I → ℝ}
  {s t r θ : ℝ}

/-- Normalized critical data. Existence of supporting weights is separate. -/
structure Certified (q : I → ℝ) (W : I → I → ℝ) (b : I → ℝ) (s : ℝ)
    (u w : I → ℝ) : Prop where
  stock : ∀ i, 0 < q i
  root : 0 < s
  time : ∀ i, 0 < u i
  weight : ∀ i, 0 < w i
  profile : Profile q W b s u
  stat : Stationary w q W 1 u
  norm : weighted w (cost q W 1 u) = 1

theorem Certified.best [Nonempty I] (c : Certified q W b s u w) :
    IsGreatest {x | feasible q W b x} (s^2) := by
  have one := charge_max c.weight c.stock zero_lt_one c.time c.stat rfl
  have best := charge_scale c.root zero_lt_one one
  rw [show b = fun i => s * cost q W 1 u i from funext c.profile]
  simpa only [one_mul, div_one, mul_one] using best

/-- Note 03, theorem 5. The change of envelope and the change of times
are separated exactly, with no small-perturbation assumption. -/
theorem information_gain (old : Certified q W b s u w) (new : Certified p W b t v z) :
    (t-s)/t = (∑ i, w i * (q i - p i) / v i) - gap w q v u := by
  have contact := profile_weight old.profile w
  rw [old.norm, mul_one] at contact
  have eq := weighted_difference old.stat new.time old.time 1
  rw [old.norm, sub_self, zero_mul, zero_add, one_mul] at eq
  have change : (∑ i, w i * (q i - p i) / v i) =
      weighted w (cost q W 1 v) - weighted w (cost p W 1 v) := by
    unfold weighted
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold cost
    ring
  rw [change, ← eq]
  apply (div_eq_iff new.root.ne').mpr
  linarith only [contact, profile_weight new.profile w]

theorem gain_strict_iff (old : Certified q W b s u w) (new : Certified p W b t v z)
    (less : p ≤ q) : s < t ↔ ∃ i, p i < q i := by
  constructor
  · intro gt
    by_contra no
    have same : p = q := funext fun i => le_antisymm (less i)
      (le_of_not_gt fun h => no ⟨i, h⟩)
    subst p
    have g := information_gain old new
    simp only [sub_self, mul_zero, zero_div, sum_const_zero, zero_sub] at g
    linarith [div_pos (sub_pos.mpr gt) new.root,
      gap_nonneg old.weight old.stock new.time u]
  · rintro ⟨i, hi⟩
    have neg : (∑ j, z j * (p j - q j) / u j) < 0 := by
      apply sum_neg'
      · exact fun j _ => div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (new.weight j).le (sub_nonpos.mpr (less j)))
          (old.time j).le
      · exact ⟨i, mem_univ _, div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (new.weight i) (sub_neg.mpr hi)) (old.time i)⟩
    have bound := sub_neg.mpr (neg.trans_le (gap_nonneg new.weight new.stock old.time v))
    rw [← information_gain new old, div_lt_iff₀ old.root, zero_mul] at bound
    exact sub_neg.mp bound

/-- Note 03, equation (9). The selected cell is active at the mixture.
a and c are the two robust endpoint values (possibly different active cells). -/
theorem robust_gap (left : Certified q W b s u w) (right : Certified q W d t v z)
    {l : I → ℝ} (mid : Certified q W (mix θ b d) r y l) (a c : ℝ) :
    r - (θ*a + (1-θ)*c) =
      (θ*s * gap l q u y + (1-θ)*t * gap l q v y) + (θ*(s-a) + (1-θ)*(t-c)) := by
  linarith only [jensen_gap left.time right.time mid.time mid.stat mid.norm
    left.profile right.profile mid.profile]

/-- Equality requires both endpoint minima to be realized by this cell
and both capacity vectors to have identical normalized profiles. -/
theorem robust_concavity [Nonempty I] (left : Certified q W b s u w)
    (right : Certified q W d t v z) {l : I → ℝ}
    (mid : Certified q W (mix θ b d) r y l) (hθ : 0 < θ) (h1 : θ < 1)
    {a c : ℝ} (ha : a ≤ s) (hc : c ≤ t) :
    θ*a + (1-θ)*c ≤ r ∧ (r = θ*a + (1-θ)*c ↔
      a = s ∧ c = t ∧ ∀ i, b i / s = d i / t) := by
  have pos := sub_pos.mpr h1
  have base : θ*s + (1-θ)*t ≤ r := by
    apply sub_nonneg.mp
    rw [jensen_gap left.time right.time mid.time mid.stat mid.norm
      left.profile right.profile mid.profile]
    exact add_nonneg
      (mul_nonneg (mul_pos hθ left.root).le (gap_nonneg mid.weight mid.stock left.time y))
      (mul_nonneg (mul_pos pos right.root).le (gap_nonneg mid.weight mid.stock right.time y))
  have eq := jensen_eq_iff mid.weight mid.stock left.root right.root mid.root hθ h1
    left.time right.time mid.time mid.stat mid.norm left.profile right.profile mid.profile left.best
  have A := mul_le_mul_of_nonneg_left ha hθ.le
  have B := mul_le_mul_of_nonneg_left hc pos.le
  refine ⟨(add_le_add A B).trans base, ?_, ?_⟩
  · intro same
    exact ⟨le_antisymm ha (le_of_mul_le_mul_left (by linarith) hθ),
      le_antisymm hc (le_of_mul_le_mul_left (by linarith) pos), eq.mp (by linarith)⟩
  · rintro ⟨rfl, rfl, ratio⟩
    exact eq.mpr ratio

omit [Fintype I] in
/-- A refinement improves the minimum exactly if every child of every
formerly active cell improves. The hypothesis on the stock decrease
is furnished by gain_strict_iff for each parent-child comparison. -/
theorem strict_minimum {X Y : Type*} (π : Y → X) (f : X → ℝ) (g : Y → ℝ)
    (a : X → I → ℝ) (c : Y → I → ℝ)
    (old : IsLeast (Set.range f) s) (new : IsLeast (Set.range g) t)
    (mono : ∀ j, f (π j) ≤ g j)
    (gain : ∀ j, f (π j) < g j ↔ ∃ i, c j i < a (π j) i) :
    s < t ↔ ∀ j, f (π j) = s → ∃ i, c j i < a (π j) i := by
  constructor
  · intro lt j eq
    exact (gain j).mp (eq.trans_lt (lt.trans_le (new.2 ⟨j,rfl⟩)))
  · intro h
    obtain ⟨j, rfl⟩ := new.1
    rcases (old.2 ⟨π j,rfl⟩).eq_or_lt with eq | lt
    · exact eq.trans_lt ((gain j).mpr (h j eq.symm))
    · exact lt.trans_le (mono j)

/-- Compare the two minima directly from the parent and child certificates. -/
theorem refinement_gain {X Y : Type*} (π : Y → X) (f : X → ℝ) (g : Y → ℝ)
    (a : X → I → ℝ) (c : Y → I → ℝ)
    (old : IsLeast (Set.range f) s) (new : IsLeast (Set.range g) t)
    (parents : ∀ i, ∃ u w, Certified (a i) W b (f i) u w)
    (children : ∀ j, ∃ v z, Certified (c j) W b (g j) v z)
    (less : ∀ j, c j ≤ a (π j)) :
    s < t ↔ ∀ j, f (π j) = s → ∃ i, c j i < a (π j) i := by
  have gain (j : Y) : f (π j) < g j ↔ ∃ i, c j i < a (π j) i := by
    obtain ⟨_,_,p⟩ := parents (π j)
    obtain ⟨_,_,h⟩ := children j
    exact gain_strict_iff p h (less j)
  refine strict_minimum π f g a c old new ?_ gain
  intro j
  by_cases drop : ∃ i, c j i < a (π j) i
  · exact ((gain j).mpr drop).le
  have eq : c j = a (π j) := funext fun i => le_antisymm (less j i)
    (le_of_not_gt fun h => drop ⟨i,h⟩)
  obtain ⟨_,_,p⟩ := parents (π j)
  obtain ⟨_,_,h⟩ := children j
  rw [eq] at h
  exact le_of_not_gt fun lt => by
    obtain ⟨i,hi⟩ := (gain_strict_iff h p le_rfl).mp lt
    exact lt_irrefl _ hi

/-- Concavity of the robust root needs only feasible endpoint witnesses
and a bound at the mixture, even without supporting weights. -/
theorem family_concavity {X : Type*} (a : X → I → ℝ)
    (positive : ∀ i, 0 ≤ a i) (hs : 0 ≤ s) (ht : 0 ≤ t) (hθ : 0 ≤ θ) (h1 : θ ≤ 1)
    (left : ∀ i, feasible (a i) W b s) (right : ∀ i, feasible (a i) W d t)
    (upper : ∀ z, (∀ i, feasible (a i) W (mix θ b d) z) → z ≤ r) :
    θ * Real.sqrt s + (1-θ) * Real.sqrt t ≤ Real.sqrt r := by
  apply Real.le_sqrt_of_sq_le
  apply upper
  intro i
  obtain ⟨x,hx,lx⟩ := left i
  obtain ⟨y,hy,ly⟩ := right i
  refine ⟨mix θ x y, fun j => ?_, (mix_cost _ _ (positive i) hx hy hθ h1).trans ?_⟩
  · unfold mix
    rcases hθ.eq_or_lt with eq | pos
    · simpa [← eq] using hy j
    · exact add_pos_of_pos_of_nonneg (mul_pos pos (hx j))
        (mul_nonneg (sub_nonneg.mpr h1) (hy j).le)
  · rw [Real.sq_sqrt hs, Real.sq_sqrt ht]
    exact fun j => add_le_add (mul_le_mul_of_nonneg_left (lx j) hθ)
      (mul_le_mul_of_nonneg_left (ly j) (sub_nonneg.mpr h1))

end TST.V10.Network
