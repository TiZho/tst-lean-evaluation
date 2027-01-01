module

public import TST.V10.ReserveSimplex
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.ReserveFan
open Finset
open scoped Classical


variable {E : Type*} [Fintype E] (o : E) (s : Finset E)
variable {L t p : ℝ}

/-- The two nonzero coordinates compete for one late window.
    On the common axis they coalesce into one demand. -/
def serves (t L : ℝ) (z : E → ℝ) (i : E) :=
  if i = o then 1-z o ≤ L
  else max 0 (1-t-z o) + max 0 (t-z i) ≤ L

def dedicated (t L : ℝ) : Set ℝ :=
  {a | ∃ z, 0 ≤ z ∧ (∀ i ∈ s, serves o t L z i) ∧ ∑ i, z i = a}

def price (n t L : ℝ) := 1-L+(n-1)*max 0 (t-L)

theorem onePlan (hs : s.Nonempty) (tn : 0 ≤ t) (ht : t ≤ 1) (hl : 0 ≤ L) (hu : L ≤ 1) :
    IsLeast (dedicated o s t L) (price s.card t L) := by
  let v := max 0 (t-L)
  let w := 1-L-v
  have vn : 0 ≤ v := le_max_left _ _
  have wn : 0 ≤ w := by unfold w v; grind
  have sumv : ∑ i : E, (if i ∈ s then v else 0) = s.card*v := by
    rw [← sum_filter]
    simp
  constructor
  · let z := fun i : E => (if i = o then w else 0) + (if i ∈ s then v else 0)
    refine ⟨z,fun i => ?_,?_,?_⟩
    · change 0 ≤ z i
      unfold z
      split <;> split <;> linarith
    · intro i hi
      by_cases h : i = o
      · subst i
        simp [serves,z,hi,w]
      simp only [serves,z,ite_eq_right h,ite_true,hi,zero_add]
      unfold w v
      grind
    unfold z
    rw [sum_add_distrib,sumv]
    simp [price,w,v]
    ring
  rintro a ⟨z,hz,h,rfl⟩
  let c := min (z o) (1-t)
  have bound (i : E) (hi : i ∈ s) :
      1-L-c ≤ z i - (if i = o then c else 0) := by
    have q := h i hi
    have l : 0 ≤ z i := hz i
    unfold serves at q
    unfold c
    split <;> grind
  have nonneg (i : E) : 0 ≤ z i - (if i = o then c else 0) := by
    by_cases h : i = o
    · subst i
      simp [c]
    simpa [h] using hz i
  have le := (sum_le_sum (s := s) bound).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun i _ _ => nonneg i)
  rw [sum_const,nsmul_eq_mul,sum_sub_distrib] at le
  simp only [sum_ite_eq',mem_univ,ite_true] at le
  have whole : 1-L ≤ ∑ i, z i := by
    obtain ⟨i,hi⟩ := hs
    have u := single_le_sum (f := fun i => z i - (if i = o then c else 0))
      (fun i _ => nonneg i) (mem_univ i)
    rw [sum_sub_distrib] at u
    simp only [sum_ite_eq',mem_univ,ite_true] at u
    linarith [bound i hi]
  have n : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr hs
  unfold price
  rcases le_total t L with e|e
  · rw [max_eq_left (sub_nonpos.mpr e),mul_zero,add_zero]
    exact whole
  rw [max_eq_right (sub_nonneg.mpr e)]
  have l : c ≤ 1-t := min_le_right _ _
  nlinarith

def optionCosts (t L p : ℝ) : Set ℝ :=
  {a | ∃ y : ℝ, 0 ≤ y ∧ ∃ c ∈ dedicated o s t (L+y), c + p*y = a}

/-- Formula (17) for arbitrary selected indices, including selections
    omitting the common axis and prices strictly between integers. -/
theorem optionPrice (hs : s.Nonempty) (tn : 0 ≤ t) (ht : t ≤ 1)
    (hl : 0 ≤ L) (hu : L ≤ 1) (hp : 1 ≤ p) :
    IsLeast (optionCosts o s t L p) (price (min (s.card : ℝ) p) t L) := by
  let n : ℝ := s.card
  let v := max 0 (t-L)
  have vn : 0 ≤ v := le_max_left _ _
  have top : L+v ≤ 1 := by unfold v; grind
  have hn : 1 ≤ n := by unfold n; exact_mod_cast card_pos.mpr hs
  have base := onePlan o s hs tn ht hl hu
  constructor
  · rcases le_total n p with l|l
    · rw [min_eq_left l]
      exact ⟨0,le_rfl,_,by rw [add_zero]; exact base.1,by simp [n]⟩
    rw [min_eq_right l]
    refine ⟨v,vn,_,(onePlan o s hs tn ht (add_nonneg hl vn) top).1,?_⟩
    have le : t ≤ L+v := by unfold v; grind
    unfold price
    rw [max_eq_left (sub_nonpos.mpr le)]
    unfold v
    ring
  rintro a ⟨y,hy,c,hc,rfl⟩
  let q := min n p
  have l : q ≤ n := min_le_left _ _
  have r : q ≤ p := min_le_right _ _
  have q1 : 1 ≤ q := le_min hn hp
  change 1-L+(q-1)*v ≤ _
  rcases le_total (L+y) 1 with h|h
  · have u : 1-(L+y)+(n-1)*max 0 (t-(L+y)) ≤ c :=
      (onePlan o s hs tn ht (add_nonneg hl hy) h).2 hc
    have e : v ≤ max 0 (t-(L+y)) + y := by unfold v; grind
    linarith only [u,mul_le_mul_of_nonneg_right l (le_max_left 0 (t-(L+y))),
      mul_le_mul_of_nonneg_left e (sub_nonneg.mpr q1),mul_le_mul_of_nonneg_right r hy]
  have nn : 0 ≤ c := by
    obtain ⟨z,hz,_,e⟩ := hc
    rw [← e]
    exact sum_nonneg fun i _ => hz i
  nlinarith [mul_le_mul_of_nonneg_left (show v ≤ y by linarith) (sub_nonneg.mpr q1)]

end TST.V10.ReserveFan
