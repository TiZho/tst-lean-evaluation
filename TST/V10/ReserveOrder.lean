module

public import TST.V10.ReserveSimplex
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.SignalOrder
open Finset
open scoped Classical


variable {J : Type*} [Fintype J] [Nonempty J]

/-- Class capacity after eliminating the terminal window. D = m (u-L).
    r,g,h are amounts still outstanding at the first signal. -/
def costs (S : J → Finset J) (s c D C : ℝ) : Set ℝ :=
  {a | ∃ r : ℝ, 0 ≤ r ∧ r ≤ s ∧ ∃ g h : J → ℝ,
    (∀ i, 0 ≤ g i ∧ g i ≤ c) ∧ (∀ j, 0 ≤ h j ∧ h j ≤ D) ∧
    (∀ j, r + (∑ i ∈ S j, g i) + h j ≤ C) ∧
    s-r + (∑ i, (c-g i)) + (∑ j, (D-h j)) = a}

def row (m s c D C : ℝ) := max 0 (max (s+m*(c+D-C)) (s+c+D-C))
def col (m s c D C : ℝ) := max 0 (max (s+m*(c+D-C)) (s+m*c+D-C))

variable (S : J → Finset J) {s c D C a : ℝ}
local notation "m" => (Fintype.card J : ℝ)

omit [Nonempty J] in
theorem covered (cover : ∀ i, ∃ j, i ∈ S j) {g : J → ℝ} (hg : ∀ i, 0 ≤ g i) :
    ∑ i, g i ≤ ∑ j, ∑ i ∈ S j, g i := by
  have eq (j : J) : ∑ i ∈ S j, g i = ∑ i, if i ∈ S j then g i else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [eq]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  obtain ⟨j,hj⟩ := cover i
  exact le_trans (by simp [hj] : g i ≤ if i ∈ S j then g i else 0)
    (single_le_sum (f := fun k => if i ∈ S k then g i else 0)
      (fun _ _ => by split; exacts [hg i,le_rfl]) (mem_univ j))

theorem lower (cover : ∀ i, ∃ j, i ∈ S j) (touch : ∀ j, (S j).Nonempty)
    (ha : a ∈ costs S s c D C) :
    row m s c D C ≤ a ∧ ((∀ j, S j = univ) → col m s c D C ≤ a) := by
  obtain ⟨r,hr,rs,g,h,hg,hh,cap,rfl⟩ := ha
  have total := sum_le_sum (s := univ) fun j _ => cap j
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at total
  have one : 1 ≤ m := by exact_mod_cast Fintype.card_pos (α := J)
  have f : s+m*(c+D-C) ≤ s-r + (∑ i, (c-g i)) + (∑ j, (D-h j)) := by
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    nlinarith [covered S cover (fun i => (hg i).1)]
  have gp (i : J) : 0 ≤ c-g i := sub_nonneg.mpr (hg i).2
  have dp (j : J) : 0 ≤ D-h j := sub_nonneg.mpr (hh j).2
  have nn := add_nonneg (add_nonneg (sub_nonneg.mpr rs) (sum_nonneg (s := univ) fun i _ => gp i))
    (sum_nonneg (s := univ) fun j _ => dp j)
  let j := Classical.arbitrary J
  have d := single_le_sum (f := fun k => D-h k) (fun k _ => dp k) (mem_univ j)
  constructor
  · obtain ⟨i,hi⟩ := touch j
    have u := single_le_sum (f := fun k => c-g k) (fun k _ => gp k) (mem_univ i)
    have v := single_le_sum (f := g) (fun k _ => (hg k).1) hi
    exact max_le nn (max_le f (by linarith [cap j]))
  intro all
  have l := cap j
  rw [all] at l
  refine max_le nn (max_le f ?_)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith

omit [Nonempty J] in
theorem uniform {r u v : ℝ} (hr : 0 ≤ r) (rs : r ≤ s) (hu : 0 ≤ u) (uc : u ≤ c)
    (hv : 0 ≤ v) (vd : v ≤ D) (cap : ∀ j, r + (S j).card*u + v ≤ C)
    (eq : s-r+m*(c-u)+m*(D-v) = a) : a ∈ costs S s c D C := by
  refine ⟨r,hr,rs,fun _ => u,fun _ => v,fun _ => ⟨hu,uc⟩,fun _ => ⟨hv,vd⟩,?_,?_⟩
  · simpa using cap
  simpa [mul_sub] using eq

theorem universal (hs : 0 ≤ s) (hc : 0 ≤ c) (hd : 0 ≤ D) (hC : 0 ≤ C) :
    col m s c D C ∈ costs S s c D C := by
  have one : 1 ≤ m := by exact_mod_cast Fintype.card_pos (α := J)
  have mp : 0 < m := by linarith
  have mc := mul_nonneg mp.le hc
  by_cases h : C ≤ D
  · refine uniform S le_rfl hs le_rfl hc hC h (by simp) ?_
    unfold col
    rw [max_eq_left (show s+m*c+D-C ≤ s+m*(c+D-C) by nlinarith),
      max_eq_right (by nlinarith)]
    ring
  have cmp : s+m*(c+D-C) ≤ s+m*c+D-C := by nlinarith
  unfold col
  rw [max_eq_right cmp]
  let r := min s (C-D)
  let u := min c ((C-D-r)/m)
  have hr : r ≤ C-D := min_le_right _ _
  have un : 0 ≤ u := le_min hc (div_nonneg (by linarith) mp.le)
  refine uniform S (r := r) (le_min hs (by linarith)) (min_le_left _ _) un (min_le_left _ _)
    hd le_rfl ?_ ?_
  · intro j
    have l : ((S j).card : ℝ) ≤ m := by exact_mod_cast card_le_univ (S j)
    have k := (le_div_iff₀ mp).mp (show u ≤ (C-D-r)/m from min_le_right _ _)
    nlinarith
  rcases le_total c ((C-D-r)/m) with l|l
  · have k := (le_div_iff₀ mp).mp l
    unfold u
    rw [min_eq_left l]
    rcases le_total s (C-D) with t|t
    · have e : r = s := min_eq_left t
      rw [max_eq_left (by nlinarith)]
      linarith
    have e : r = C-D := min_eq_right t
    rw [max_eq_right (by linarith)]
    nlinarith
  have e : u*m = C-D-r := by unfold u; rw [min_eq_right l,div_mul_cancel₀ _ mp.ne']
  have k := (div_le_iff₀ mp).mp l
  have rs : r ≤ s := min_le_left _ _
  rw [max_eq_right (by nlinarith)]
  nlinarith

theorem family (hs : 0 ≤ s) (hc : 0 ≤ c) (hd : 0 ≤ D) (hC : 0 ≤ C) :
    IsLeast (costs (fun i : J => {i}) s c D C) (row m s c D C) := by
  constructor
  case right =>
    intro a ha
    exact (lower (fun i : J => {i}) (fun i => ⟨i,mem_singleton_self _⟩)
      (fun _ => singleton_nonempty _) ha).1
  have one : 1 ≤ m := by exact_mod_cast Fintype.card_pos (α := J)
  unfold row
  by_cases h : C ≤ c+D
  · rw [max_eq_left (show s+c+D-C ≤ s+m*(c+D-C) by nlinarith),
      max_eq_right (by nlinarith)]
    rcases le_total C c with l|l
    · exact uniform _ le_rfl hs hC l le_rfl hd (by simp) (by ring)
    exact uniform _ le_rfl hs hc le_rfl (sub_nonneg.mpr l) (by linarith)
      (by simp) (by ring)
  rw [max_eq_right (show s+m*(c+D-C) ≤ s+c+D-C by nlinarith)]
  refine uniform _ (r := min s (C-c-D)) (le_min hs (by linarith)) (min_le_left _ _)
    hc le_rfl hd le_rfl ?_ ?_
  · simp
    linarith [min_le_right s (C-c-D)]
  rcases le_total s (C-c-D) with l|l
  · rw [min_eq_left l,max_eq_left (by linarith)]
    ring
  rw [min_eq_right l,max_eq_right (by linarith)]
  ring

theorem rank (hs : 0 ≤ s) (hc : 0 ≤ c) (hd : 0 ≤ D) (hC : 0 ≤ C) :
    IsLeast (costs (fun _ : J => univ) s c D C) (col m s c D C) :=
  ⟨universal _ hs hc hd hC,fun _ ha => (lower _ (fun i => ⟨i,mem_univ _⟩)
    (fun _ => univ_nonempty) ha).2 (fun _ => rfl)⟩

omit [Fintype J] [Nonempty J] in
theorem gap {n : ℝ} (hn : 1 ≤ n) (hc : 0 ≤ c) :
    col n s c D C - row n s c D C =
    max 0 (min ((n-1)*c) (min ((n-1)*(C-D)) (s+n*c+D-C))) := by
  have eq : (n-1)*c = (s+n*c+D-C)-(s+c+D-C) := by ring
  have ef : (n-1)*(C-D) = (s+n*c+D-C)-(s+n*(c+D-C)) := by ring
  have le : s+c+D-C ≤ s+n*c+D-C := by nlinarith
  unfold col row
  rw [eq,ef]
  grind

theorem examples :
    row 2 2 3 2 5 = 2 ∧ col 2 2 3 2 5 = 5 ∧
    row 3 2 3 3 6 = 2 ∧ col 3 2 3 3 6 = 8 := by
  norm_num [row,col]

end TST.V10.SignalOrder
