module

public import TST.V10.ReserveSimplex
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Sensitivity
open Finset
open scoped Classical


open Filter Topology
variable {J : Type*} [Fintype J] [Nonempty J]

def peak (f : J → ℝ) := univ.sup' univ_nonempty f

theorem le_peak (f : J → ℝ) (i : J) : f i ≤ peak f := le_sup' f (mem_univ i)

theorem active (f : J → ℝ) : (univ.filter fun i => f i = peak f).Nonempty := by
  obtain ⟨i,m,e⟩ := exists_mem_eq_sup' univ_nonempty f
  exact ⟨i,mem_filter.mpr ⟨m,e.symm⟩⟩

def slope (f d : J → ℝ) := (univ.filter fun i => f i = peak f).sup' (active f) d

def localLine (F : ℝ → ℝ) (a t : ℝ) :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), F h = a+h*t

theorem limit {F : ℝ → ℝ} {a t : ℝ} (l : localLine F a t) :
    Tendsto (fun h => (F h-a)/h) (𝓝[>] (0:ℝ)) (𝓝 t) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [l,self_mem_nhdsWithin] with h e pos
  have hp : 0 < h := pos
  rw [e]
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ hp.ne']

/-- At a tie, take the largest slope among all maximizers. -/
theorem envelope (f d : J → ℝ) (F : J → ℝ → ℝ)
    (l : ∀ i, localLine (F i) (f i) (d i)) :
    localLine (fun h => peak (fun i => F i h)) (peak f) (slope f d) := by
  obtain ⟨j,hj,e⟩ := exists_mem_eq_sup' (active f) d
  have eq := (mem_filter.mp hj).2
  have all : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, F i h ≤ peak f+h*slope f d := by
    apply eventually_all.mpr
    intro i
    rcases (le_peak f i).eq_or_lt with hi|hi
    · have le : d i ≤ slope f d := le_sup' d (mem_filter.mpr ⟨mem_univ i,hi⟩)
      filter_upwards [l i,self_mem_nhdsWithin] with h u pos
      rw [u,hi]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left le (show 0 < h from pos).le)
    have near : ∀ᶠ h in 𝓝 (0:ℝ), f i+h*d i < peak f+h*slope f d :=
      (isOpen_lt (by fun_prop : Continuous (fun h : ℝ => f i+h*d i))
        (by fun_prop : Continuous (fun h : ℝ => peak f+h*slope f d))).mem_nhds (by simpa)
    filter_upwards [l i,near.filter_mono nhdsWithin_le_nhds] with h u v
    exact u.le.trans v.le
  unfold localLine
  filter_upwards [all,l j] with h u v
  apply le_antisymm (sup'_le _ _ fun i _ => u i)
  change peak f+h*slope f d ≤ peak _
  rw [show slope f d = d j from e,← eq,← v]
  exact le_peak (fun i => F i h) j

theorem directional (f d : J → ℝ) :
    Tendsto (fun h => (peak (fun j => f j+h*d j)-peak f)/h)
      (𝓝[>] (0:ℝ)) (𝓝 (slope f d)) :=
  limit (envelope f d (fun j h => f j+h*d j) (fun _ => Eventually.of_forall fun _ => rfl))

/-- The domain inequalities can be included as additional rows with their
    own offsets, so zero and negative slopes require no division. -/
theorem margin (f d : J → ℝ) {a t : ℝ} (ht : 0 ≤ t) (ha : peak f ≤ a) :
    peak (fun i => f i+t*d i) ≤ a ↔ ∀ i, 0 < d i → t ≤ (a-f i)/d i := by
  constructor
  · intro l i pos
    have h : f i+t*d i ≤ a := (le_peak _ i).trans l
    exact (le_div_iff₀ pos).mpr (by linarith)
  intro h
  apply sup'_le
  intro i _
  rcases le_or_gt (d i) 0 with l|l
  · linarith [(le_peak f i).trans ha,mul_nonpos_of_nonneg_of_nonpos ht l]
  linarith [(le_div_iff₀ l).mp (h i l)]

theorem interaction (r s : ℝ) :
    max 0 (r+s)-max 0 r-max 0 s =
      if r*s < 0 then -min |r| |s| else 0 := by
  simp only [mul_neg_iff,abs_eq_max_neg]
  grind

/-- Nested changes of active scenario and active certificate, formula (20).
    The finite dual vertices are fixed on the ray. -/
theorem collective {I T : Type*} [Fintype I] [Fintype T] [Nonempty T]
    (q : J → I → ℝ) (f d : I → T → ℝ) :
    Tendsto (fun h : ℝ =>
      (peak (fun j => ∑ i, q j i * peak (fun t => f i t + h*d i t)) -
       peak (fun j => ∑ i, q j i * peak (f i)))/h)
      (𝓝[>] (0:ℝ)) (𝓝 (slope (fun j => ∑ i, q j i * peak (f i))
        (fun j => ∑ i, q j i * slope (f i) (d i)))) := by
  apply limit
  apply envelope (F := fun j h => ∑ i, q j i * peak (fun t => f i t + h*d i t))
  intro j
  have l : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, peak (fun t => f i t + h*d i t) =
      peak (f i)+h*slope (f i) (d i) :=
    eventually_all.mpr fun i => envelope _ _ (fun t h => f i t + h*d i t)
      (fun _ => Eventually.of_forall fun _ => rfl)
  unfold localLine
  filter_upwards [l] with h lh
  simp only [lh,mul_add,sum_add_distrib,mul_sum,mul_left_comm h]

end TST.V10.Sensitivity
