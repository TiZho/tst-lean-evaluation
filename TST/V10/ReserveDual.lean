module

public import TST.V10.ReserveSimplex
public import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Anticipation
open Finset
open scoped Classical

variable {E I V : Type*} [Fintype E] [Fintype I] [Fintype V]
variable (H : V → I → ℝ) (w : E → I → ℝ)

/-- H is the incidence matrix of histories. One allocation per window. -/
def residual (x : V → E → ℝ) (e : E) (i : I) := w e i - ∑ v, H v i * x v e
def pressure (q : E → I → ℝ) (v : V) (e : E) := ∑ i, q e i * H v i
def pay (x : V → E → ℝ) (q : E → I → ℝ) := pairing q (residual H w x)

theorem swap (x : V → E → ℝ) (q : E → I → ℝ) :
    pay H w x q = pairing q w - pairing x (pressure H q) := by
  simp only [pay,pairing,residual,pressure,mul_sub,sum_sub_distrib,mul_sum]
  congr 1
  symm
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun v _ => by ring

theorem combo (x y f : E → I → ℝ) (a b : ℝ) :
    pairing (a • x + b • y) f = a * pairing x f + b * pairing y f := by
  simp only [pairing,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,← mul_sum]

variable {c : V → ℝ} {p : E → ℝ}
theorem saddle (hc : 0 ≤ c) (hp : 0 ≤ p) :
    ∃ x ∈ rows c, ∃ q ∈ rows p, IsSaddlePointOn (rows c) (rows p) (pay H w) x q := by
  apply Sion.exists_isSaddlePointOn ⟨0,rows_zero hc⟩ (rows_convex _) (rows_compact _)
    _ _ (rows_convex _) ⟨0,rows_zero hp⟩ (rows_compact _)
  all_goals
    first
    | intro x _
      exact (show Continuous (pay H w x) by unfold pay pairing; fun_prop).continuousOn.upperSemicontinuousOn
    | intro q _
      exact (show Continuous (fun x => pay H w x q) by unfold pay pairing residual; fun_prop).continuousOn.lowerSemicontinuousOn
    | intro x _
      apply ConcaveOn.quasiconcaveOn
      refine ⟨rows_convex _,?_⟩
      intro q _ r _ a b _ _ _
      simp only [pay,combo,smul_eq_mul,le_refl]
    | intro q _
      apply ConvexOn.quasiconvexOn
      refine ⟨rows_convex _,?_⟩
      intro x _ y _ a b _ _ hab
      simp only [swap,combo,smul_eq_mul]
      nlinarith [congrArg (fun t => t * pairing q w) hab]

variable [Nonempty E] [Nonempty I]
def dual (c : V → ℝ) (q : E → I → ℝ) := pairing q w - charge c (pressure H q)

def plans (c : V → ℝ) (p : E → ℝ) : Set ℝ :=
  {a | ∃ x ∈ rows c, ∃ z : E → ℝ, 0 ≤ z ∧ (∀ e i, residual H w x e i ≤ z e) ∧
    ∑ e, p e * z e = a}

def bounds (c : V → ℝ) (p : E → ℝ) : Set ℝ :=
  {a | ∃ q ∈ rows p, dual H w c q = a}

theorem weak (hc : 0 ≤ c) (hp : 0 ≤ p) {a d : ℝ}
    (hd : d ∈ bounds H w c p) (ha : a ∈ plans H w c p) : d ≤ a := by
  obtain ⟨q,hq,rfl⟩ := hd
  obtain ⟨x,hx,z,hz,h,rfl⟩ := ha
  calc
    _ ≤ pay H w x q := by
      rw [swap]
      exact sub_le_sub_left ((support hc _).2 ⟨x,hx,rfl⟩) _
    _ ≤ charge p (residual H w x) := (support hp _).2 ⟨q,hq,rfl⟩
    _ ≤ _ := sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (max_le (hz e) (sup'_le _ _ fun i _ => h e i)) (hp e)

/-- Both witnesses are attained, including when a budget or a price vanishes. -/
theorem strong (hc : 0 ≤ c) (hp : 0 ≤ p) :
    ∃ a, IsLeast (plans H w c p) a ∧ IsGreatest (bounds H w c p) a := by
  obtain ⟨x,hx,q,hq,hs⟩ := saddle H w hc hp
  obtain ⟨r,hr,er⟩ := (support hp (residual H w x)).1
  obtain ⟨y,hy,ey⟩ := (support hc (pressure H q)).1
  have ha : charge p (residual H w x) ∈ plans H w c p :=
    ⟨x,hx,fun e => peak (residual H w x e),fun e => le_max_left _ _,
      fun e i => (le_sup' _ (mem_univ i)).trans (le_max_right _ _),rfl⟩
  have hd : dual H w c q ∈ bounds H w c p := ⟨q,hq,rfl⟩
  have h := hs y hy r hr
  rw [swap H w y,ey] at h
  change pairing r _ ≤ _ at h
  rw [er] at h
  have eq := le_antisymm h (weak H w hc hp hd ha)
  change _ = dual H w c q at eq
  rw [← eq] at hd
  exact ⟨_,⟨ha,fun _ hb => weak H w hc hp hd hb⟩,hd,fun _ hb => weak H w hc hp hb ha⟩

end TST.V10.Anticipation
