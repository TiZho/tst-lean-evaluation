module

public import TST.V10.ReserveDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Anticipation
open Finset
open scoped Classical

variable {E I V : Type*} [Fintype E] [Fintype I] [Fintype V]
variable (H : V → I → ℝ) (w : E → I → ℝ)

variable [Nonempty E] [Nonempty I] {c : V → ℝ} {a : ℝ}

theorem saturated (hc : 0 ≤ c) (ha : a ∈ plans H w c 1) (pos : 0 < a)
    {q : E → I → ℝ} (hq : q ∈ rows 1) (eq : dual H w c q = a) :
    ∃ r, ∑ i, q r i = 1 := by
  obtain ⟨r,_,hr⟩ := exists_mem_eq_sup' univ_nonempty (fun e => ∑ i, q e i)
  let m := ∑ i, q r i
  have hm : 0 ≤ m := sum_nonneg fun i _ => (hq r).1 i
  have hq' : q ∈ rows (fun _ => m) := fun e => ⟨(hq e).1,
    (le_sup' (fun k => ∑ i, q k i) (mem_univ e)).trans_eq hr⟩
  have ha' : m*a ∈ plans H w c (fun _ => m) := by
    obtain ⟨x,hx,z,hz,h,rfl⟩ := ha
    exact ⟨x,hx,z,hz,h,by simp [mul_sum]⟩
  have le : a ≤ m*a := weak H w hc (fun _ => hm) ⟨q,hq',eq⟩ ha'
  exact ⟨r,le_antisymm (hq r).2 (le_of_mul_le_mul_right (by rwa [one_mul]) pos)⟩

def common (o : E) (b : ℝ) (e : E) (i : I) := if e = o then b else w e i

omit [Nonempty I] in
theorem shift (o : E) (b : ℝ) (q : E → I → ℝ) :
    dual H (common w o b) c q = dual H (common w o 0) c q + (∑ i, q o i)*b := by
  have eq : pairing q (common w o b) = pairing q (common w o 0) + (∑ i, q o i)*b := by
    unfold pairing
    rw [← sum_erase_add _ _ (mem_univ o),← sum_erase_add _ (fun e =>
      ∑ i, q e i * common w o 0 e i) (mem_univ o)]
    have he : ∑ e ∈ univ.erase o, ∑ i, q e i * common w o b e i =
        ∑ e ∈ univ.erase o, ∑ i, q e i * common w o 0 e i :=
      sum_congr rfl fun e h => by simp [common,(mem_erase.mp h).1]
    rw [he]
    simp [common,sum_mul]
  unfold dual
  rw [eq]
  ring

theorem normalize (hc : 0 ≤ c) (o : E) {b : ℝ} (hb : 0 ≤ b)
    (ha : a ∈ plans H (common w o b) c 1) (pos : 0 < a)
    (hd : a ∈ bounds H (common w o b) c 1) :
    ∃ q ∈ rows (1 : E → ℝ), (∑ i, q o i) = 1 ∧ dual H (common w o 0) c q + b = a := by
  obtain ⟨q,hq,eq⟩ := hd
  obtain ⟨r,hr⟩ := saturated H _ hc ha pos hq eq
  let k := fun e => if e = o then r else e
  let u := fun e => q (k e)
  have hu : u ∈ rows 1 := fun e => hq (k e)
  have mass : ∑ i, u o i = 1 := by simpa [u,k] using hr
  have cost : charge c (pressure H u) ≤ charge c (pressure H q) := by
    apply sum_le_sum
    intro v _
    exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (sup'_le _ _ fun e _ =>
      le_sup' (pressure H q v) (mem_univ (k e)))) (hc v)
  have base : pairing u (common w o 0) = pairing q (common w o 0) := by
    apply sum_congr rfl
    intro e _
    by_cases h : e = o <;> simp [u,k,common,h]
  refine ⟨u,hu,mass,le_antisymm ?_ ?_⟩
  · have h := weak H _ hc (show 0 ≤ (1 : E → ℝ) from fun _ => zero_le_one)
      (d := dual H (common w o b) c u) ⟨u,hu,rfl⟩ ha
    rwa [shift,mass,one_mul] at h
  rw [shift] at eq
  have le := mul_le_mul_of_nonneg_right (show ∑ i, q o i ≤ 1 from (hq o).2) hb
  unfold dual at eq ⊢
  linarith

/-- Probe a sufficiently large load, then reuse the same signed number at every load. -/
theorem signed (hc : 0 ≤ c) (o : E) {K : ℝ} (hK : 0 ≤ K) (pos : 0 < a)
    (ha : IsLeast (plans H (common w o K) c 1) a) :
    IsGreatest {d | ∃ q ∈ rows (1 : E → ℝ), (∑ i, q o i) = 1 ∧
        dual H (common w o 0) c q = d} (a-K) ∧
    ∀ b : ℝ, 0 ≤ b → IsLeast (plans H (common w o b) c 1) (max 0 (b+(a-K))) := by
  have hp : 0 ≤ (1 : E → ℝ) := fun _ => zero_le_one
  obtain ⟨v,hv,dv⟩ := strong H (common w o K) hc hp
  have ev := hv.unique ha
  subst v
  obtain ⟨q,hq,mq,eq⟩ := normalize H w hc o hK ha.1 pos dv.1
  have upper (u : E → I → ℝ) (hu : u ∈ rows 1) (mu : ∑ i, u o i = 1) :
      dual H (common w o 0) c u ≤ a-K := by
    have le : dual H (common w o K) c u ≤ a := dv.2 ⟨u,hu,rfl⟩
    rw [shift,mu,one_mul] at le
    linarith
  refine ⟨⟨⟨q,hq,mq,by linarith⟩,?_⟩,?_⟩
  · rintro d ⟨u,hu,mu,rfl⟩
    exact upper u hu mu
  intro b hb
  obtain ⟨v,hv,dv⟩ := strong H (common w o b) hc hp
  have le : dual H (common w o b) c q ≤ v := dv.2 ⟨q,hq,rfl⟩
  rw [shift,mq,one_mul] at le
  have nn : 0 ≤ v := by
    obtain ⟨x,_,z,hz,_,e⟩ := hv.1
    rw [← e]
    exact sum_nonneg fun i _ => mul_nonneg (hp i) (hz i)
  suffices v = max 0 (b+(a-K)) by rwa [← this]
  refine le_antisymm ?_ (max_le nn (by linarith))
  rcases nn.eq_or_lt with h|h
  · exact h.symm.le.trans (le_max_left _ _)
  obtain ⟨u,hu,mu,eu⟩ := normalize H w hc o hb hv.1 h dv.1
  exact le_max_of_le_right (by linarith [upper u hu mu])

theorem moduleLaw (hc : 0 ≤ c) (inc : ∀ v i, H v i ≤ 1) (o : E) :
    ∃ σ : ℝ, IsGreatest {d | ∃ q ∈ rows (1 : E → ℝ), (∑ i, q o i) = 1 ∧
        dual H (common w o 0) c q = d} σ ∧
    ∀ b : ℝ, 0 ≤ b → IsLeast (plans H (common w o b) c 1) (max 0 (b+σ)) := by
  let K := (∑ v, c v) + 1
  have hK : 0 ≤ K := add_nonneg (sum_nonneg fun v _ => hc v) zero_le_one
  obtain ⟨a,ha,_⟩ := strong H (common w o K) hc (show 0 ≤ (1 : E → ℝ) from fun _ => zero_le_one)
  refine ⟨a-K,signed H w hc o hK ?_ ha⟩
  obtain ⟨x,hx,z,hz,h,eq⟩ := ha.1
  have i := Classical.arbitrary I
  have le : ∑ v, H v i * x v o ≤ ∑ v, c v := by
    apply sum_le_sum
    intro v _
    exact (mul_le_of_le_one_left ((hx v).1 o) (inc v i)).trans
      ((single_le_sum (f := x v) (fun e _ => (hx v).1 e) (mem_univ o)).trans (hx v).2)
  have ho := h o i
  simp [residual,common,K] at ho
  simp at eq
  linarith [single_le_sum (f := z) (fun e _ => hz e) (mem_univ o)]

end TST.V10.Anticipation
