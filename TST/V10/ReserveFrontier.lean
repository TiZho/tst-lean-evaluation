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

variable [Nonempty E] [Nonempty I] {c d : V → ℝ} {p : E → ℝ} {a b t : ℝ}

theorem frontier (hc : 0 ≤ c) (hp : 0 ≤ p) :
    (∃ r ∈ plans H w c p, r ≤ a) ↔
      ∀ q ∈ rows p, pairing q w ≤ a + charge c (pressure H q) := by
  constructor
  · rintro ⟨r,hr,l⟩ q hq
    exact sub_le_iff_le_add.mp ((weak H w hc hp (d := dual H w c q) ⟨q,hq,rfl⟩ hr).trans l)
  intro h
  obtain ⟨v,hv,hd⟩ := strong H w hc hp
  obtain ⟨q,hq,rfl⟩ := hd.1
  exact ⟨_,hv.1,sub_le_iff_le_add.mpr (h q hq)⟩

omit [Nonempty I] in
theorem reinforce (hd : 0 ≤ d) (ht : 0 < t)
    (ha : IsGreatest (bounds H w c p) a)
    (hb : IsGreatest (bounds H w (c+t • d) p) b) :
    IsLeast {r | ∃ q ∈ rows p,
      a - dual H w c q + t*charge d (pressure H q) = r} (a-b) ∧
    (b < a ↔ ∀ q ∈ rows p, dual H w c q = a → 0 < charge d (pressure H q)) := by
  have eq (q : E → I → ℝ) :
      dual H w (c+t • d) q = dual H w c q - t*charge d (pressure H q) := by
    simp only [dual,charge,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
      sum_add_distrib,← mul_sum]
    ring
  have up (q : E → I → ℝ) (hq : q ∈ rows p) :
      dual H w c q - t*charge d (pressure H q) ≤ b :=
    (eq q).symm.le.trans (hb.2 ⟨q,hq,rfl⟩)
  obtain ⟨u,hu,eu⟩ := hb.1
  rw [eq] at eu
  constructor
  · refine ⟨⟨u,hu,by linarith⟩,?_⟩
    rintro r ⟨q,hq,rfl⟩
    linarith [up q hq]
  constructor
  · intro l q hq e
    by_contra! h
    linarith [up q hq,mul_nonpos_of_nonneg_of_nonpos ht.le h]
  intro h
  have nn : 0 ≤ charge d (pressure H u) :=
    sum_nonneg fun v _ => mul_nonneg (hd v) (le_max_left _ _)
  have l : dual H w c u ≤ a := ha.2 ⟨u,hu,rfl⟩
  rcases l.eq_or_lt with e|e
  · linarith [mul_pos ht (h u hu e)]
  linarith [mul_nonneg ht.le nn]

omit [Fintype I] [Fintype E] [Fintype V] [Nonempty I] [Nonempty E] in
theorem rate {W T μ : ℝ} (ht : 0 < T) (hm : 0 ≤ μ) :
    W ≤ a + μ*T ↔ max 0 (W-a)/T ≤ μ := by
  rw [div_le_iff₀ ht,max_le_iff]
  constructor
  · exact fun h => ⟨mul_nonneg hm ht.le,by linarith⟩
  exact fun h => by linarith [h.2]

/-- Zero-duration groups are tested separately before dividing. -/
theorem rateFrontier {G : Type*} (W T : G → ℝ) (ht : 0 ≤ T) {μ : ℝ} (hm : 0 ≤ μ) :
    (∀ g, W g ≤ a + μ*T g) ↔
      (∀ g, T g = 0 → W g ≤ a) ∧ (∀ g, 0 < T g → max 0 (W g-a)/T g ≤ μ) := by
  constructor
  · intro h
    exact ⟨fun g e => by simpa [e] using h g,fun g t => (rate t hm).mp (h g)⟩
  rintro ⟨z,l⟩ g
  rcases (ht g).eq_or_lt with e|e
  · simpa [show T g = 0 from e.symm] using z g e.symm
  exact (rate e hm).mpr (l g e)

/-- Nonnegative histories allow a dual witness to ignore all zero demands. -/
theorem supported (hc : 0 ≤ c) (hp : 0 ≤ p) (hH : 0 ≤ H) :
    ∃ a, IsLeast (plans H w c p) a ∧
      IsGreatest {r | ∃ q ∈ rows p, (∀ e i, w e i = 0 → q e i = 0) ∧ dual H w c q = r} a := by
  obtain ⟨a,ha,da⟩ := strong H w hc hp
  obtain ⟨q,hq,eq⟩ := da.1
  let u := fun e i => if w e i = 0 then 0 else q e i
  have le (e : E) (i : I) : u e i ≤ q e i := by
    unfold u
    split
    · exact (hq e).1 i
    exact le_rfl
  have hu : u ∈ rows p := by
    intro e
    refine ⟨fun i => ?_,(sum_le_sum fun i _ => le e i).trans (hq e).2⟩
    unfold u
    split
    · exact le_rfl
    exact (hq e).1 i
  have cost : charge c (pressure H u) ≤ charge c (pressure H q) := by
    apply sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ (hc v)
    apply max_le_max le_rfl
    apply sup'_le
    intro e _
    exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le e i) (hH v i))
      (le_sup' (pressure H q v) (mem_univ e))
  have base : pairing u w = pairing q w := by
    refine sum_congr rfl fun e _ => sum_congr rfl fun i _ => ?_
    by_cases h : w e i = 0 <;> simp [u,h]
  refine ⟨a,ha,⟨u,hu,fun e i h => by simp [u,h],?_⟩,?_⟩
  · refine le_antisymm (da.2 ⟨u,hu,rfl⟩) ?_
    unfold dual at eq ⊢
    linarith
  rintro r ⟨y,hy,_,rfl⟩
  exact da.2 ⟨y,hy,rfl⟩

end TST.V10.Anticipation
