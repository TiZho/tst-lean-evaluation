module

public import TST.V10.BankPolicy
public import TST.V10.TimedReserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Bank
open Finset
open scoped Classical

open Route Trust

def ready (t b u v : ℝ) : Route → Prop
  | A => 2 ≤ b ∧ t+1+1200/200 ≤ 12
  | B => 3 ≤ b ∧ t+1+1200/(150+u) ≤ 12
  | C => 4 ≤ b ∧ t+1+1200/(120+v) ≤ 12

variable {t b u v : ℝ}

theorem time_test {w : ℝ} (pos : 0 < w) :
    t+1+1200/w ≤ 12 ↔ 1200 ≤ (11-t)*w := by
  rw [← div_le_iff₀ pos]
  constructor <;> intro <;> linarith

theorem nominal (o : Report) :
    Serve o 0 (ready t b 0 0) ↔ 2 ≤ b ∧ t ≤ 5 := by
  rw [no_loss]
  constructor
  · rintro ⟨p,h⟩
    cases p <;> norm_num [ready] at h <;> constructor <;> linarith
  · rintro ⟨a,h⟩
    exact ⟨A,a,by linarith⟩

theorem bit_time (hu : 0 ≤ u) :
    Serve bit 1 (ready t b u 0) ↔
      3 ≤ b ∧ t ≤ 5 ∧ 1200 ≤ (11-t)*(150+u) := by
  rw [one_bit]
  have pos : 0 < 150+u := by linarith
  constructor
  · rintro ⟨⟨_,x⟩,⟨a,h⟩|⟨a,h⟩⟩
    · exact ⟨a,by linarith,(time_test pos).mp h⟩
    · have ht : t ≤ 1 := by linarith
      refine ⟨by linarith,by linarith,?_⟩
      nlinarith [mul_nonneg (show 0 ≤ 11-t by linarith) hu]
  · rintro ⟨a,x,h⟩
    exact ⟨⟨by linarith,by linarith⟩,Or.inl ⟨a,(time_test pos).mpr h⟩⟩

theorem bit_limit : Serve bit 1 (ready t b 0 0) ↔ 3 ≤ b ∧ t ≤ 3 := by
  rw [bit_time le_rfl]
  constructor
  · rintro ⟨a,_,h⟩
    exact ⟨a,by linarith⟩
  · rintro ⟨a,h⟩
    exact ⟨a,by linarith,by linarith⟩

theorem full_one : Serve id 1 (ready t b 0 0) ↔ 3 ≤ b ∧ t ≤ 3 := by
  rw [complete_report]
  constructor
  · intro win
    obtain ⟨p,out,h⟩ := win {A} (by simp)
    cases p
    · exact (out (mem_singleton_self _)).elim
    · exact ⟨h.1,by linarith [h.2]⟩
    · exact ⟨by linarith [h.1],by linarith [h.2]⟩
  · intro h
    obtain ⟨π,a⟩ := decoder.mp (bit_limit.mpr h)
    exact fun F hf => ⟨_,a F hf⟩

theorem full_two : Serve id 2 (ready t b 0 0) ↔ 4 ≤ b ∧ t ≤ 1 := by
  rw [two_full]
  simp only [ready]
  constructor
  · rintro ⟨_,_,a,h⟩
    exact ⟨a,by linarith⟩
  · rintro ⟨a,h⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,a,by linarith⟩

theorem extra_B (hu : 0 ≤ u) : Serve bit 1 (ready 4 4 u 0) ↔ 150/7 ≤ u := by
  rw [bit_time hu]
  constructor
  · rintro ⟨_,_,h⟩
    linarith
  · intro h
    exact ⟨by norm_num,by norm_num,by linarith⟩

theorem extra_C {δ : ℝ} (hi : δ ≤ 2) (hv : 0 ≤ v) :
    Serve id 2 (ready (1+δ) 4 0 v) ↔ 120*δ/(10-δ) ≤ v := by
  rw [two_full,div_le_iff₀ (show 0 < 10-δ by linarith)]
  simp only [ready,time_test (show 0 < 120+v by linarith)]
  constructor
  · rintro ⟨_,_,_,h⟩
    nlinarith
  · intro h
    refine ⟨⟨by norm_num,by linarith⟩,⟨by norm_num,by linarith⟩,le_rfl,?_⟩
    nlinarith

theorem threshold {o : Report} {r : Route → Prop} {n : ℕ}
    (ok : Serve o n r) (fail : ¬ Serve o (n+1) r) :
    margin (histories o) weight (fun F p => p ∉ F ∧ r p) = ↑((n+1 : ℕ) : ℝ) := by
  apply Frontier.ext_budget
  intro b
  rw [← not_lt,margin_iff,WithTop.coe_le_coe]
  constructor
  · intro h
    by_contra! lt
    apply h
    obtain ⟨π,hπ⟩ := decoder.mp ok
    refine ⟨π,?_⟩
    intro y F hF
    obtain ⟨a,e⟩ := mem_filter.mp hF
    have le : F.card < n+1 := by exact_mod_cast (show (F.card : ℝ) < ↑(n+1 : ℕ) from e.trans_lt lt)
    rw [← (mem_filter.mp a).2]
    exact hπ F (Nat.le_of_lt_succ le)
  · rintro le ⟨π,h⟩
    apply fail
    apply decoder.mpr
    refine ⟨π,fun F hF => h (o F) F (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,?_⟩)⟩
    exact le_trans (by exact_mod_cast hF : (F.card : ℝ) ≤ ↑(n+1 : ℕ)) le

def opening (o : Report) :=
  margin (histories o) weight (fun F p => p ∉ F ∧ ready 0 4 0 0 p)

theorem information_loss :
    opening id = ↑(3:ℝ) ∧ opening bit = ↑(2:ℝ) ∧ opening blind = ↑(1:ℝ) := by
  have a := threshold (o:=id) (r:=ready 0 4 0 0) (n:=2)
    (full_two.mpr (by norm_num)) exhausted
  have b := threshold (o:=bit) (r:=ready 0 4 0 0) (n:=1)
    (bit_limit.mpr (by norm_num)) two_bit_fails
  have c := threshold (o:=blind) (r:=ready 0 4 0 0) (n:=0)
    ((nominal blind).mpr (by norm_num)) (blind_fails le_rfl)
  unfold opening
  norm_num at a b c ⊢
  exact ⟨a,b,c⟩

end TST.V10.Bank
