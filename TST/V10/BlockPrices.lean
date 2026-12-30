module

public import TST.V10.BlockPolicy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Block
open Finset
open scoped Classical

variable (p : Tariff)

/-- Waiting with reusable work: a hit absorbs the preparation in the full price. -/
def ready (w : ℝ) : Menu := fun _ m c h =>
  (m = true ∧ c = p.d ∧ h = 0) ∨ (m = false ∧ c = p.s+w ∧ h = 0)

def choice (w a : ℕ → ℝ) : Menu := fun i m c h =>
  ready p (w i) i m c h ∨ (m = false ∧ c = p.s+a i ∧ h = a i)

theorem constant_price {w : ℝ} (pos : 0 ≤ w) (cap : p.s+w ≤ p.d) (B : ℝ) (n : ℕ) :
    IsLeast (budgets p B (ready p w) n)
      (min (B+n*p.d) (B+n*(p.s+w)+p.up+p.down)) := by
  have h := optimum p (menu := ready p w) (q := fun _ => w)
    (fun _ => Or.inl ⟨rfl,rfl,rfl⟩) (fun _ => ⟨0,Or.inr ⟨rfl,rfl,rfl⟩,pos⟩)
    (by rintro i m c h (⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩) <;> simp)
    (fun _ => pos) (fun _ => cap) B n
  simpa [ordinary] using h

/-- 8.6. Strict improvement over constant detail is possible exactly here. -/
theorem cheaper {w : ℝ} (pos : 0 ≤ w) (cap : p.s+w ≤ p.d) (B : ℝ) (n : ℕ) :
    (∃ R ∈ budgets p B (ready p w) n, R < B+n*p.d) ↔
      p.up+p.down < n*(p.d-p.s-w) := by
  have h := constant_price p pos cap B n
  constructor
  · rintro ⟨R,g,lt⟩
    have := (min_lt_iff.mp ((h.2 g).trans_lt lt)).resolve_left (lt_irrefl _)
    linarith
  intro lt
  exact ⟨_,h.1,min_lt_of_right_lt (by linarith)⟩

def forced : Menu := fun _ m c h => m = true ∧ c = p.d ∧ h = 0

theorem too_late (B : ℝ) (n : ℕ) :
    IsLeast (budgets p B (forced p) n) (B+n*p.d) := by
  refine ⟨⟨true,all_detail p (fun _ => ⟨rfl,rfl,rfl⟩) n _ le_rfl⟩,?_⟩
  intro R g
  have h := lower p (q := fun _ => p.d-p.s)
    (menu := forced p) (by rintro i m c h ⟨rfl,rfl,rfl⟩; simp) (by intro; linarith) g
  simp [ordinary] at h
  rcases h with h|h <;> linarith [p.enter,p.exit]

/-- 8.7. Buying information costs a even on a hit. It can be combined
across dates with refundable preparation, without knowing the start date. -/
theorem variable_price (w a : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (cap : ∀ i, p.s+w i ≤ p.d) (B : ℝ) (n : ℕ) :
    IsLeast (budgets p B (choice p w a) n)
      (min (B+n*p.d) (B+ordinary p (fun i => min (w i) (a i)) n+p.up+p.down)) := by
  apply optimum
  · exact fun _ => Or.inl (Or.inl ⟨rfl,rfl,rfl⟩)
  · intro i
    rcases le_total (w i) (a i) with h|h
    · rw [min_eq_left h]
      exact ⟨0,Or.inl (Or.inr ⟨rfl,rfl,rfl⟩),hw i⟩
    rw [min_eq_right h]
    exact ⟨a i,Or.inr ⟨rfl,rfl,rfl⟩,le_rfl⟩
  · rintro i m c h ((⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩)|⟨rfl,rfl,rfl⟩) <;> simp
  · exact fun i => le_min (hw i) (ha i)
  exact fun i => (add_le_add_right (min_le_left _ _) _).trans (cap i)

def workshop : Tariff := ⟨1,5,2,2,by norm_num,by norm_num,by norm_num⟩
def alternating (i : ℕ) : ℝ := if i % 2 = 0 then 3 else 1

theorem ten_lots :
    IsLeast (budgets workshop 10 (ready workshop 0) 8) 22 ∧
    IsLeast (budgets workshop 10 (ready workshop 2) 8) 38 ∧
    IsLeast (budgets workshop 10 (forced workshop) 8) 50 ∧
    IsLeast (budgets workshop 10 (choice workshop (fun _ => 2) alternating) 8) 34 := by
  refine ⟨?_,?_,?_,?_⟩
  · convert constant_price workshop (w := 0) le_rfl (by norm_num [workshop]) 10 8 using 1
    norm_num [workshop,min_def]
  · convert constant_price workshop (w := 2) (by norm_num) (by norm_num [workshop]) 10 8 using 1
    norm_num [workshop,min_def]
  · convert too_late workshop 10 8 using 1
    norm_num [workshop]
  · convert variable_price workshop (fun _ => 2) alternating (by intro; norm_num)
      (by intro i; unfold alternating; split <;> norm_num) (by intro; norm_num [workshop])
      10 8 using 1
    norm_num [workshop,ordinary,sum_range_succ,alternating,min_def]

end TST.V10.Block
