module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace TST.V10.Credit
open Finset
open scoped Classical

/-! 8.2. An edge carries its signed net debit. F bounds the set of departure
vertices, not the endpoints. Split an edge to test an intermediate balance. -/
variable {X : Type*} (E : X → X → ℝ → Prop)

inductive Path (F : Finset X) : X → X → ℝ → Prop
  | stop (x) : Path F x x 0
  | step {x y z a b} : x ∈ F → E x y a → Path F y z b → Path F x z (a+b)

variable {E} {F : Finset X} {x y z : X} {a b : ℝ}

theorem append (p : Path E F x y a) (q : Path E F y z b) : Path E F x z (a+b) := by
  induction p with
  | stop => simpa
  | step h e _ ih => rw [add_assoc]; exact .step h e (ih q)

theorem enlarge (p : Path E F x y a) {G : Finset X} (sub : F ⊆ G) : Path E G x y a := by
  induction p with
  | stop => exact .stop _
  | step h e _ ih => exact .step (sub h) e ih

theorem last_exit (p : Path E F x y a) (u : X) :
    Path E (F.erase u) x y a ∨
    ∃ z b c d, Path E F x u b ∧ E u z c ∧ Path E (F.erase u) z y d ∧ a = b+c+d := by
  induction p with
  | stop => exact Or.inl (.stop _)
  | @step x v y a b hx edge _ ih =>
    rcases ih with q | ⟨z,r,c,d,h,e,t,eq⟩
    · by_cases eq : x = u
      · subst x
        exact Or.inr ⟨v,0,a,b,.stop _,edge,q,by simp⟩
      exact Or.inl (.step (mem_erase.mpr ⟨eq,hx⟩) edge q)
    exact Or.inr ⟨z,a+r,c,d,.step hx edge h,e,t,by linarith⟩

variable [Fintype X]

def costs (E : X → X → ℝ → Prop) (s : X) : Set ℝ :=
  {c | ∃ t, Path E univ s t c}

def noDrain (E : X → X → ℝ → Prop) (s : X) :=
  ∀ u r c, Path E univ s u r → Path E univ u u c → c ≤ 0

theorem path_bound {s : X} {K : ℝ} (pos : 0 ≤ K) (cap : ∀ i j w, E i j w → w ≤ K)
    (ok : noDrain E s) (reach : Path E univ s x b) (p : Path E F x y a) :
    a ≤ F.card * K := by
  induction F using Finset.strongInductionOn generalizing x y a b with
  | _ F ih =>
    cases p with
    | stop => exact mul_nonneg (Nat.cast_nonneg _) pos
    | @step x v y c d hx edge tail =>
      have est (u : X) (r w t : ℝ) (loop : Path E F x x r)
          (e : E x u w) (q : Path E (F.erase x) u y t) :
          r+w+t ≤ F.card * K := by
        have h := ok x b r reach (enlarge loop (subset_univ _))
        have next := append reach (Path.step (mem_univ _) e (.stop _))
        have le := ih _ (erase_ssubset hx) next q
        have eq : ((F.erase x).card : ℝ) + 1 = F.card := by
          exact_mod_cast card_erase_add_one hx
        rw [← eq,add_mul,one_mul]
        linarith [cap x u w e]
      rcases last_exit tail x with q | ⟨u,r,w,t,back,e,q,eq⟩
      · simpa using est v 0 c d (.stop _) edge q
      linarith [est u (c+r) w t (.step hx edge back) e q]

theorem finite_iff (s : X) {K : ℝ} (pos : 0 ≤ K) (cap : ∀ i j w, E i j w → w ≤ K) :
    BddAbove (costs E s) ↔ noDrain E s := by
  constructor
  · rintro ⟨B,hB⟩ u r c reach loop
    by_contra! h
    obtain ⟨n,hn⟩ := exists_nat_gt ((B-r)/c)
    have rep (i : ℕ) : Path E univ s u (r+i*c) := by
      induction i with
      | zero => simpa
      | succ i ih => rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]; exact append ih loop
    have le : r+n*c ≤ B := hB ⟨u,rep n⟩
    linarith [(div_lt_iff₀ h).mp hn]
  · intro ok
    refine ⟨(univ : Finset X).card * K,?_⟩
    rintro a ⟨t,p⟩
    exact path_bound pos cap ok (.stop s) p

theorem least_credit (s : X) (h : BddAbove (costs E s)) :
    IsLeast {R : ℝ | ∀ t c, Path E univ s t c → 0 ≤ R-c} (sSup (costs E s)) := by
  refine ⟨fun t c p => sub_nonneg.mpr (le_csSup h ⟨t,p⟩),?_⟩
  intro R safe
  apply csSup_le (show (costs E s).Nonempty from ⟨0,s,.stop _⟩)
  rintro a ⟨t,p⟩
  exact sub_nonneg.mp (safe t a p)

end TST.V10.Credit
