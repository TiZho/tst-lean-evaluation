module

public import TST.CutPeak
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.Capacity
open Finset

variable {J I K : Type*} [DecidableEq J] [Fintype I] [Fintype K]
variable {p : I → Finset J} {c : I → ℝ} {q : K → Finset J} {b : K → ℝ}

/-- Z17. Resources with no usable port have zero observable weight. -/
def weight (p : I → Finset J) (c : I → ℝ) (B : Finset J) :=
  ∑ i, if p i = B then (if B.Nonempty then c i else 0) else 0

@[simp] theorem weight_empty (p : I → Finset J) (c : I → ℝ) :
    weight p c ∅ = 0 := by simp [weight]

theorem weight_nonneg (p : I → Finset J) (hc : 0 ≤ c) : 0 ≤ weight p c := by
  intro B
  exact sum_nonneg fun i _ => by split_ifs <;> first | exact hc i | exact le_rfl

private theorem sum_weights (p : I → Finset J) (c : I → ℝ) (s : Finset (Finset J)) :
    ∑ B ∈ s, weight p c B =
      ∑ i, if p i ∈ s then (if (p i).Nonempty then c i else 0) else 0 := by
  unfold weight
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_ite_eq _ _ _

variable [Fintype J]

theorem cut_by_profiles (p : I → Finset J) (c : I → ℝ) (A : Finset J) :
    cut p c A = ∑ B ∈ univ.filter (fun B => (A ∩ B).Nonempty), weight p c B := by
  rw [sum_weights]
  apply sum_congr rfl
  intro i _
  simp only [mem_filter, mem_univ, true_and, contribution]
  split
  next h => exact (ite_eq_left (h.mono inter_subset_right)).symm
  next => rfl

/-- Subtracting the complementary cut counts precisely the nonempty profiles
contained in A. -/
theorem contained_weights (p : I → Finset J) (c : I → ℝ) (A : Finset J) :
    cut p c univ - cut p c Aᶜ = ∑ B ∈ A.powerset, weight p c B := by
  unfold cut cutOn
  rw [← sum_sub_distrib, sum_weights]
  apply sum_congr rfl
  intro i _
  have outside : (Aᶜ ∩ p i).Nonempty ↔ ¬ p i ⊆ A := by
    simp only [Finset.Nonempty, mem_inter, mem_compl, subset_iff]
    push Not
    exact exists_congr fun _ => and_comm
  simp only [contribution, univ_inter, mem_powerset, outside]
  by_cases sub : p i ⊆ A
  · simp [sub]
  · have ne := ((outside.mpr sub).mono inter_subset_right)
    simp [sub, ne]

omit [Fintype J] in
/-- Boolean lattice inversion, by pairing subsets differing by one element. -/
private theorem invert_subsets (w : Finset J → ℝ) (B : Finset J) :
    ∑ A ∈ B.powerset, (-1 : ℝ) ^ (B.card - A.card) * (∑ D ∈ A.powerset, w D) =
      w B := by
  induction B using Finset.induction_on generalizing w with
  | empty => simp
  | @insert j B hj ih =>
    rw [sum_powerset_insert hj, ← sum_add_distrib, ← ih (fun D => w (insert j D))]
    apply sum_congr rfl
    intro A ha
    have sub := mem_powerset.mp ha
    have fresh := notMem_mono sub hj
    rw [sum_powerset_insert fresh, card_insert_of_notMem hj, card_insert_of_notMem fresh,
      Nat.add_sub_add_right, Nat.succ_sub (card_le_card sub), pow_succ, mul_neg_one,
      neg_mul, mul_add, neg_add_cancel_left]

/-- Theorem 28.3. Explicit reconstruction from the cut signature alone. -/
theorem recover_weight (p : I → Finset J) (c : I → ℝ) (B : Finset J) :
    weight p c B = ∑ A ∈ B.powerset,
      (-1 : ℝ) ^ (B.card - A.card) * (cut p c univ - cut p c Aᶜ) := by
  simp_rw [contained_weights]
  exact (invert_subsets (weight p c) B).symm

theorem signature_iff_weights : cut p c = cut q b ↔ weight p c = weight q b := by
  constructor
  · intro h
    funext B
    rw [recover_weight p c, recover_weight q b, h]
  · intro h
    funext A
    rw [cut_by_profiles p c, cut_by_profiles q b, h]

theorem feasible_iff_weights (hc : 0 ≤ c) (hb : 0 ≤ b) :
    feasible p c = feasible q b ↔ weight p c = weight q b :=
  (signature_complete hc hb).trans signature_iff_weights

/-- Only positive weights require a resource in the reduced architecture. -/
def profiles (p : I → Finset J) (c : I → ℝ) :=
  univ.filter (fun B => 0 < weight p c B)

def groupedProfile (p : I → Finset J) (c : I → ℝ) (B : ↥(profiles p c)) : Finset J := B.val

def groupedCapacity (p : I → Finset J) (c : I → ℝ) (B : ↥(profiles p c)) : ℝ :=
  weight p c B.val

@[simp] theorem mem_profiles {B : Finset J} :
    B ∈ profiles p c ↔ 0 < weight p c B := by simp [profiles]

theorem grouped_positive (p : I → Finset J) (c : I → ℝ) (B : ↥(profiles p c)) :
    0 < groupedCapacity p c B := mem_profiles.mp B.property

theorem grouped_useful (p : I → Finset J) (c : I → ℝ) (B : ↥(profiles p c)) :
    (groupedProfile p c B).Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  intro h
  have pos := mem_profiles.mp B.property
  change B.val = ∅ at h
  simp [h] at pos

omit [Fintype J] in
theorem weight_of_injective (inj : Function.Injective p) (c : I → ℝ) (i : I)
    (useful : (p i).Nonempty) : weight p c (p i) = c i := by
  classical
  simp [weight, inj.eq_iff, useful]

omit [Fintype J] in
theorem resource_of_positive {B : Finset J} (pos : 0 < weight p c B) :
    ∃ i, p i = B := by
  by_contra! h
  simp [weight, h] at pos

theorem grouped_weights (p : I → Finset J) (hc : 0 ≤ c) :
    weight (groupedProfile p c) (groupedCapacity p c) = weight p c := by
  funext B
  by_cases h : B ∈ profiles p c
  · exact weight_of_injective (p := groupedProfile p c) Subtype.val_injective
      (groupedCapacity p c) ⟨B, h⟩ (grouped_useful p c _)
  · have zero := le_antisymm (not_lt.mp (mt mem_profiles.mpr h)) (weight_nonneg p hc B)
    have absent : ∀ D : ↥(profiles p c), groupedProfile p c D ≠ B :=
      fun D e => h ((show D.val = B from e) ▸ D.property)
    rw [zero]
    simp [weight, absent]

theorem grouped_feasible (p : I → Finset J) (hc : 0 ≤ c) :
    feasible (groupedProfile p c) (groupedCapacity p c) = feasible p c :=
  (feasible_iff_weights (fun B => (grouped_positive p c B).le) hc).mpr (grouped_weights p hc)

/-- Pick one witness for each positive profile in any equivalent architecture. -/
private theorem representatives (hc : 0 ≤ c) (hb : 0 ≤ b) (same : feasible p c = feasible q b) :
    ∃ f : ↥(profiles p c) → K, Function.Injective f ∧ ∀ B, q (f B) = B.val := by
  have eq := (feasible_iff_weights hc hb).mp same
  have exists_rep (B : ↥(profiles p c)) : ∃ k, q k = B.val := by
    apply resource_of_positive (c := b)
    rw [← eq]
    exact grouped_positive p c B
  choose f hf using exists_rep
  exact ⟨f, fun B D h => Subtype.ext ((hf B).symm.trans ((congrArg q h).trans (hf D))), hf⟩

/-- Theorem 28.3. The grouped realization attains the lower bound. -/
theorem grouped_minimal (hc : 0 ≤ c) (hb : 0 ≤ b) (same : feasible p c = feasible q b) :
    Fintype.card ↥(profiles p c) ≤ Fintype.card K := by
  obtain ⟨f, inj, _⟩ := representatives hc hb same
  exact Fintype.card_le_of_injective f inj

/-- At the minimum, the witnesses exhaust all resources. The resulting
bijection preserves both the accepted types and the capacity. -/
theorem grouped_unique (hc : 0 ≤ c) (hb : 0 ≤ b) (same : feasible p c = feasible q b)
    (size : Fintype.card ↥(profiles p c) = Fintype.card K) :
    ∃ e : ↥(profiles p c) ≃ K, ∀ B,
      q (e B) = groupedProfile p c B ∧ b (e B) = groupedCapacity p c B := by
  obtain ⟨f, inj, hf⟩ := representatives hc hb same
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, size⟩)
  have he (B) : q (e B) = B.val := hf B
  have iq : Function.Injective q := by
    intro x y
    obtain ⟨B, rfl⟩ := e.surjective x
    obtain ⟨D, rfl⟩ := e.surjective y
    rw [he, he]
    exact fun h => congrArg e (Subtype.ext h)
  refine ⟨e, fun B => ⟨he B, ?_⟩⟩
  have useful : (q (e B)).Nonempty := by rw [he]; exact grouped_useful p c B
  rw [← weight_of_injective iq b _ useful, he, ← (feasible_iff_weights hc hb).mp same]
  rfl

theorem grouped_peak (p : I → Finset J) (hc : 0 ≤ c) (d : J → ℝ) :
    peak (groupedProfile p c) (groupedCapacity p c) d = peak p c d :=
  peak_preserved (fun B => (grouped_positive p c B).le) hc (grouped_feasible p hc) d

/-- With m work types, there are at most 2^m - 1 useful profiles. -/
theorem profiles_bound (p : I → Finset J) (c : I → ℝ) :
    (profiles p c).card ≤ 2 ^ Fintype.card J - 1 := by
  have sub : profiles p c ⊆ (univ : Finset (Finset J)).erase ∅ := by
    intro B h
    exact mem_erase.mpr ⟨(grouped_useful p c ⟨B, h⟩).ne_empty, mem_univ _⟩
  simpa only [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset]
    using card_le_card sub

/-- Sharpness. Give every nonempty profile one unit of service. By
grouped_minimal no equivalent realization can use fewer resources. -/
theorem profiles_bound_attained (J : Type*) [DecidableEq J] [Fintype J] :
    let S := (univ : Finset (Finset J)).erase ∅
    (profiles (fun B : ↥S => B.val) (fun _ => 1)).card = 2 ^ Fintype.card J - 1 := by
  intro S
  apply le_antisymm (profiles_bound _ _)
  have sub : S ⊆ profiles (fun B : ↥S => B.val) (fun _ => 1) := by
    intro B h
    have ne := nonempty_iff_ne_empty.mpr (mem_erase.mp h).1
    apply mem_profiles.mpr
    have eq := weight_of_injective (p := fun D : ↥S => D.val) Subtype.val_injective
      (fun _ => 1) ⟨B, h⟩ ne
    exact lt_of_lt_of_eq zero_lt_one eq.symm
  simpa only [S, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset]
    using card_le_card sub

/-! Corollary 28.4. The sum type keeps the two resource pools disjoint,
even when some of their profiles coincide. -/

omit [DecidableEq J] in
/-- Each type may split its demand freely between the two independent groups. -/
theorem parallel_feasible (p : I → Finset J) (c : I → ℝ) (q : K → Finset J) (b : K → ℝ)
    (d : J → ℝ) :
    d ∈ feasible (Sum.elim p q) (Sum.elim c b) ↔
      ∃ x ∈ feasible p c, ∃ y ∈ feasible q b, d = x + y := by
  constructor
  · rintro ⟨f, route, cap⟩
    refine ⟨fun j => ∑ i, f j (.inl i),
      ⟨fun j i => f j (.inl i), ⟨fun j i => route.nonneg j (.inl i),
        fun j i => route.support j (.inl i), fun _ => rfl⟩, fun i => cap (.inl i)⟩,
      fun j => ∑ k, f j (.inr k),
      ⟨fun j k => f j (.inr k), ⟨fun j k => route.nonneg j (.inr k),
        fun j k => route.support j (.inr k), fun _ => rfl⟩, fun k => cap (.inr k)⟩, ?_⟩
    funext j
    exact (route.volume j).symm.trans (Fintype.sum_sum_type (f j))
  · rintro ⟨x, ⟨f, s, u⟩, y, ⟨g, t, v⟩, rfl⟩
    refine ⟨fun j => Sum.elim (f j) (g j), ⟨?_, ?_, ?_⟩, ?_⟩
    · exact fun j i => Sum.rec (s.nonneg j) (t.nonneg j) i
    · exact fun j i => Sum.rec (s.support j) (t.support j) i
    · intro j
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (· + ·) (s.volume j) (t.volume j)
    · exact fun i => Sum.rec (fun a => u a) (fun k => v k) i

omit [Fintype J] in
theorem parallel_cut (p : I → Finset J) (c : I → ℝ) (q : K → Finset J) (b : K → ℝ) :
    cut (Sum.elim p q) (Sum.elim c b) = cut p c + cut q b := by
  funext A
  unfold cut cutOn
  rw [Fintype.sum_sum_type]
  rfl

omit [Fintype J] in
theorem parallel_weights (p : I → Finset J) (c : I → ℝ) (q : K → Finset J) (b : K → ℝ) :
    weight (Sum.elim p q) (Sum.elim c b) = weight p c + weight q b := by
  funext B
  unfold weight
  rw [Fintype.sum_sum_type]
  rfl

/-- The parent has one resource per distinct positive profile, even when
both groups contribute to that profile. -/
theorem parallel_profiles (p : I → Finset J) (hc : 0 ≤ c) (q : K → Finset J) (hb : 0 ≤ b) :
    profiles (Sum.elim p q) (Sum.elim c b) = profiles p c ∪ profiles q b := by
  ext B
  simp only [mem_profiles, parallel_weights, Pi.add_apply, mem_union]
  have x : 0 ≤ weight p c B := weight_nonneg p hc B
  have y : 0 ≤ weight q b B := weight_nonneg q hb B
  constructor
  · intro h
    by_cases pos : 0 < weight p c B
    · exact Or.inl pos
    · exact Or.inr (by linarith)
  · rintro (h | h) <;> linarith

/-- Reducing each group before composing produces the same canonical weights
as reducing the full disjoint union. -/
theorem grouped_parallel (p : I → Finset J) (hc : 0 ≤ c) (q : K → Finset J) (hb : 0 ≤ b) :
    weight (Sum.elim (groupedProfile p c) (groupedProfile q b))
      (Sum.elim (groupedCapacity p c) (groupedCapacity q b)) =
      weight (Sum.elim p q) (Sum.elim c b) := by
  rw [parallel_weights, parallel_weights, grouped_weights p hc, grouped_weights q hb]

variable {L : Type*} [Fintype L]

omit [Fintype J] in
theorem parallel_assoc (p : I → Finset J) (c : I → ℝ) (q : K → Finset J) (b : K → ℝ)
    (r : L → Finset J) (a : L → ℝ) :
    weight (Sum.elim (Sum.elim p q) r) (Sum.elim (Sum.elim c b) a) =
      weight (Sum.elim p (Sum.elim q r)) (Sum.elim c (Sum.elim b a)) := by
  simp only [parallel_weights, add_assoc]

omit [DecidableEq J] in
theorem parallel_substitute (same : feasible p c = feasible q b) (r : L → Finset J) (a : L → ℝ) :
    feasible (Sum.elim p r) (Sum.elim c a) = feasible (Sum.elim q r) (Sum.elim b a) := by
  ext d
  rw [parallel_feasible, parallel_feasible, same]

end TST.Capacity
