module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace TST.PathIncrements
open Set Finset
open scoped unitInterval

variable {Z : Type*} [TopologicalSpace Z] {W : Z → Set Z} {δ : Z → Z → ℝ}
  {x y z : Z}

/-- An increment is additive on triples contained in a single chart. -/
def Additive (W : Z → Set Z) (δ : Z → Z → ℝ) : Prop :=
  ∀ c a b d, a ∈ W c → b ∈ W c → d ∈ W c → δ a b + δ b d = δ a d

/-- A path is integrated by matching its increments on every subinterval
whose image lies in one chart. No differentiability of the path is required. -/
def Tracks (W : Z → Set Z) (δ : Z → Z → ℝ) (p : I → Z) (f : I → ℝ) (t : I) : Prop :=
  ∀ a b : I, a ≤ b → b ≤ t → ∀ c, MapsTo p (Icc a b) (W c) → f b - f a = δ (p a) (p b)

omit [TopologicalSpace Z] in
private theorem extend_track (add : Additive W δ) {p : I → Z} {f : I → ℝ} {a b : I}
    (old : Tracks W δ p f a) {c : Z} (small : MapsTo p (Icc a b) (W c)) :
    ∃ g, Tracks W δ p g b := by
  let g (t : I) := if t ≤ a then f t else f a + δ (p a) (p t)
  refine ⟨g, ?_⟩
  intro u v huv hv d cover
  have left := cover (left_mem_Icc.mpr huv)
  have right := cover (right_mem_Icc.mpr huv)
  by_cases hva : v ≤ a
  · simpa only [g, ite_eq_left hva, ite_eq_left (huv.trans hva)] using old u v huv hva d cover
  have hav := le_of_not_ge hva
  by_cases hua : u ≤ a
  · have eq := old u a hua le_rfl d (cover.mono_left (Icc_subset_Icc_right hav))
    simp only [g, ite_eq_left hua, ite_eq_right hva]
    linarith [add d _ _ _ left (cover ⟨hua, hav⟩) right]
  · have hau := le_of_not_ge hua
    simp only [g, ite_eq_right hua, ite_eq_right hva]
    linarith [add c _ _ _ (small ⟨le_rfl, hav.trans hv⟩) (small ⟨hau, huv.trans hv⟩) (small ⟨hav, hv⟩)]

theorem exists_track (op : ∀ c, IsOpen (W c)) (mem : ∀ c, c ∈ W c)
    (add : Additive W δ) (p : Path x y) : ∃ f, Tracks W δ p f 1 := by
  obtain ⟨t, start, _, ⟨N, stop⟩, cells⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun c => (op c).preimage p.continuous) (fun u _ => mem_iUnion.mpr ⟨p u, mem _⟩)
  suffices ∀ n, ∃ f, Tracks W δ p f (t n) by simpa only [stop N le_rfl] using this N
  intro n
  induction n with
  | zero =>
    rw [start]
    refine ⟨fun _ => 0, ?_⟩
    intro a b hab hb c cover
    have eq : a = b := le_antisymm hab (hb.trans (show (0 : I) ≤ a from bot_le))
    subst b
    have h := cover (left_mem_Icc.mpr le_rfl)
    linarith [add c _ _ _ h h h]
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨c, hc⟩ := cells n
    exact extend_track add hf (c := c) hc

/-- On a grid subordinate to the cover, each small rectangle has zero
circulation. Internal edges cancel and the endpoints are fixed. -/
theorem homotopy_invariant (op : ∀ c, IsOpen (W c)) (mem : ∀ c, c ∈ W c)
    (add : Additive W δ) {p q : Path x y} (H : p.Homotopy q) {f g : I → ℝ}
    (hf : Tracks W δ p f 1) (hg : Tracks W δ q g 1) : f 1 - f 0 = g 1 - g 0 := by
  obtain ⟨t, start, mono, ⟨N, stop⟩, cells⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (fun c => (op c).preimage H.continuous) (fun u _ => mem_iUnion.mpr ⟨H u, mem _⟩)
  let A (i j : ℕ) := H (t i, t j)
  let row i := ∑ j ∈ range N, δ (A i j) (A i (j+1))
  have step (i : ℕ) := mono (Nat.le_succ i)
  have zero (u : Z) : δ u u = 0 := by linarith [add u u u u (mem u) (mem u) (mem u)]
  have rectangle i j : δ (A (i+1) j) (A (i+1) (j+1)) - δ (A i j) (A i (j+1)) =
      δ (A i (j+1)) (A (i+1) (j+1)) - δ (A i j) (A (i+1) j) := by
    obtain ⟨c, h⟩ := cells i j
    have h00 : A i j ∈ W c := h ⟨left_mem_Icc.mpr (step i), left_mem_Icc.mpr (step j)⟩
    have h01 : A i (j+1) ∈ W c := h ⟨left_mem_Icc.mpr (step i), right_mem_Icc.mpr (step j)⟩
    have h10 : A (i+1) j ∈ W c := h ⟨right_mem_Icc.mpr (step i), left_mem_Icc.mpr (step j)⟩
    have h11 : A (i+1) (j+1) ∈ W c := h ⟨right_mem_Icc.mpr (step i), right_mem_Icc.mpr (step j)⟩
    linarith [add c _ _ _ h00 h01 h11, add c _ _ _ h00 h10 h11]
  have same (i : ℕ) : row i = row 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      apply Eq.trans _ ih
      apply sub_eq_zero.mp
      unfold row
      rw [← sum_sub_distrib]
      simp_rw [rectangle]
      rw [sum_range_sub (fun j => δ (A i j) (A (i+1) j))]
      simp [A, start, stop N le_rfl, zero]
  have ends (i : ℕ) (u : I → ℝ) (hu : Tracks W δ (fun s => H (t i, s)) u 1) :
      row i = u 1 - u 0 := by
    have edge j : δ (A i j) (A i (j+1)) = u (t (j+1)) - u (t j) := by
      obtain ⟨c, hc⟩ := cells i j
      exact (hu _ _ (step j) le_top c (fun s hs => hc ⟨left_mem_Icc.mpr (step i), hs⟩)).symm
    unfold row
    simp_rw [edge]
    rw [sum_range_sub (fun j => u (t j)), start, stop N le_rfl]
  have first := ends 0 f (by simpa [start] using hf)
  have last := ends N g (by simpa [stop N le_rfl] using hg)
  exact first.symm.trans ((same N).symm.trans last)

/-- Appending a path in one chart adds its endpoint increment. -/
private theorem append_increment (op : ∀ c, IsOpen (W c)) (mem : ∀ c, c ∈ W c)
    (add : Additive W δ) (p : Path z x) (q : Path x y) (c : Z) (hq : ∀ t, q t ∈ W c)
    {f g : I → ℝ} (hf : Tracks W δ p f 1) (hg : Tracks W δ (p.trans q) g 1) :
    g 1 - g 0 - (f 1 - f 0) = δ x y := by
  let h (t : I) : I := ⟨(t : ℝ) / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  have first (t : I) : (p.trans q) (h t) = p t := by
    rw [Path.trans_apply, dite_eq_left (show (h t : ℝ) ≤ 1/2 from div_le_div_of_nonneg_right t.2.2 (by norm_num))]
    exact congrArg p (Subtype.ext (by dsimp [h]; ring))
  have half : Tracks W δ p (fun t => g (h t)) 1 := by
    intro a b hab _ d cover
    have hab' : h a ≤ h b := div_le_div_of_nonneg_right (show (a : ℝ) ≤ b from hab) (by norm_num)
    rw [← first a, ← first b]
    apply hg _ _ hab' le_top d
    intro s hs
    have ha : (a : ℝ) / 2 ≤ s := hs.1
    have hb : (s : ℝ) ≤ (b : ℝ) / 2 := hs.2
    let u : I := ⟨2 * (s : ℝ), by constructor <;> linarith [s.2.1, b.2.2]⟩
    have hu : u ∈ Icc a b := by
      change (a : ℝ) ≤ 2 * s ∧ 2 * (s : ℝ) ≤ b
      constructor <;> linarith
    have eq : h u = s := Subtype.ext (by dsimp [h, u]; ring)
    rw [← eq, first]
    exact cover hu
  have eq := homotopy_invariant op mem add (Path.Homotopy.refl p) hf half
  have h0 : h 0 = 0 := Subtype.ext (by simp [h])
  rw [h0] at eq
  have last : MapsTo (p.trans q) (Icc (h 1) 1) (W c) := by
    intro s hs
    by_cases small : (s : ℝ) ≤ 1 / 2
    · have e : s = h 1 := le_antisymm small hs.1
      rw [e, first, p.target, ← q.source]
      exact hq 0
    rw [Path.trans_apply, dite_eq_right small]
    exact hq _
  have final := hg (h 1) 1 le_top le_rfl c last
  rw [first, p.target, Path.target] at final
  linarith

/-- On a simply connected space the increment from a fixed base point
defines a global potential, unique up to the choice of its initial value. -/
theorem exists_potential [SimplyConnectedSpace Z] (op : ∀ c, IsOpen (W c))
    (mem : ∀ c, c ∈ W c) (add : Additive W δ) :
    ∃ U : Z → ℝ, ∀ {a b : Z} (q : Path a b) (c : Z), (∀ t, q t ∈ W c) → U b - U a = δ a b := by
  obtain ⟨o⟩ := (inferInstance : Nonempty Z)
  let p (a : Z) := PathConnectedSpace.somePath o a
  choose f hf using fun a => exists_track op mem add (p a)
  refine ⟨fun a => f a 1 - f a 0, ?_⟩
  intro a b q c hq
  obtain ⟨g, hg⟩ := exists_track op mem add ((p a).trans q)
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (p b) ((p a).trans q)
  dsimp only
  rw [homotopy_invariant op mem add H (hf b) hg]
  exact append_increment op mem add (p a) q c hq (hf a) hg

end TST.PathIncrements
