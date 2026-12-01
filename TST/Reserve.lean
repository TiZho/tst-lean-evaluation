module

public import TST.Refinement

@[expose] public section

namespace TST.Reserve

open PartialObservation Refinement
variable {X U W I J : Type*}

abbrev State (X I : Type*) := X × (I → ℝ)

/-- Même dynamique, mêmes perturbations et même dépense pour une commande commune.
La solvabilité assure que les transitions légales préservent les réserves positives ou nulles. -/
structure Model (X U W I : Type*) where
  allowed : X → (I → ℝ) → U → Prop
  more : ∀ x r s u, (∀ i, r i ≤ s i) → allowed x r u → allowed x s u
  possible : X → U → W → Prop
  exists_noise : ∀ x r u, allowed x r u → ∃ w, possible x u w
  advance : X → U → W → X
  spend : X → U → W → I → ℝ
  nonnegative : ∀ x u w i, 0 ≤ spend x u w i
  affordable : ∀ x r u w, allowed x r u → possible x u w → ∀ i, spend x u w i ≤ r i

variable (M : Model X U W I)

def successor (a : State X I) (u : U) (w : W) : State X I :=
  (M.advance a.1 u w, fun i => a.2 i - M.spend a.1 u w i)

def system : System (State X I) U where
  allowed a u := (∀ i, 0 ≤ a.2 i) ∧ M.allowed a.1 a.2 u
  step a u b := ∃ w, M.possible a.1 u w ∧ b = successor M a u w
  nonblocking a u h := by
    obtain ⟨w, hw⟩ := M.exists_noise _ _ _ h.2
    exact ⟨_, w, hw, rfl⟩

theorem solvent_successor {a : State X I} {u b} (hu : (system M).allowed a u)
    (step : (system M).step a u b) : ∀ i, 0 ≤ b.2 i := by
  obtain ⟨w, hw, rfl⟩ := step
  exact fun i => sub_nonneg.mpr (M.affordable _ _ _ _ hu.2 hw i)

def Shift (d : I → ℝ) (a b : State X I) : Prop :=
  a.1 = b.1 ∧ ∀ i, b.2 i = a.2 i + d i

def Increasing (P : State X I → Prop) : Prop :=
  ∀ x r s, (∀ i, r i ≤ s i) → P (x,r) → P (x,s)

private theorem lift_label {P : State X I → Prop} (mono : Increasing P)
    {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (a b : State X I) (rel : Shift d a b) (hp : P a) : P b := by
  obtain ⟨x,r⟩ := a
  obtain ⟨y,s⟩ := b
  obtain ⟨rfl, gap⟩ := rel
  exact mono x r s (fun i => (le_add_of_nonneg_right (hd i)).trans_eq (gap i).symm) hp

/-- La même commande et la même perturbation conservent exactement l'écart de réserve. -/
theorem imitate_step {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) (a b : State X I)
    (rel : Shift d a b) (u : U) (allowed : (system M).allowed a u) :
    (system M).allowed b u ∧ ∀ z, (system M).step b u z →
      ∃ y, (system M).step a u y ∧ Shift d y z := by
  obtain ⟨x,r⟩ := a
  obtain ⟨y,s⟩ := b
  obtain ⟨rfl,gap⟩ := rel
  obtain ⟨pos, hu⟩ := allowed
  have le : ∀ i, r i ≤ s i := fun i => (le_add_of_nonneg_right (hd i)).trans_eq (gap i).symm
  refine ⟨⟨fun i => (pos i).trans (le i), M.more x r s u le hu⟩, ?_⟩
  rintro z ⟨w, possible, rfl⟩
  refine ⟨successor M (x,r) u w, ⟨w,possible,rfl⟩, rfl, ?_⟩
  intro i
  change s i - M.spend x u w i = (r i - M.spend x u w i) + d i
  rw [show s i = r i + d i from gap i, add_sub_right_comm]

/-- Théorème 39.2. L'imitation avec plus de réserve admet aussi les témoins
communs du corollaire 38.3 pour des coûts futurs indépendants de la réserve. -/
theorem resolutions_monotone {safe target : State X I → Prop}
    (hs : Increasing safe) (ht : Increasing target)
    (x : X) (r s : I → ℝ) (le : ∀ i, r i ≤ s i) (c : Charge X U J)
    {n} (p : Policy (State X I) U n) (win : Wins (system M) id safe target p (x,r)) :
    ∃ q, Wins (system M) id safe target q (x,s) ∧
      Paired (system M) (system M) (Shift (fun i => s i - r i))
        (fun a u y b v z => ∀ j, c b.1 v z.1 j ≤ c a.1 u y.1 j) p q (x,r) (x,s) := by
  let d := fun i => s i - r i
  have hd : ∀ i, 0 ≤ d i := fun i => sub_nonneg.mpr (le i)
  apply causal_transfer (joint := fun a u y b v z => ∀ j, c b.1 v z.1 j ≤ c a.1 u y.1 j)
    (R := Shift d) ?_ (lift_label hs hd) (lift_label ht hd) p ?_ win
  · intro a b rel u hu
    obtain ⟨hv,next⟩ := imitate_step M hd a b rel u hu
    refine ⟨u,hv, fun z hz => ?_⟩
    obtain ⟨y,step,pair⟩ := next z hz
    exact ⟨y,step,pair,fun j => by rw [← rel.1, ← pair.1]⟩
  · refine ⟨rfl, fun i => ?_⟩
    change s i = r i + (s i - r i)
    rw [add_comm, sub_add_cancel]

/-- Variante en information partielle. Le couplage initial est connu et la
mémoire doit restituer l'observation virtuelle à partir de la seule observation
concrète. La politique imitée reste commune à tous les états compatibles. -/
theorem observed_imitation {YA YB Mem : Type*} (obsA : State X I → YA)
    (obsB : State X I → YB) (tracker : Tracker Mem YA YB U)
    (known : State X I → State X I → Mem → Prop) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i)
    (track : ∀ a b m u y z, known a b m → Shift d a b → (system M).allowed a u →
      (system M).step a u y → (system M).step b u z → Shift d y z →
      let m' := tracker.update m u (obsB z)
      known y z m' ∧ tracker.estimate m' = obsA y)
    {safe target : State X I → Prop} (hs : Increasing safe) (ht : Increasing target)
    (c : Charge X U J) {n} (p : Policy YA U n) {a b m}
    (paired : Shift d a b) (info : known a b m) (win : Wins (system M) obsA safe target p a) :
    Wins (system M) obsB safe target (implement tracker m p) b ∧
    Matched (system M) obsA (system M) obsB (Shift d)
      (fun x u y z v w => ∀ j, c z.1 v w.1 j ≤ c x.1 u y.1 j)
      p (implement tracker m p) a b := by
  induction p generalizing a b m with
  | stop => exact ⟨⟨lift_label hs hd _ _ paired win.1, lift_label ht hd _ _ paired win.2⟩,paired⟩
  | act u f ih =>
    obtain ⟨legal,next⟩ := imitate_step M hd a b paired u win.2.1
    let virtual z (hz : (system M).step b u z) := (next z hz).choose
    have stepInfo z (hz : (system M).step b u z) := (next z hz).choose_spec
    have updateInfo z (hz : (system M).step b u z) := track a b m u (virtual z hz) z info paired
      win.2.1 (stepInfo z hz).1 hz (stepInfo z hz).2
    have cont z (hz : (system M).step b u z) := ih (obsA (virtual z hz)) (stepInfo z hz).2
      (updateInfo z hz).1 (win.2.2 _ (stepInfo z hz).1)
    refine ⟨⟨lift_label hs hd _ _ paired win.1,legal,?_⟩, paired, ?_⟩
    · intro z hz
      simpa only [(updateInfo z hz).2] using (cont z hz).1
    · intro z hz
      refine ⟨virtual z hz,(stepInfo z hz).1,fun j => ?_,?_⟩
      · rw [← paired.1, ← (stepInfo z hz).2.1]
      · simpa only [(updateInfo z hz).2] using (cont z hz).2

end TST.Reserve
