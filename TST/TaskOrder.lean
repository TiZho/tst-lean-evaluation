module

public import TST.Refinement

@[expose] public section

namespace TST.TaskOrder

open PartialObservation Continuations

/-- Une réalisation d'une tâche, avec son information initiale, ses coûts complets
et les caractéristiques des histoires à conserver lors de l'appariement. -/
structure Task (I Label : Type*) where
  State : Type
  Action : Type
  Obs : Type
  system : System State Action
  observe : State → Obs
  initial : State → Prop
  safe : State → Prop
  accepts : State → History State Action → Prop
  label : State → History State Action → Label
  cost : State → History State Action → I → ℝ

variable {I Label : Type*}

def Winning (A : Task I Label) (n : Nat) :=
  {p : Policy A.Obs A.Action n // Resolves A.system A.observe A.initial A.safe A.accepts p}

/-- Définition 38.4. Un compilateur produit une politique sur les seules observations
de la réalisation. Chaque histoire produite est couverte par une histoire source. -/
def Refines (n : Nat) (A B : Task I Label) : Prop :=
  ∃ compile : Winning A n → Winning B n, ∀ p b, B.initial b → ∀ h,
    Runs B.system B.observe (compile p).val b h →
    ∃ a t, A.initial a ∧ Runs A.system A.observe p.val a t ∧
      A.label a t = B.label b h ∧ ∀ i, B.cost b h i ≤ A.cost a t i

theorem refines_refl (n : Nat) (A : Task I Label) : Refines n A A :=
  ⟨id, fun _ a hi t run => ⟨a, t, hi, run, rfl, fun _ => le_rfl⟩⟩

theorem refines_trans {n} {A B C : Task I Label}
    (ab : Refines n A B) (bc : Refines n B C) : Refines n A C := by
  obtain ⟨f, coversF⟩ := ab
  obtain ⟨g, coversG⟩ := bc
  refine ⟨g ∘ f, ?_⟩
  intro p c hc h run
  obtain ⟨b, s, hb, valid, sameG, costG⟩ := coversG (f p) c hc h run
  obtain ⟨a, t, ha, prev, sameF, costF⟩ := coversF p b hb s valid
  exact ⟨a, t, ha, prev, sameF.trans sameG, fun i => (costG i).trans (costF i)⟩

/-- Proposition 38.5. Le raffinement mutuel est une équivalence à contrat fixé. -/
theorem mutual_equivalence (n : Nat) :
    Equivalence (fun A B : Task I Label => Refines n A B ∧ Refines n B A) :=
  ⟨fun A => ⟨refines_refl n A, refines_refl n A⟩, fun h => h.symm,
   fun h k => ⟨refines_trans h.1 k.1, refines_trans k.2 h.2⟩⟩

/-- Tâche entièrement observée d'atteinte sûre, avec préfixe et coût terminal. -/
def reachTask {X U : Type} (S : System X U) (x₀ : X) (safe target : X → Prop)
    (label : X → Label) (c : Refinement.Charge X U I) (paid : I → ℝ)
    (terminal : X → I → ℝ) : Task I Label where
  State := X
  Action := U
  Obs := X
  system := S
  observe := id
  initial := (· = x₀)
  safe := safe
  accepts x h := target (lastState x h)
  label x h := label (lastState x h)
  cost x h i := paid i + Refinement.total c x h i + terminal (lastState x h) i

/-- Le certificat local de T07 implique le raffinement sémantique T08 pour
cette tâche. Les histoires qui majorent les coûts conservent aussi son étiquette. -/
theorem local_refines {X Z U V : Type} {S : System X U} {T : System Z V}
    {a b} {R : X → Z → Prop} (related : R a b)
    {safeA goalA : X → Prop} {safeB goalB : Z → Prop}
    (hs : ∀ x z, R x z → safeA x → safeB z) (ht : ∀ x z, R x z → goalA x → goalB z)
    (la : X → Label) (lb : Z → Label) (labels : ∀ x z, R x z → la x = lb z)
    (ca : Refinement.Charge X U I) (cb : Refinement.Charge Z V I)
    (pa pb : I → ℝ) (prefixLe : ∀ i, pb i ≤ pa i)
    (ta : X → I → ℝ) (tb : Z → I → ℝ)
    (terminalLe : ∀ x z, R x z → goalA x → ∀ i, tb z i ≤ ta x i)
    (cert : Refinement.Local S T R (fun x u y z v w => ∀ i, cb z v w i ≤ ca x u y i))
    (n : Nat) :
    Refines n (reachTask S a safeA goalA la ca pa ta) (reachTask T b safeB goalB lb cb pb tb) := by
  let A := reachTask S a safeA goalA la ca pa ta
  let B := reachTask T b safeB goalB lb cb pb tb
  have compile (p : Winning A n) : ∃ q : Winning B n, ∀ h, Runs T id q.val b h →
      ∃ s, Runs S id p.val a s ∧ A.label a s = B.label b h ∧ ∀ i, B.cost b h i ≤ A.cost a s i := by
    have initial := p.property a rfl
    have src := (wins_iff_terminal_runs S id safeA goalA p.val a).mpr initial
    obtain ⟨q,win,paired⟩ := Refinement.causal_transfer cert hs ht p.val related src
    refine ⟨⟨q,?_⟩,?_⟩
    · intro z hz
      change z = b at hz
      subst z
      exact (wins_iff_terminal_runs T id safeB goalB q b).mp win
    · intro h run
      obtain ⟨w,valid,r,cmp⟩ := Refinement.accounted_history ca cb paired src run
      exact ⟨w, valid, labels _ _ r, fun i => add_le_add (add_le_add (prefixLe i) (cmp i))
        (terminalLe _ _ r (initial.2 w valid) i)⟩
  refine ⟨fun p => (compile p).choose, ?_⟩
  intro p z hz h run
  change z = b at hz
  subst z
  obtain ⟨w, valid, same, cost⟩ := (compile p).choose_spec h run
  exact ⟨a,w,rfl,valid,same,cost⟩

end TST.TaskOrder
