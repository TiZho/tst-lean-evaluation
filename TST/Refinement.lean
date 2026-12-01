module

public import TST.Continuations

@[expose] public section

namespace TST.Refinement

open PartialObservation Continuations
variable {A B U V I : Type*} {S : System A U} {T : System B V}

/-- Condition locale (38.1), avec une exigence supplémentaire sur les deux transitions. -/
def Local (S : System A U) (T : System B V) (R : A → B → Prop)
    (joint : A → U → A → B → V → B → Prop) : Prop :=
  ∀ a b, R a b → ∀ u, S.allowed a u →
    ∃ v, T.allowed b v ∧ ∀ z, T.step b v z →
      ∃ y, S.step a u y ∧ R y z ∧ joint a u y b v z

/-- Appariement de deux arbres après fixation de leurs commandes. -/
def Matched {YA YB : Type*} (S : System A U) (obsA : A → YA) (T : System B V) (obsB : B → YB)
    (R : A → B → Prop) (joint : A → U → A → B → V → B → Prop) :
    {n : Nat} → Policy YA U n → Policy YB V n → A → B → Prop
  | 0, .stop, .stop, a, b => R a b
  | _+1, .act u f, .act v g, a, b => R a b ∧ ∀ z, T.step b v z →
      ∃ y, S.step a u y ∧ joint a u y b v z ∧
        Matched S obsA T obsB R joint (f (obsA y)) (g (obsB z)) y z

abbrev Paired (S : System A U) (T : System B V) := Matched S id T id

/-- Théorème 38.2. La commande de B est fixée avant de choisir une branche.
Le successeur virtuel de A est sélectionné après observation de celui de B. -/
theorem causal_transfer {R : A → B → Prop} {joint} (sim : Local S T R joint)
    {safeA targetA : A → Prop} {safeB targetB : B → Prop}
    (hs : ∀ a b, R a b → safeA a → safeB b) (ht : ∀ a b, R a b → targetA a → targetB b)
    {n} (p : Policy A U n) {a b} (related : R a b) (win : Wins S id safeA targetA p a) :
    ∃ q : Policy B V n, Wins T id safeB targetB q b ∧ Paired S T R joint p q a b := by
  classical
  induction p generalizing a b with
  | stop => exact ⟨.stop, ⟨hs _ _ related win.1, ht _ _ related win.2⟩, related⟩
  | @act n u branch ih =>
    obtain ⟨safeNow, hu, source⟩ := win
    obtain ⟨v, hv, next⟩ := sim a b related u hu
    have choices z (hz : T.step b v z) :
        ∃ q : Policy B V n, Wins T id safeB targetB q z ∧
          ∃ y, S.step a u y ∧ joint a u y b v z ∧ Paired S T R joint (branch y) q y z := by
      obtain ⟨y, step, rel, pair⟩ := next z hz
      obtain ⟨q, wins, tree⟩ := ih y rel (source y step)
      exact ⟨q, wins, y, step, pair, tree⟩
    let follow (z : B) : Policy B V n :=
      if hz : T.step b v z then (choices z hz).choose else fill v n
    refine ⟨.act v follow, ⟨hs _ _ related safeNow, hv, ?_⟩, related, ?_⟩
    · intro z hz
      simpa only [follow, dite_eq_left hz, id_eq] using (choices z hz).choose_spec.1
    · intro z hz
      simpa only [follow, id_eq, dite_eq_left hz] using (choices z hz).choose_spec.2

/-- Variante de 38.2 pour des états augmentés de moniteurs exacts. La tâche de
trace de chaque système est évaluée sur ses propres exécutions. -/
theorem monitored_transfer {R : A → B → Prop} {joint} (sim : Local S T R joint)
    {safeA targetA : A → Prop} {safeB targetB : B → Prop}
    (hs : ∀ a b, R a b → safeA a → safeB b) (ht : ∀ a b, R a b → targetA a → targetB b)
    {n} (p : Policy A U n) {a b} (related : R a b)
    {taskA : History A U → Prop} {taskB : History B V → Prop}
    (monitorA : ∀ h, Runs S id p a h → taskA h → targetA (lastState a h))
    (monitorB : ∀ (q : Policy B V n) h, Runs T id q b h → targetB (lastState b h) → taskB h)
    (legal : Wins S id safeA (fun _ => True) p a) (source : ∀ h, Runs S id p a h → taskA h) :
    ∃ q : Policy B V n, Wins T id safeB (fun _ => True) q b ∧ ∀ h, Runs T id q b h → taskB h := by
  have w := (wins_iff_terminal_runs S id safeA targetA p a).mpr
    ⟨legal,fun h run => monitorA h run (source h run)⟩
  obtain ⟨q,win,_⟩ := causal_transfer sim hs ht p related w
  obtain ⟨ok,checked⟩ := (wins_iff_terminal_runs T id safeB targetB q b).mp win
  exact ⟨q,ok,fun h run => monitorB q h run (checked h run)⟩

abbrev Charge (X U I : Type*) := X → U → X → I → ℝ

def total (c : Charge A U I) (a : A) : History A U → I → ℝ
  | [], _ => 0
  | (u,y) :: tail, i => c a u y i + total c y tail i

/-- Corollaire 38.3. Chaque histoire concrète possède une même histoire témoin
pour la relation terminale et toutes les coordonnées du coût. -/
theorem accounted_history {R : A → B → Prop} (cA : Charge A U I) (cB : Charge B V I)
    {YA YB : Type*} {obsA : A → YA} {obsB : B → YB}
    {n} {p : Policy YA U n} {q : Policy YB V n} {a b}
    (pair : Matched S obsA T obsB R (fun x u y z v w => ∀ i, cB z v w i ≤ cA x u y i) p q a b)
    {safe target} (src : Wins S obsA safe target p a)
    {hB} (run : Runs T obsB q b hB) :
    ∃ hA, Runs S obsA p a hA ∧ R (lastState a hA) (lastState b hB) ∧
      ∀ i, total cB b hB i ≤ total cA a hA i := by
  induction p generalizing a b hB with
  | stop =>
    cases q
    cases hB with
    | nil => exact ⟨[], trivial, pair, fun _ => le_rfl⟩
    | cons => exact False.elim run
  | act u f ih =>
    cases q with
    | act v g =>
      cases hB with
      | nil => exact False.elim run
      | cons head tail =>
        obtain ⟨v',z⟩ := head
        obtain ⟨rfl, _, step, rest⟩ := run
        obtain ⟨y, stepA, cost, paired⟩ := pair.2 z step
        obtain ⟨h, valid, rel, bound⟩ := ih (obsA y) paired (src.2.2 y stepA) rest
        exact ⟨(u,y)::h, ⟨rfl, src.2.1, stepA, valid⟩, rel, fun i => add_le_add (cost i) (bound i)⟩

theorem transfer_budget {R : A → B → Prop} {cA : Charge A U I} {cB : Charge B V I}
    {YA YB : Type*} {obsA : A → YA} {obsB : B → YB}
    {n} {p : Policy YA U n} {q : Policy YB V n} {a b}
    (pair : Matched S obsA T obsB R (fun x u y z v w => ∀ i, cB z v w i ≤ cA x u y i) p q a b)
    {safe target} (src : Wins S obsA safe target p a)
    (prefixA prefixB limit : I → ℝ) (terminalA : A → I → ℝ) (terminalB : B → I → ℝ)
    (prefixLe : ∀ i, prefixB i ≤ prefixA i)
    (terminalLe : ∀ x z, R x z → target x → ∀ i, terminalB z i ≤ terminalA x i)
    (bound : ∀ h, Runs S obsA p a h → ∀ i,
      prefixA i + total cA a h i + terminalA (lastState a h) i ≤ limit i)
    (h : History B V) (run : Runs T obsB q b h) (i : I) :
    prefixB i + total cB b h i + terminalB (lastState b h) i ≤ limit i := by
  obtain ⟨w, valid, rel, cmp⟩ := accounted_history cA cB pair src run
  have terminal := ((wins_iff_terminal_runs S obsA safe target p a).mp src).2 w valid
  exact (add_le_add (add_le_add (prefixLe i) (cmp i)) (terminalLe _ _ rel terminal i)).trans (bound w valid i)

end TST.Refinement
