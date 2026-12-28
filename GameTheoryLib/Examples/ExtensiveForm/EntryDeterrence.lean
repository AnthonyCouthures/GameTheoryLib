module

public import GameTheoryLib.ExtensiveForm.BackwardInduction
public import GameTheoryLib.NormalForm.TwoPlayer

import Mathlib.Tactic.NormNum

/-!
# Entry deterrence and a non-credible threat

Row is the entrant and Column the incumbent. Staying out gives (0, 2). After
entry, accommodation gives (1, 1) and fighting gives (-1, -1). Both players
maximize payoff. The incumbent's plan matters to the entrant even when the
incumbent never moves. Only entry with accommodation is subgame perfect.
-/

namespace GameTheoryLib.Examples.EntryDeterrence

@[expose] public section

open TwoPlayer

/-- The entrant's initial choice. -/
inductive Entry where
  | out | enter
  deriving DecidableEq, Inhabited

/-- The incumbent's reply if entry occurs. -/
inductive Reply where
  | accommodate | fight
  deriving DecidableEq, Inhabited

instance : Fintype Entry where
  elems := {.out, .enter}
  complete e := by cases e <;> simp

instance : Fintype Reply where
  elems := {.accommodate, .fight}
  complete r := by cases r <;> simp

/-- Each player has one information set, with a different menu. -/
def info : InformationSets TwoPlayer where
  label _ := Unit
  action i _ := TwoPlayerGame.action Entry Reply i
  finiteAction := by
    intro i h
    cases i
    · exact inferInstanceAs (Finite Entry)
    · exact inferInstanceAs (Finite Reply)
  nonemptyAction := by
    intro i h
    cases i
    · exact inferInstanceAs (Nonempty Entry)
    · exact inferInstanceAs (Nonempty Reply)

/-- The incumbent moves alone in the continuation after entry. -/
noncomputable def afterEntry : GameTree info :=
  .decision col () fun r =>
    match (r : Reply) with
    | .accommodate => .terminal fun _ => 1
    | .fight => .terminal fun _ => -1

/-- The incumbent has no move when the entrant stays out. -/
noncomputable def game : ExtensiveGame TwoPlayer where
  info := info
  tree := .decision row () fun e =>
    match (e : Entry) with
    | .out => .terminal fun i => match i with
      | .row => 0
      | .col => 2
    | .enter => afterEntry
  occurs := by
    intro i h
    cases i
    · exact Or.inl rfl
    · exact Or.inr ⟨Entry.enter, Or.inl rfl⟩

/-- A plan specifies the reply even when the entrant stays out. -/
def profile (e : Entry) (r : Reply) : game.Profile
  | .row => fun _ => e
  | .col => fun _ => r

/-- The two choices describe every profile, including its off-path move. -/
theorem profile_eta (s : game.Profile) : profile (s row ()) (s col ()) = s := by
  funext i h
  cases i <;> rfl

/-- Staying out yields the same terminal history regardless of the threat. -/
theorem outcome_out (r r' : Reply) :
    game.outcome (profile .out r) = game.outcome (profile .out r') := by
  simp only [ExtensiveGame.outcome, game, GameTree.outcome, profile]
  erw [Convexity.iConvexComb_single, Convexity.iConvexComb_single]
  rfl

/-- The two-by-two strategic payoff table, indexed by player. -/
noncomputable def table : Entry → Reply → TwoPlayer → ℝ
  | .out, _, .row => 0
  | .out, _, .col => 2
  | .enter, .accommodate, _ => 1
  | .enter, .fight, _ => -1

/-- The table is obtained by evaluating the extensive game. -/
theorem normalForm_payoff (e : Entry) (r : Reply) (i : TwoPlayer) :
    game.toNormalForm.payoff (profile e r) i = table e r i := by
  rw [game.toNormalForm_payoff]
  cases e <;> cases r <;> cases i <;> rfl

private theorem nash_iff_table (e : Entry) (r : Reply) :
    game.toNormalForm.IsNashEquilibrium (profile e r) ↔
      (∀ a, table a r row ≤ table e r row) ∧ (∀ b, table e b col ≤ table e r col) := by
  have pay (s : game.toNormalForm.Profile) (i : TwoPlayer) :
      game.toNormalForm.payoff s i = table (s row ()) (s col ()) i :=
    (congrArg (fun t => game.toNormalForm.payoff t i) (profile_eta s).symm).trans
      (normalForm_payoff _ _ i)
  simp only [StrategicGame.IsNashEquilibrium, normalForm_payoff, pay]
  constructor
  · intro hn
    exact ⟨fun a => hn row (fun _ => a), fun b => hn col (fun _ => b)⟩
  · rintro ⟨he, hr⟩ i a
    cases i with
    | row => exact he (a ())
    | col => exact hr (a ())

/-- The only pure Nash equilibria are entry with accommodation and deterrence
by a threat to fight. -/
theorem isNashEquilibrium_iff (e : Entry) (r : Reply) :
    game.toNormalForm.IsNashEquilibrium (profile e r) ↔
      (e = .enter ∧ r = .accommodate) ∨ (e = .out ∧ r = .fight) := by
  rw [nash_iff_table]
  have entry_cases (P : Entry → Prop) : (∀ a, P a) ↔ P .out ∧ P .enter :=
    ⟨fun h => ⟨h _, h _⟩, fun h => fun | .out => h.1 | .enter => h.2⟩
  have reply_cases (P : Reply → Prop) : (∀ b, P b) ↔ P .accommodate ∧ P .fight :=
    ⟨fun h => ⟨h _, h _⟩, fun h => fun | .accommodate => h.1 | .fight => h.2⟩
  rw [entry_cases, reply_cases]
  cases e <;> cases r <;> norm_num [table]

/-- At the unreached decision under deterrence, the incumbent strictly gains
by replacing the threat with accommodation. -/
theorem accommodate_strictly_better :
    afterEntry.expectedPayoff (profile .out .fight) col <
      afterEntry.expectedPayoff (profile .out .accommodate) col := by
  change (-1 : ℝ) < 1
  norm_num

/-- Neither player's single decision shares a label with another vertex. -/
theorem perfectInformation : game.PerfectInformation := by
  refine ⟨?_, ?_⟩
  · intro a k ha b hb
    cases a <;> cases b
    · rfl
    · exact ha.elim
    · exact hb.elim
    · rfl
  · intro e
    cases e with
    | out => exact ⟨id, trivial⟩
    | enter =>
      refine ⟨?_, ?_, ?_⟩
      · rintro (he | ⟨r, hr⟩)
        · cases he
        · cases r <;> exact hr
      · intro a k ha
        cases a <;> exact ha.elim
      · intro r
        cases r <;> exact ⟨id, trivial⟩

/-- The path to the incumbent's decision after entry. -/
noncomputable def entryPath : GameTree.Path game.tree afterEntry := .decision Entry.enter .root

/-- The incumbent can profitably abandon the threat in the proper subgame. -/
theorem not_isSubgamePerfect_out_fight : ¬game.IsSubgamePerfect (profile .out .fight) := by
  intro hs
  have hn := hs entryPath (perfectInformation.isSubgame entryPath) col
    (fun _ => Reply.accommodate)
  exact (not_le_of_gt accommodate_strictly_better) hn

private theorem unique_spe (s : game.Profile) (hs : game.IsSubgamePerfect s) :
    s = profile .enter .accommodate := by
  have hn := game.isNashEquilibrium_of_isSubgamePerfect hs
  obtain ⟨e, r, rfl⟩ : ∃ e r, profile e r = s := ⟨_, _, profile_eta s⟩
  rcases (isNashEquilibrium_iff e r).mp hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact (not_isSubgamePerfect_out_fight hs).elim

/-- Entry and accommodation form the unique pure subgame-perfect equilibrium. -/
theorem isSubgamePerfect_iff (s : game.Profile) :
    game.IsSubgamePerfect s ↔ s = profile .enter .accommodate := by
  refine ⟨unique_spe s, fun he => ?_⟩
  obtain ⟨q, hq⟩ := game.exists_isSubgamePerfect perfectInformation
  rwa [he, ← unique_spe q hq]

end

end GameTheoryLib.Examples.EntryDeterrence
