module

public import GameTheoryLib.ExtensiveForm.BackwardInduction
public import GameTheoryLib.NormalForm.TwoPlayer

import Mathlib.Tactic.NormNum

/-!
# The three-move centipede

Row, Column and Row may stop in turn. Continuing throughout would benefit
both players relative to immediate stopping. Every subgame-perfect plan
stops at all three decisions, whereas root Nash allows a different last move.
-/

namespace GameTheoryLib.Examples.Centipede

@[expose] public section

open TwoPlayer

/-- At each decision the mover can end the game or pass the move on. -/
inductive Move where
  | stop | pass
  deriving DecidableEq, Inhabited

instance : Fintype Move where
  elems := {.stop, .pass}
  complete a := by cases a <;> simp

/-- Row's two labels distinguish the first and last moves. Column moves once. -/
def info : InformationSets TwoPlayer where
  label := TwoPlayerGame.action Bool Unit
  action _ _ := Move
  finiteLabel := by
    intro i
    cases i
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Unit)

/-- The last decision gives Row three for stopping or two for passing. -/
noncomputable def third : GameTree info :=
  .decision row true fun a => match (a : Move) with
    | .stop => .terminal fun | .row => 3 | .col => 1
    | .pass => .terminal fun | .row => 2 | .col => 4

/-- Column can secure two by stopping. -/
noncomputable def second : GameTree info :=
  .decision col () fun a => match (a : Move) with
    | .stop => .terminal fun | .row => 0 | .col => 2
    | .pass => third

/-- The short centipede, with four different terminal payoff pairs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Example 7.16 (adapted). -/
noncomputable def game : ExtensiveGame TwoPlayer where
  info := info
  tree := .decision row false fun a => match (a : Move) with
    | .stop => .terminal fun | .row => 1 | .col => 0
    | .pass => second
  occurs := by
    intro i h
    cases i with
    | row =>
      cases h
      · exact Or.inl rfl
      · exact Or.inr ⟨Move.pass, Or.inr ⟨Move.pass, Or.inl rfl⟩⟩
    | col => exact Or.inr ⟨Move.pass, Or.inl rfl⟩

/-- Specify moves in chronological order, including off-path choices. -/
def profile (a b c : Move) : game.Profile
  | .row => fun | false => a | true => c
  | .col => fun _ => b

/-- These three choices exhaust all pure profiles. -/
theorem profile_eta (s : game.Profile) :
    profile (s row false) (s col ()) (s row true) = s := by
  funext i h
  cases i with
  | row => cases h <;> rfl
  | col => rfl

/-- Every decision has its own label. -/
theorem perfectInformation : game.PerfectInformation := by
  have thirdInfo : third.PerfectInformation := by
    refine ⟨?_, ?_⟩
    · intro a k ha
      cases a <;> exact ha.elim
    · intro a
      cases a <;> exact ⟨id, trivial⟩
  have secondInfo : second.PerfectInformation := by
    refine ⟨?_, ?_⟩
    · intro a k ha b hb
      cases a <;> cases b
      · rfl
      · exact ha.elim
      · exact hb.elim
      · rfl
    · intro a
      cases a with
      | stop => exact ⟨id, trivial⟩
      | pass =>
        refine ⟨?_, thirdInfo⟩
        rintro (he | ⟨x, hx⟩)
        · cases he
        · cases x <;> exact hx
  refine ⟨?_, ?_⟩
  · intro a k ha b hb
    cases a <;> cases b
    · rfl
    · exact ha.elim
    · exact hb.elim
    · rfl
  · intro a
    cases a with
    | stop => exact ⟨id, trivial⟩
    | pass =>
      refine ⟨?_, secondInfo⟩
      rintro (he | ⟨x, hx⟩)
      · cases he
      cases x with
      | stop => exact hx
      | pass =>
        obtain he | ⟨y, hy⟩ := hx
        · cases he
        · cases y <;> exact hy

/-- After two passes Row faces the last decision. -/
noncomputable def lastPath : GameTree.Path game.tree third :=
  .decision Move.pass (.decision Move.pass .root)

/-- In an SPE Row stops even at the last, unreached decision. -/
theorem stop_last {a b c : Move} (hs : game.IsSubgamePerfect (profile a b c)) :
    c = .stop := by
  cases c with
  | stop => rfl
  | pass =>
    have hn := hs lastPath (perfectInformation.isSubgame lastPath) row (fun _ => Move.stop)
    change (3 : ℝ) ≤ 2 at hn
    norm_num at hn

private theorem unique_spe (s : game.Profile) (hs : game.IsSubgamePerfect s) :
    s = profile .stop .stop .stop := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, profile a b c = s := ⟨_, _, _, profile_eta s⟩
  have hc := stop_last hs
  subst c
  have hb : b = .stop := by
    cases b with
    | stop => rfl
    | pass =>
      let p : GameTree.Path game.tree second := .decision Move.pass .root
      have hn := hs p (perfectInformation.isSubgame p) col (fun _ => Move.stop)
      change (2 : ℝ) ≤ 1 at hn
      norm_num at hn
  subst b
  cases a with
  | stop => rfl
  | pass =>
    have hn := hs.isNashEquilibrium row (fun _ => Move.stop)
    change (1 : ℝ) ≤ 0 at hn
    norm_num at hn

/-- Stopping at every decision is the unique pure subgame-perfect equilibrium. -/
theorem isSubgamePerfect_iff (s : game.Profile) :
    game.IsSubgamePerfect s ↔ s = profile .stop .stop .stop := by
  refine ⟨unique_spe s, fun he => ?_⟩
  obtain ⟨q, hq⟩ := game.exists_isSubgamePerfect perfectInformation
  rwa [he, ← unique_spe q hq]

/-- Passing at the last move does not upset root Nash when both earlier
moves prescribe stopping. -/
theorem stop_stop_pass_nash :
    game.toNormalForm.IsNashEquilibrium (profile .stop .stop .pass) := by
  apply (game.isNashEquilibrium_iff _).mp
  intro i d
  cases i with
  | row =>
    rw [← profile_eta (Function.update (profile .stop .stop .pass) row d)]
    change game.tree.expectedPayoff (profile (d false) .stop (d true)) row ≤ 1
    cases d false
    · exact le_rfl
    · exact zero_le_one
  | col => exact le_rfl

/-- Row's profitable last-move deviation eliminates this Nash profile. -/
theorem stop_stop_pass_not_isSubgamePerfect :
    ¬game.IsSubgamePerfect (profile .stop .stop .pass) :=
  fun hs => Move.noConfusion (stop_last hs)

/-- Both players prefer passing throughout to the unique SPE outcome. -/
theorem all_pass_strictly_better (i : TwoPlayer) :
    game.toNormalForm.payoff (profile .stop .stop .stop) i <
      game.toNormalForm.payoff (profile .pass .pass .pass) i := by
  rw [game.toNormalForm_payoff, game.toNormalForm_payoff]
  cases i
  · change (1 : ℝ) < 2
    norm_num
  · change (0 : ℝ) < 4
    norm_num

end

end GameTheoryLib.Examples.Centipede
