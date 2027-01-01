import GameTheoryLib.ExtensiveForm
import GameTheoryLib.Examples.ExtensiveForm

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

section Centipede

open GameTheoryLib.Examples

example : Centipede.game.toNormalForm.IsNashEquilibrium (Centipede.profile .stop .stop .pass) :=
  Centipede.stop_stop_pass_nash

example : ¬Centipede.game.IsSubgamePerfect (Centipede.profile .stop .stop .pass) :=
  Centipede.stop_stop_pass_not_isSubgamePerfect

example : Centipede.game.tree.backwardInduction = Centipede.profile .stop .stop .stop :=
  (Centipede.isSubgamePerfect_iff _).mp Centipede.perfectInformation.isSubgamePerfect

example (i : TwoPlayer) :
    Centipede.game.toNormalForm.payoff (Centipede.profile .stop .stop .stop) i <
    Centipede.game.toNormalForm.payoff (Centipede.profile .pass .pass .pass) i :=
  Centipede.all_pass_strictly_better i

end Centipede

section EndlessPlay

open GameTheoryLib.Examples.EndlessPlay

-- Without the assumption that every play ends, both sides can lack a forced win.
example : ¬ game.CanWin .white (.white, false) ∧ ¬ game.CanWin .black (.white, false) :=
  ⟨not_canWin _ _, not_canWin _ _⟩

end EndlessPlay

section Entry

open GameTheoryLib.Examples.EntryDeterrence

example (s : EntryDeterrence.game.Profile) :
    ∃ e r, EntryDeterrence.profile e r = s :=
  ⟨_, _, profile_eta s⟩

-- The two off-path replies give exactly the same history but different incentives to enter.
example : EntryDeterrence.game.outcome (EntryDeterrence.profile .out .fight) =
    EntryDeterrence.game.outcome (EntryDeterrence.profile .out .accommodate) :=
  outcome_out _ _

example : ¬ EntryDeterrence.game.toNormalForm.IsNashEquilibrium
    (EntryDeterrence.profile .out .accommodate) := by
  rw [EntryDeterrence.isNashEquilibrium_iff]
  simp

example : EntryDeterrence.game.toNormalForm.IsNashEquilibrium
    (EntryDeterrence.profile .enter .accommodate) :=
  (EntryDeterrence.isNashEquilibrium_iff _ _).mpr (.inl ⟨rfl, rfl⟩)

example : EntryDeterrence.game.IsNashEquilibrium (EntryDeterrence.profile .out .fight) :=
  (EntryDeterrence.game.isNashEquilibrium_iff _).mpr
    ((EntryDeterrence.isNashEquilibrium_iff _ _).mpr (.inr ⟨rfl, rfl⟩))

example : ¬ EntryDeterrence.game.toNormalForm.IsNashEquilibrium
    (EntryDeterrence.profile .enter .fight) := by
  rw [EntryDeterrence.isNashEquilibrium_iff]
  simp

example : EntryDeterrence.game.toNormalForm.payoff (EntryDeterrence.profile .out .fight) .col =
    EntryDeterrence.game.toNormalForm.payoff (EntryDeterrence.profile .out .accommodate) .col := by
  rw [normalForm_payoff, normalForm_payoff]
  rfl

example : afterEntry.expectedPayoff (EntryDeterrence.profile .out .fight) .col <
    afterEntry.expectedPayoff (EntryDeterrence.profile .out .accommodate) .col :=
  accommodate_strictly_better

example : EntryDeterrence.entryPath.IsProperSubgame :=
  EntryDeterrence.perfectInformation.isSubgame EntryDeterrence.entryPath

example : ¬EntryDeterrence.game.IsSubgamePerfect (EntryDeterrence.profile .out .fight) :=
  EntryDeterrence.not_isSubgamePerfect_out_fight

example : EntryDeterrence.game.IsSubgamePerfect (EntryDeterrence.profile .enter .accommodate) :=
  (EntryDeterrence.isSubgamePerfect_iff _).mpr rfl

example (i : TwoPlayer) : EntryDeterrence.game.PerfectRecall i :=
  EntryDeterrence.perfectInformation.perfectRecall i

end Entry

section Forgetful

open GameTheoryLib.Examples.ImperfectRecall

-- Forgetting the first choice breaks perfect recall without any repeated visit.
example : ¬ ImperfectRecall.game.PerfectRecall () ∧ ImperfectRecall.game.NoAbsentMindedness () :=
  ⟨not_perfectRecall, noAbsentMindedness⟩

-- Product laws still reproduce every behavioral strategy.
example (β : ImperfectRecall.game.BehavioralProfile) :
    ImperfectRecall.game.mixedOutcome (fun i => ImperfectRecall.info.mixedOfBehavioral (β i)) =
      ImperfectRecall.game.behavioralOutcome β :=
  ImperfectRecall.game.mixedOutcome_mixedOfBehavioral (fun _ => noAbsentMindedness) β

-- The correlated lottery never mismatches, which no local randomization achieves
-- together with both matching histories.
example : (ImperfectRecall.game.mixedOutcome fun _ => matching).weights (leaf false true) = 0 ∧
    (ImperfectRecall.game.mixedOutcome fun _ => matching).weights (leaf true true) = 1 / 2 := by
  rw [ImperfectRecall.mixedOutcome_weights, ImperfectRecall.mixedOutcome_weights]
  simp

example (β : ImperfectRecall.game.BehavioralProfile) :
    ImperfectRecall.game.behavioralOutcome β ≠ ImperfectRecall.game.mixedOutcome fun _ => matching :=
  behavioralOutcome_ne_mixedOutcome β

example : ¬ ∃ β, ImperfectRecall.game.RealizationEquivalent () matching β :=
  not_exists_realizationEquivalent

end Forgetful

section TakeAway

open GameTheoryLib.Examples.TakeAway

-- With 21 stones, the side that starts wins. With 20 stones, it loses.
example : game.CanWin .white (21, .white) := (canWin_iff 21 .white).mpr (by decide)
example : game.CanWin .black (20, .white) := (canWin_other_iff 20 .white).mpr (by decide)

end TakeAway
