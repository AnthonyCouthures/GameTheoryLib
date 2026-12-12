import Lean
import Lean4Games.Examples

/-! # Axiom dependencies of the library and examples

Check every project module and all its declarations, including private helpers.
Keep individual reports below so changes to a theorem's assumptions are easy to review.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let sources ← System.FilePath.walkDir "Lean4Games"
  for path in sources.push "Lean4Games.lean" do
    if path.extension == some "lean" then
      let mod ← moduleNameOfFileName path none
      unless env.header.moduleNames.contains mod do
        throwError "Missing module {mod}. Add an import to Audit.lean."
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Lean4Games).isPrefixOf mod do continue
    for name in data.constNames do
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on unexpected axiom {ax}"

#print axioms Lean4Games.StrategicGame.Survives.mono
#print axioms Lean4Games.bestReply_survives_succ
#print axioms Lean4Games.IsNashEquilibrium.survives
#print axioms Lean4Games.nash_eq_of_dominanceSolvable
#print axioms Lean4Games.deviate_bestReply_survives
#print axioms Lean4Games.existsUnique_nash_of_bestReplies
#print axioms Lean4Games.existsUnique_nash_of_dominanceSolvable
#print axioms Lean4Games.isNash_iff_no_improvement
#print axioms Lean4Games.Examples.unique_nash
#print axioms Lean4Games.Examples.improvement_cycle
#print axioms Lean4Games.Examples.no_exit_left_improvement

#print axioms Lean4Games.Examples.exit_left_nash
#print axioms Lean4Games.Examples.row_after_one
#print axioms Lean4Games.Examples.column_after_two
#print axioms Lean4Games.Examples.solvable
