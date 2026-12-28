import GameTheoryLib.NormalForm

open GameTheoryLib

/-- Each player shows heads or tails. The first player wins if the coins match. -/
def pennies : TwoPlayerGame Bool Bool ℤ where
  payoff₁ a b := if a = b then 1 else -1
  payoff₂ a b := if a = b then -1 else 1

/-- Matching pennies has no pure Nash equilibrium. -/
theorem pennies_no_pure_nash (a b : Bool) :
    ¬ pennies.toStrategicGame.IsNashEquilibrium (pennies.profile a b) := by
  rw [pennies.isNashEquilibrium_iff]
  revert a b
  decide
