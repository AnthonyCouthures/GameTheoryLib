module

public import GameTheoryLib.NormalForm.Stackelberg

/-!
# Investment and adoption

The leader earns 3 if the follower adopts and 1 otherwise. Investment costs
the leader 1. In the first game the follower adopts exactly after investment.
In the second, adoption without investment also maximizes the follower's payoff.
In both games `true` means investing for the leader and adopting for the follower.
-/

namespace GameTheoryLib.Examples.Stackelberg

@[expose] public section

/-- The follower wants to match the investment decision. For either fixed
adoption decision the leader would prefer to save the investment cost. -/
def investment : TwoPlayerGame Bool Bool ℕ where
  payoff₁ invest adopt := (if adopt then 3 else 1) - (if invest then 1 else 0)
  payoff₂ invest adopt := if invest = adopt then 1 else 0

/-- The follower adopts exactly when the leader invests. -/
theorem bestResponse_iff (a b : Bool) : investment.IsFollowerBestResponse a b ↔ b = a := by
  simp only [TwoPlayerGame.IsFollowerBestResponse, Bool.forall_bool]
  cases a <;> cases b <;> decide

/-- The follower has exactly one best reply to each investment decision. -/
theorem unique_bestResponse (a : Bool) : ∃! b, investment.IsFollowerBestResponse a b :=
  ⟨a, (bestResponse_iff a a).mpr rfl, fun b => (bestResponse_iff a b).mp⟩

/-- Without commitment the unique Nash outcome has no investment and no adoption. -/
theorem investment_nash_iff (a b : Bool) :
    investment.toStrategicGame.IsNashEquilibrium (investment.profile a b) ↔
      a = false ∧ b = false := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  simp only [Bool.forall_bool]
  cases a <;> cases b <;> decide

/-- Committing to invest induces adoption and is optimal under either rule. -/
theorem investment_equilibrium (rule : TieBreaking) :
    investment.IsStackelbergEquilibrium rule true true := by
  have follows (a : Bool) : investment.IsStackelbergResponse rule a a :=
    ((bestResponse_iff a a).mpr rfl).isStackelbergResponse (unique_bestResponse a) rule
  exact ⟨follows true, fun a => ⟨a, follows a, by cases a <;> decide⟩⟩

/-- Adoption pays 3 and the investment costs 1. -/
theorem investment_value (rule : TieBreaking) : investment.stackelbergValue rule = 2 :=
  (investment_equilibrium rule).payoff_eq_stackelbergValue.symm

/-- Commitment strictly improves on every pure Nash payoff for the leader. -/
theorem strict_advantage (rule : TieBreaking) {a b : Bool}
    (hn : investment.toStrategicGame.IsNashEquilibrium (investment.profile a b)) :
    investment.payoff₁ a b < investment.stackelbergValue rule := by
  obtain ⟨rfl, rfl⟩ := (investment_nash_iff a b).mp hn
  rw [investment_value]
  decide

/-- Raise only the follower's payoff for adoption without investment from 0 to 1. -/
def tiedInvestment : TwoPlayerGame Bool Bool ℕ where
  payoff₁ := investment.payoff₁
  payoff₂ invest adopt := if invest then investment.payoff₂ invest adopt else 1

/-- Without investment the follower is indifferent between adopting and declining. -/
theorem tied_best_responses :
    tiedInvestment.IsFollowerBestResponse false false ∧
      tiedInvestment.IsFollowerBestResponse false true := by
  constructor <;> intro b <;> cases b <;> decide

/-- Adoption without investment is now a Nash outcome, paying the leader 3. -/
theorem tied_nash :
    tiedInvestment.toStrategicGame.IsNashEquilibrium (tiedInvestment.profile false true) := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  exact ⟨fun a => by cases a <;> decide, tied_best_responses.2⟩

/-- With favorable ties the leader can induce adoption for free. -/
theorem optimistic_equilibrium :
    tiedInvestment.IsStackelbergEquilibrium .optimistic false true := by
  simp only [TwoPlayerGame.IsStackelbergEquilibrium, TwoPlayerGame.IsStackelbergResponse,
    TwoPlayerGame.IsFollowerBestResponse, Bool.forall_bool, Bool.exists_bool]
  decide

/-- With unfavorable ties the leader invests to ensure adoption. -/
theorem pessimistic_equilibrium :
    tiedInvestment.IsStackelbergEquilibrium .pessimistic true true := by
  simp only [TwoPlayerGame.IsStackelbergEquilibrium, TwoPlayerGame.IsStackelbergResponse,
    TwoPlayerGame.IsFollowerBestResponse, Bool.forall_bool, Bool.exists_bool]
  decide

/-- The optimistic leader earns 3 and the pessimistic leader earns 2. -/
theorem tied_values :
    tiedInvestment.stackelbergValue .optimistic = 3 ∧
      tiedInvestment.stackelbergValue .pessimistic = 2 :=
  ⟨optimistic_equilibrium.payoff_eq_stackelbergValue.symm,
    pessimistic_equilibrium.payoff_eq_stackelbergValue.symm⟩

/-- The follower tie changes the optimal commitment payoff strictly. -/
theorem pessimistic_lt_optimistic :
    tiedInvestment.stackelbergValue .pessimistic < tiedInvestment.stackelbergValue .optimistic := by
  rw [tied_values.2, tied_values.1]
  decide

end

end GameTheoryLib.Examples.Stackelberg
