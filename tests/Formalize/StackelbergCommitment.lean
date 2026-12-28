import GameTheoryLib.NormalForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tutorial 2: Verify a Stackelberg equilibrium and the value of commitment

Part A revisits the continuous Cournot duopoly as a leader–follower game and
proves the first-mover advantage via `IsStackelbergEquilibrium.nash_payoff_le`.
Part B shows a finite entry-deterrence game where follower indifference splits
the optimistic and pessimistic `stackelbergValue`.
-/

open GameTheoryLib

namespace Formalize.StackelbergCommitment

-- ## Part A: Continuous Stackelberg Cournot (unique follower reply)

/-- Symmetric Cournot duopoly with demand intercept `a` and marginal cost `c`. -/
def cournot (a c : ℝ) : TwoPlayerGame ℝ ℝ ℝ where
  payoff₁ q₁ q₂ := (a - q₁ - q₂ - c) * q₁
  payoff₂ q₁ q₂ := (a - q₁ - q₂ - c) * q₂

/-- Against leader output `q₁`, the follower's unique best response is `(a - c - q₁) / 2`. -/
theorem follower_bestResponse_iff (a c q₁ q₂ : ℝ) :
    (cournot a c).IsFollowerBestResponse q₁ q₂ ↔ q₂ = (a - c - q₁) / 2 := by
  constructor
  · intro h
    have hopt := h ((a - c - q₁) / 2)
    dsimp [cournot] at hopt
    nlinarith [sq_nonneg (q₂ - (a - c - q₁) / 2)]
  · rintro rfl q₂'
    dsimp [cournot]
    nlinarith [sq_nonneg (q₂' - (a - c - q₁) / 2)]

/-- Committing to `(a - c) / 2` with follower reply `(a - c) / 4` is a Stackelberg
equilibrium under both optimistic and pessimistic tie-breaking. -/
theorem cournot_stackelberg (a c : ℝ) (rule : TieBreaking) :
    (cournot a c).IsStackelbergEquilibrium rule ((a - c) / 2) ((a - c) / 4) := by
  have uniqueReply (q₁ : ℝ) : ∃! q₂, (cournot a c).IsFollowerBestResponse q₁ q₂ :=
    ⟨(a - c - q₁) / 2, (follower_bestResponse_iff a c q₁ _).mpr rfl,
      fun _ h => (follower_bestResponse_iff a c q₁ _).mp h⟩
  have resp (q₁ : ℝ) :
      (cournot a c).IsStackelbergResponse rule q₁ ((a - c - q₁) / 2) :=
    ((follower_bestResponse_iff a c q₁ _).mpr rfl).isStackelbergResponse (uniqueReply q₁) rule
  refine ⟨?_, fun q₁ => ⟨(a - c - q₁) / 2, resp q₁, ?_⟩⟩
  · simpa [show (a - c - (a - c) / 2) / 2 = (a - c) / 4 by ring] using resp ((a - c) / 2)
  · dsimp [cournot]
    nlinarith [sq_nonneg (q₁ - (a - c) / 2)]

/-- The leader earns at least the simultaneous Cournot–Nash payoff. -/
theorem cournot_firstMover_advantage (a c : ℝ) (rule : TieBreaking) :
    (cournot a c).payoff₁ ((a - c) / 3) ((a - c) / 3) ≤
      (cournot a c).payoff₁ ((a - c) / 2) ((a - c) / 4) := by
  have hNash : (cournot a c).toStrategicGame.IsNashEquilibrium
      ((cournot a c).profile ((a - c) / 3) ((a - c) / 3)) := by
    rw [TwoPlayerGame.isNashEquilibrium_iff]
    constructor <;> intro q <;> dsimp [cournot] <;> nlinarith [sq_nonneg (q - (a - c) / 3)]
  have hUnique : ∃! q₂, (cournot a c).IsFollowerBestResponse ((a - c) / 3) q₂ :=
    ⟨(a - c) / 3, (follower_bestResponse_iff a c _ _).mpr (by ring),
      fun _ h => by linarith [(follower_bestResponse_iff a c _ _).mp h]⟩
  exact (cournot_stackelberg a c rule).nash_payoff_le hNash hUnique

-- ## Part B: Finite commitment with follower ties (`stackelbergValue`)

/-- `true` means committing to high capacity (leader) and entering (follower).
Without commitment (`false`), the follower is indifferent between staying out and entering. -/
def deterrence : TwoPlayerGame Bool Bool ℕ where
  payoff₁ commit enter :=
    match commit, enter with
    | false, false => 4
    | false, true  => 1
    | true,  false => 3
    | true,  true  => 0
  payoff₂ commit enter := if commit && enter then 0 else 1

/-- Optimistically, the leader saves capacity and relies on favorable tie-breaking. -/
theorem deterrence_optimistic :
    deterrence.IsStackelbergEquilibrium .optimistic false false := by
  simp only [TwoPlayerGame.IsStackelbergEquilibrium, TwoPlayerGame.IsStackelbergResponse,
    TwoPlayerGame.IsFollowerBestResponse, Bool.forall_bool, Bool.exists_bool]
  decide

/-- Pessimistically, the leader commits to high capacity to eliminate the follower tie. -/
theorem deterrence_pessimistic :
    deterrence.IsStackelbergEquilibrium .pessimistic true false := by
  simp only [TwoPlayerGame.IsStackelbergEquilibrium, TwoPlayerGame.IsStackelbergResponse,
    TwoPlayerGame.IsFollowerBestResponse, Bool.forall_bool, Bool.exists_bool]
  decide

/-- The follower tie strictly separates the pessimistic and optimistic Stackelberg values. -/
theorem deterrence_values :
    deterrence.stackelbergValue .pessimistic = 3 ∧
      deterrence.stackelbergValue .optimistic = 4 ∧
      deterrence.stackelbergValue .pessimistic < deterrence.stackelbergValue .optimistic := by
  have hp : deterrence.stackelbergValue .pessimistic = 3 :=
    deterrence_pessimistic.payoff_eq_stackelbergValue.symm
  have ho : deterrence.stackelbergValue .optimistic = 4 :=
    deterrence_optimistic.payoff_eq_stackelbergValue.symm
  exact ⟨hp, ho, by omega⟩

end Formalize.StackelbergCommitment
