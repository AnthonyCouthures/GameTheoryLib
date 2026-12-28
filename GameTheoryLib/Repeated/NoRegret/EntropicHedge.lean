module

public import GameTheoryLib.MathlibExtras.NegEntropy
public import GameTheoryLib.Repeated.NoRegret.DualAveraging
public import GameTheoryLib.Repeated.NoRegret.Hedge

/-!
# Hedge as dual averaging with entropy

The softmax function is the mirror map of negative entropy on the probability simplex.
Hedge is therefore dual averaging from the zero score with a constant step size, where the
payoff of an action is its negative loss. Negative entropy is `1`-strongly convex for the
Euclidean norm, so the general results on dual averaging apply to it.
-/

namespace GameTheoryLib.NoRegret

public section

open Finset MathlibExtras Real

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Hedge plays the softmax of the score of dual averaging from zero with constant step
size `η`, where each action's payoff is its negative loss. -/
theorem toLp_hedge_weights (η : ℝ) (loss : ℕ → A → ℝ) (t : ℕ) :
    WithLp.toLp 2 (fun a => (hedge η loss t).weights a) =
      softmax (score (fun _ => η) (fun k => WithLp.toLp 2 fun a => -loss k a) 0 t) := by
  have hscore (a : A) :
      score (fun _ => η) (fun k => WithLp.toLp 2 fun a => -loss k a) 0 t a =
        -η * ∑ s ∈ range t, loss s a := by
    simp [score, WithLp.ofLp_sum, mul_sum]
  ext a
  simp only [softmax, hscore, hedge_weights]

end

end GameTheoryLib.NoRegret
