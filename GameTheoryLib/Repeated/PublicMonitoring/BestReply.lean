module

public import GameTheoryLib.Repeated.PublicMonitoring.Deviation

import GameTheoryLib.MathlibExtras.DiscountedOptimum
import GameTheoryLib.Repeated.Discounted.MixedMinmax
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Public best replies against public opponents

A deterministic rule depending on the public state and current draw
maximizes payoff against the given opponents, even among replies that
remember private actions. The same rule works from every starting state.
-/

namespace GameTheoryLib.PublicGame

public section

open MathlibExtras Convexity StrategicGame

variable {N Y Ω W : Type*} [Fintype N] [DecidableEq N] {G : PublicGame N Y}

namespace Plan

variable (σ : G.Plan Ω W)

/-- Follow a deterministic public rule even when the full private history is available. -/
@[expose] noncomputable def publicReply (i : N) (f : W → Ω → G.game.stage.strategy i) (w : W) :
    G.Deviation Ω i := fun _ h o => .single (f (σ.publicState w h) o)

/-- A single pure public rule is a best reply to public opponents at every
state and draw, even among private behavioral strategies. The opponents
need not be in equilibrium.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 7.1.1. -/
theorem exists_public_bestReply [Finite Y] [Finite Ω] [∀ j, Finite (G.game.stage.strategy j)]
    (i : N) [Nonempty (G.game.stage.strategy i)] :
    ∃ f : W → Ω → G.game.stage.strategy i, ∀ w o (τ : G.Deviation Ω i),
      σ.privatePayoff w o i τ ≤ σ.privatePayoff w o i (σ.publicReply i f w) := by
  obtain ⟨M, hM⟩ := G.game.stage.mixedExtension.boundedPayoff_of_continuous
    G.game.stage.continuous_expectedPayoff i
  let β (s : W) (b : Ω) (x : G.game.stage.strategy i) := deviate (σ.play s b) i (.single x)
  obtain ⟨V, f, hb, hv, hbest⟩ := exists_discounted_maximum σ.lottery
    (fun s b x => G.signalLaw (β s b x))
    (fun s b x => G.game.stage.expectedPayoff (β s b x) i) σ.next
    G.game.discount_nonneg G.game.discount_lt_one.le (abs_nonneg M)
    (fun _ _ _ => (hM _).trans (le_abs_self M))
  let v (s : W) (_ : N) := V s
  let U (s : W) (b : Ω) := G.eval (β s b (f s b)) (fun y => v (σ.next s b y)) i
  refine ⟨f, fun w o τ => (σ.privatePayoff_le_of_rec i v U hb hv hbest w o τ).trans_eq ?_⟩
  rw [σ.privatePayoff_eq_of_rec w o i _ v hb ?_]
  · simp only [publicReply, iConvexComb_single]
    rfl
  · intro n u _
    simp only [publicReply, iConvexComb_single]
    exact (hv _).symm

end Plan

end

end GameTheoryLib.PublicGame
