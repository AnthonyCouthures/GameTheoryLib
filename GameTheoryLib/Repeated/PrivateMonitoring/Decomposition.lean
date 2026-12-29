module

public import GameTheoryLib.Repeated.PrivateMonitoring.BeliefFree
public import Mathlib.SetTheory.Cardinal.Finite

import GameTheoryLib.MathlibExtras.EmpiricalLaw

/-!
# Strong decomposition with two players

Index a decomposition by the player `j` making the promise. Their opponent
earns the promised payoff. The mixed action and successor rule both belong
to `j`, so the rule can use exactly `j`'s realized action and signal.
-/

namespace GameTheoryLib.PrivateGame

public section

open MathlibExtras Convexity

variable {N : Type*} {Z : N → Type*} (two : Nat.card N = 2)

/-- The unique other player, for any two-element player type. -/
@[expose] noncomputable def opponent (j : N) : N :=
  ((Nat.card_eq_two_iff' j).mp two).exists.choose

@[simp]
theorem opponent_ne (j : N) : opponent two j ≠ j :=
  ((Nat.card_eq_two_iff' j).mp two).exists.choose_spec

/-- Identify the opponent from an inequality of players. -/
theorem opponent_eq {i j : N} (h : i ≠ j) : opponent two j = i :=
  ((Nat.card_eq_two_iff' j).mp two).unique (opponent_ne two j) h

@[simp]
theorem opponent_opponent (j : N) : opponent two (opponent two j) = j :=
  opponent_eq two (opponent_ne two j).symm

variable (G : PrivateGame N Z)

/-- A regime lists the actions allowed to each player. -/
abbrev Regime := ∀ i, Set (G.game.stage.strategy i)

/-- The profile from the promising player's action and the opponent's test action. -/
@[expose] noncomputable def pair (j : N) (y : G.game.stage.strategy j)
    (x : G.game.stage.strategy (opponent two j)) : G.game.stage.Profile := by
  classical
  exact fun k => if h : k = j then h.symm ▸ y else opponent_eq two h ▸ x

@[simp]
theorem pair_self (j : N) (y : G.game.stage.strategy j)
    (x : G.game.stage.strategy (opponent two j)) : G.pair two j y x j = y := by
  simp [pair]

@[simp]
theorem pair_opponent (j : N) (y : G.game.stage.strategy j)
    (x : G.game.stage.strategy (opponent two j)) : G.pair two j y x (opponent two j) = x := by
  simp [pair]

/-- Expected return to the opponent from choosing `x` when `j` mixes according
to `p` and promises `γ`. Only the marginal at `j` enters.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (14.2.1). -/
@[expose] noncomputable def response (j : N) (p : MixedStrategy (G.game.stage.strategy j))
    (γ : G.Observation j → ℝ) (x : G.game.stage.strategy (opponent two j)) : ℝ :=
  p.iConvexComb fun y =>
    let a := G.pair two j y x
    (1 - G.game.discount) * G.game.stage.payoff a (opponent two j) +
      G.game.discount * (G.marginal j a).iConvexComb (fun z => γ (y, z))

/-- The two-player return is the ordinary behavioral deviation return whenever
the continuation for the opponent depends only on the promisor's observation. -/
theorem pureReturn_eq_response [Fintype N] [DecidableEq N]
    (α : G.game.stage.mixedExtension.Profile) (V : G.Outcome → N → ℝ)
    (j : N) (γ : G.Observation j → ℝ)
    (h : ∀ o, V o (opponent two j) = γ (G.observe j o))
    (x : G.game.stage.strategy (opponent two j)) :
    G.game.pureReturn α (G.promise V) (opponent two j) x = G.response two j (α j) γ x := by
  have hp (a : G.game.stage.Profile) :
      StrategicGame.deviate a (opponent two j) x = G.pair two j (a j) x := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [(opponent_ne two j).symm]
    · rw [← opponent_eq two hk]
      simp
  unfold RepeatedGame.pureReturn response
  rw [← iConvexComb_independentProduct_apply α j]
  refine iConvexComb_congr fun a _ => ?_
  simp only [hp, promise, h, observe, pair_self, marginal_eq]

/-- A mixture within the regime supports the opponent's entire regime at
`v` if every allowed action earns `v` and no action yields more.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 14.2.1. -/
@[expose] def Supports (R : G.Regime) (j : N) (p : MixedStrategy (G.game.stage.strategy j))
    (γ : G.Observation j → ℝ) (v : ℝ) : Prop :=
  (∀ y ∈ p.weights.support, y ∈ R j) ∧
  ∀ x, G.response two j p γ x ≤ v ∧ (x ∈ R (opponent two j) → G.response two j p γ x = v)

/-- Payoffs that player `j` can deliver to the opponent with continuation
promises in `U`. The same promise rule must work for all test actions.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 14.2.3. -/
@[expose] def strongB (R : G.Regime) (j : N) (U : Set ℝ) : Set ℝ :=
  {v | ∃ (p : MixedStrategy (G.game.stage.strategy j)) (γ : G.Observation j → ℝ),
    (∀ z, γ z ∈ U) ∧ G.Supports two R j p γ v}

/-- Any enlargement of the continuation menu preserves strong decompositions. -/
theorem monotone_strongB (R : G.Regime) (j : N) : Monotone (G.strongB two R j) := by
  rintro _ _ h _ ⟨p, γ, hγ, hp⟩
  exact ⟨p, γ, fun z => h (hγ z), hp⟩

/-- At each player, the next menu `U` generates the current menu `V` under regime `R`. -/
@[expose] def StronglyGenerates (R : G.Regime) (U V : N → Set ℝ) : Prop :=
  ∀ j, V (opponent two j) ⊆ G.strongB two R j (U (opponent two j))

/-- Every payoff in each coordinate menu decomposes on that same menu.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 14.2.3. -/
@[expose] def StronglySelfGenerating (R : G.Regime) (V : N → Set ℝ) : Prop :=
  G.StronglyGenerates two R V V

end

end GameTheoryLib.PrivateGame
