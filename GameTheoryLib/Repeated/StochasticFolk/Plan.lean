module

public import GameTheoryLib.MathlibExtras.DiscountedComparison
public import GameTheoryLib.Repeated.Stochastic.NPlayer.Value

/-!
# Public plans in stochastic games

A plan prescribes a pure profile at each physical state and public memory.
After actions and the next state are observed, a public draw selects the
new memory. Normalization is explicit throughout this development.
-/

namespace GameTheoryLib.StochasticGame

@[expose] public section

open MathlibExtras Convexity

variable {N S W : Type*} {A : N → Type*} (G : StochasticGame N S A)

/-- Vary patience while holding payoffs and the controlled transition fixed. -/
def atDiscount (d : ℝ) (h₀ : 0 ≤ d) (h₁ : d < 1) : StochasticGame N S A :=
  { G with discount := d, discount_nonneg := h₀, discount_lt_one := h₁ }

/-- A public automaton with pure actions and finitely supported public draws.
The physical state is supplied separately from the memory.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §5.7.1. -/
structure Plan (S : Type*) (A : N → Type*) (W : Type*) where
  /-- Prescribed profile after observing the physical state. -/
  play : W → S → ∀ i, A i
  /-- Public distribution of the next memory conditional on the realized step. -/
  next : W → S → (∀ i, A i) → S → MixedStrategy W

/-- A common nonnegative bound on the absolute stage payoffs. -/
theorem exists_payoff_bound [Finite N] [Finite S] [Finite (∀ i, A i)] :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s a i, |G.payoff s a i| ≤ M := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun x : S × (∀ i, A i) × N =>
    |G.payoff x.1 x.2.1 x.2.2|)).bddAbove
  exact ⟨max 0 B, le_max_left .., fun s a i =>
    (hB ⟨(s, a, i), rfl⟩).trans (le_max_right ..)⟩

namespace Plan

variable (P : Plan S A W)

/-- Law of memory and state after a specified profile, possibly a deviation. -/
noncomputable def kernel (w : W) (s : S) (a : ∀ i, A i) : MixedStrategy (W × S) :=
  (G.transition s a).iConvexComb fun y => (P.next w s a y).map fun u => (u, y)

/-- One-period return from a profile and a scalar continuation. -/
noncomputable def eval (V : W → S → ℝ) (w : W) (s : S) (a : ∀ i, A i) (i : N) : ℝ :=
  (1 - G.discount) * G.payoff s a i + G.discount *
    (G.transition s a).iConvexComb fun y => (P.next w s a y).iConvexComb fun u => V u y

/-- Normalized expected discounted payoff from a public memory and physical state.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §5.7.1. -/
noncomputable def value (w : W) (s : S) (i : N) : ℝ :=
  markovAverage (fun z => P.kernel G z.1 z.2 (P.play z.1 z.2)) G.discount
    (fun z => G.payoff z.2 (P.play z.1 z.2) i) (w, s)

/-- Averaging over a public step in sampling order. -/
theorem kernel_mean (w : W) (s : S) (a : ∀ i, A i) (f : W × S → ℝ) :
    (P.kernel G w s a).iConvexComb f =
      (G.transition s a).iConvexComb fun y => (P.next w s a y).iConvexComb fun u => f (u, y) := by
  simp only [kernel, ← iConvexComb_assoc, iConvexComb_map]

/-- Every continuation inherits a common bound on stage payoffs. -/
theorem abs_value_le {M : ℝ} (hb : ∀ s a i, |G.payoff s a i| ≤ M) (w : W) (s : S) (i : N) :
    |P.value G w s i| ≤ M :=
  abs_markovAverage_le G.discount_nonneg G.discount_lt_one (fun _ => hb _ _ _) _

/-- Public plans satisfy the state-by-state discounted recursion. -/
theorem value_eq [Finite N] [Finite S] [Finite (∀ i, A i)] (w : W) (s : S) (i : N) :
    P.value G w s i = P.eval G (fun u y => P.value G u y i) w s (P.play w s) i := by
  obtain ⟨_, _, hb⟩ := G.exists_payoff_bound
  unfold value
  rw [markovAverage_eq G.discount_nonneg G.discount_lt_one (fun _ => hb _ _ _), kernel_mean]
  rfl

/-- A stationary pure policy needs no memory. -/
noncomputable def ofPolicy (a : S → ∀ i, A i) : Plan S A Unit where
  play _ := a
  next _ _ _ _ := .single ()

/-- A stationary plan gives exactly the normalized stationary value of the
underlying stochastic game. -/
theorem value_ofPolicy [Fintype N] [DecidableEq N] (a : S → ∀ i, A i) (s : S) (i : N) :
    (ofPolicy a).value G () s i =
      (1 - G.discount) * G.value (fun j y => .single (a y j)) s i := by
  unfold value markovAverage discountedAverage StochasticGame.value discountedSum
  have hp : G.nextState (fun j y => .single (a y j)) = fun y => G.transition y (a y) := by
    funext y
    rw [nextState, independentProduct_single, iConvexComb_single]
  rw [hp]
  congr 2
  funext n
  congr 1
  dsimp only
  induction n generalizing s with
  | zero => exact ((G.stateGame s).expectedPayoff_single (a s) i).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', nextMean, kernel_mean,
      nextMean]
    simp only [ofPolicy, iConvexComb_single]
    exact iConvexComb_congr fun y _ => ih y

end Plan

end

end GameTheoryLib.StochasticGame
