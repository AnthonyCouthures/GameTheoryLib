module

public import GameTheoryLib.NormalForm.Potential.Basic
public import GameTheoryLib.Repeated.Stochastic.NPlayer.BestResponse

import GameTheoryLib.NormalForm.Potential.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Markov potential games

For each first state there is one function of the policies that changes exactly
as the value of any player who changes their stationary policy. Such a game has
a Nash policy without mixing. A potential in every state is not enough, because
the actions also move the state. It is enough if the actions do not move the
state, or if the payoffs of any two players differ by a constant.
-/

namespace GameTheoryLib.StochasticGame

public section

open Convexity Function MathlibExtras

variable {N S : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] {G : StochasticGame N S A}

/-- When player `i` changes their stationary policy, `Φ s` changes as their value from the first
state `s`. There is one potential for each first state.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Definition 2. -/
@[expose] def IsMarkovPotential (G : StochasticGame N S A) (Φ : S → Policy S A → ℝ) : Prop :=
  ∀ s, (G.policyGame s).IsExactPotential (Φ s)

/-- A Markov potential with payoffs between `-R` and `R` increases by at most
`2 * |N| * R / (1 - β)` between any two policies.

Reference: Ding, Wei, Zhang & Jovanovic, *Independent Policy Gradient for Large-Scale Markov
Potential Games* (arXiv:2202.04129v3), Lemma 18, for payoffs between zero and one. -/
theorem IsMarkovPotential.iConvexComb_sub_le {Φ : S → Policy S A → ℝ} {R : ℝ}
    (hΦ : G.IsMarkovPotential Φ)
    (hR : ∀ s a i, |G.payoff s a i| ≤ R) (μ : StdSimplex ℝ S) (π π' : Policy S A) :
    (μ.iConvexComb fun s => Φ s π') - (μ.iConvexComb fun s => Φ s π) ≤
      2 * Fintype.card N * R / (1 - G.discount) := by
  have key (t : Finset N) (s : S) : Φ s (t.piecewise π' π) - Φ s π ≤
      t.card * (2 * (R / (1 - G.discount))) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      have h : Φ s (update (t.piecewise π' π) i (π' i)) - Φ s (t.piecewise π' π) =
          G.value (update (t.piecewise π' π) i (π' i)) s i - G.value (t.piecewise π' π) s i :=
        hΦ s (t.piecewise π' π) i (π' i)
      have h₁ := (abs_le.mp (G.abs_value_le (update (t.piecewise π' π) i (π' i)) hR s i)).2
      have h₂ := (abs_le.mp (G.abs_value_le (t.piecewise π' π) hR s i)).1
      rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hi, Nat.cast_add_one]
      linarith only [h, h₁, h₂, ih]
  rw [← iConvexComb_sub]
  refine (iConvexComb_mono fun s _ => ?_).trans_eq (iConvexComb_const μ _)
  have := key Finset.univ s
  rw [Finset.piecewise_univ, Finset.card_univ] at this
  exact this.trans_eq (by ring)

/-- A finite Markov potential game has a deterministic Nash policy.

The source maximizes a single potential over all mixed policies and then removes the mixing,
one player at a time. Its potential depends on the first state, so a single maximum is not
defined. Here the potentials of all first states are added, and only deterministic policies
are compared. No continuity is needed.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Theorem 3.1. -/
theorem IsMarkovPotential.exists_deterministic_nash [Finite S] [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {Φ : S → Policy S A → ℝ} (hΦ : G.IsMarkovPotential Φ) :
    ∃ d : ∀ i, S → A i, G.IsNashPolicy fun i s => .single (d i s) := by
  let := Fintype.ofFinite S
  let pure (d : ∀ i, S → A i) : Policy S A := fun i s => .single (d i s)
  have hu (d : ∀ i, S → A i) (i : N) (e : S → A i) :
      pure (update d i e) = update (pure d) i fun s => .single (e s) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [pure, update_self]
    · simp only [pure, update_of_ne hj]
  -- Players choose deterministic policies and earn the sum of their values over first states.
  let H : StrategicGame N ℝ := ⟨fun i => S → A i, fun d i => ∑ s, G.value (pure d) s i⟩
  have hH : H.IsExactPotential fun d => ∑ s, Φ s (pure d) := by
    intro d i (e : S → A i)
    change ∑ s, Φ s (pure (update d i e)) - ∑ s, Φ s (pure d) =
      ∑ s, G.value (pure (update d i e)) s i - ∑ s, G.value (pure d) s i
    rw [hu, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => hΦ s (pure d) i _
  have : Finite H.Profile := inferInstanceAs (Finite (∀ i, S → A i))
  have : Nonempty H.Profile := inferInstanceAs (Nonempty (∀ i, S → A i))
  obtain ⟨d, hd⟩ :=
    hH.isOrdinalPotential.isGeneralizedOrdinalPotential.exists_isNashEquilibrium
  refine ⟨d, isNashPolicy_iff_actionValue_le.mpr fun i =>
    actionValue_le_of_sum_le (π := pure d) (d := d i) rfl fun e => ?_⟩
  rw [← hu]
  exact hd i e

/-- Suppose that the actions do not move the state, and that the game at each state has an
exact potential for mixed actions. Then the discounted sum of these potentials is a Markov
potential. The state may still move at random.

The source starts from potentials for pure actions, see
`isMarkovPotential_of_isExactPotential_stateGame`.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Proposition 3.2,
condition C1. -/
theorem isMarkovPotential_of_transition_eq [Finite S] {P : S → StdSimplex ℝ S}
    {Ψ : S → (∀ i, MixedStrategy (A i)) → ℝ} (hP : ∀ s a, G.transition s a = P s)
    (hΨ : ∀ s, (G.stateGame s).mixedExtension.IsExactPotential (Ψ s)) :
    G.IsMarkovPotential fun s π => discountedSum P G.discount (fun y => Ψ y fun j => π j y) s := by
  have hn (π : Policy S A) : G.nextState π = P := by
    funext s
    simp only [nextState, hP, iConvexComb_const]
  intro s (π : Policy S A) i (q : S → MixedStrategy (A i))
  let f (π : Policy S A) (y : S) : ℝ := (G.stateGame y).expectedPayoff (fun j => π j y) i
  let g (π : Policy S A) (y : S) : ℝ := Ψ y fun j => π j y
  have hsum : f (update π i q) + g π = f π + g (update π i q) := by
    funext y
    have hu : (fun j => update π i q j y) = update (fun j => π j y) i (q y) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self, update_self]
      · rw [update_of_ne hj, update_of_ne hj]
    have hy : g (update π i q) y - g π y = f (update π i q) y - f π y := by
      simp only [f, g, hu]
      exact hΨ y (fun j => π j y) i (q y)
    simp only [Pi.add_apply]
    linarith only [hy]
  have h := congrArg (discountedSum P G.discount) hsum
  rw [discountedSum_add G.abs_discount_lt_one, discountedSum_add G.abs_discount_lt_one] at h
  have hs := congrFun h s
  have hv (π : Policy S A) : G.value π s i = discountedSum P G.discount (f π) s := by
    rw [value, hn]
  change discountedSum P G.discount (g (update π i q)) s - discountedSum P G.discount (g π) s =
    G.value (update π i q) s i - G.value π s i
  rw [hv, hv]
  simp only [Pi.add_apply] at hs
  linarith only [hs]

/-- If the actions do not move the state and every state game has an exact potential for pure
actions, then the expected discounted sum of these potentials is a Markov potential.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Proposition 3.2,
condition C1. -/
theorem isMarkovPotential_of_isExactPotential_stateGame [Finite S] {P : S → StdSimplex ℝ S}
    {φ : S → (∀ i, A i) → ℝ} (hP : ∀ s a, G.transition s a = P s)
    (hφ : ∀ s, (G.stateGame s).IsExactPotential (φ s)) :
    G.IsMarkovPotential fun s π => discountedSum P G.discount
      (fun y => (independentProduct fun j => π j y).iConvexComb (φ y)) s :=
  isMarkovPotential_of_transition_eq hP fun s => (hφ s).mixedExtension

/-- If the players' payoffs differ from a common payoff `r` only by constants, then the expected
discounted sum of `r` is a Markov potential, whatever the transitions.

The source also has a weaker condition C2 on the differences, which is not covered here.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Remark 3, item 2. -/
theorem isMarkovPotential_of_payoff_eq_add [Finite S] {r : S → (∀ i, A i) → ℝ} {c : N → ℝ}
    (h : ∀ s a i, G.payoff s a i = r s a + c i) :
    G.IsMarkovPotential fun s π => discountedSum (G.nextState π) G.discount
      (fun y => (independentProduct fun j => π j y).iConvexComb (r y)) s := by
  have hv (π : Policy S A) (s : S) (i : N) : G.value π s i =
      discountedSum (G.nextState π) G.discount
        (fun y => (independentProduct fun j => π j y).iConvexComb (r y)) s +
          c i / (1 - G.discount) := by
    have hf : (fun y => (G.stateGame y).expectedPayoff (fun j => π j y) i) =
        (fun y => (independentProduct fun j => π j y).iConvexComb (r y)) + fun _ => c i := by
      funext y
      refine (iConvexComb_independentProduct (fun j => π j y) fun a => G.payoff y a i).symm.trans ?_
      simp only [h, Pi.add_apply]
      exact iConvexComb_add_const _ _ _
    rw [value, hf, discountedSum_add G.abs_discount_lt_one, Pi.add_apply,
      discountedSum_const G.abs_discount_lt_one]
  intro s (π : Policy S A) i (q : S → MixedStrategy (A i))
  change _ = G.value (update π i q) s i - G.value π s i
  rw [hv, hv, add_sub_add_right_eq_sub]
  rfl

end

end GameTheoryLib.StochasticGame
