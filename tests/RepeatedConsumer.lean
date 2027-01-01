import GameTheoryLib.Repeated
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Algebra.Module.FiniteDimension

open GameTheoryLib GameTheoryLib.MathlibExtras ZeroSumStochasticGame MeasureTheory

section Approachability

open Convexity MathlibExtras MeasureTheory VectorGame

variable {U W E : Type*} [Finite U] [Finite W] [Nonempty U] [Nonempty W] [MeasurableSpace U]
  [MeasurableSpace W] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- A linear subspace can be a target. In finite dimension it is complete.
example [FiniteDimensional ℝ E] {G : VectorGame U W E} (V : Submodule ℝ E)
    (h : G.IsResponsive V) (hG : ∀ u w u' w', ‖G.payoff u w - G.payoff u' w'‖ ≤ 1) :
    ∃ σ : VectorGame.Strategy U W U, ∀ (τ : VectorGame.Strategy U W W) (n : ℕ), 0 < n →
      ∫ x, Metric.infDist (G.average (Trajectory.past n x)) (V : Set E) ^ 2 ∂pathLaw σ τ ≤
        4 / n := by
  have := h.exists_forall_integral_sq_infDist_le (V.isClosed_of_finiteDimensional.isComplete)
    V.convex hG
  norm_num at this
  exact this

-- A set that contains a target with responses has responses too.
example {G : VectorGame U W E} {S T : Set E} (h : G.IsResponsive S) (hST : S ⊆ T) :
    G.IsResponsive T :=
  fun q => (h q).imp fun _ hp => hST hp

-- If a target is approachable, some strategy leads there almost surely against every opponent.
example {G : VectorGame U W E} {S : Set E} (h : G.IsApproachable S) :
    ∃ σ : VectorGame.Strategy U W U, ∀ τ : VectorGame.Strategy U W W, ∀ᵐ x ∂pathLaw σ τ,
      Filter.Tendsto (fun n => Metric.infDist (G.average (Trajectory.past n x)) S) Filter.atTop
        (nhds 0) :=
  h.imp fun _ hσ => hσ.ae_tendsto

-- A single point is approachable exactly when it is an expected payoff against every mixture.
example {G : VectorGame U W E} (z : E) :
    G.IsApproachable {z} ↔ ∀ q, ∃ p, G.expectedPayoff p q = z :=
  isApproachable_iff_isResponsive (Set.singleton_nonempty z) isCompact_singleton.isComplete
    (convex_singleton z)

-- A B-set need not be convex, and any larger target is approachable too.
example {G : VectorGame U W E} {S T : Set E} (h : G.IsBSet S) (hST : S ⊆ T) :
    G.IsApproachable T :=
  h.isApproachable.mono h.nonempty hST

-- The whole space is a B-set of every game.
example {G : VectorGame U W E} : G.IsBSet Set.univ :=
  fun x _ hx => absurd (Set.mem_univ x) hx

end Approachability

section ArbitraryGame

variable {S U W : Type*} (G : ZeroSumStochasticGame S U W) (s : S)
  (σ : Strategy S U W U) (τ : Strategy S U W W) (v : S → ℝ)

example (p : MixedStrategy U) (q : MixedStrategy W) :
    (G.stepDist s p q).iConvexComb (fun z => G.cost s z.row z.col + G.discount * v z.next) =
      (G.auxiliary v s).expectedCost p q :=
  G.stepDist_auxiliary v s p q

example {z₁ z₂ : Step S U W} (hr : z₁.row = z₂.row) (hc : z₁.col = z₂.col)
    (hn : z₁.next = z₂.next) : z₁ = z₂ := by
  ext <;> assumption

variable [Finite U] [Finite W] [Finite S]

example : IsProbabilityMeasure (G.pathMeasure s σ τ) := inferInstance

example : Integrable (G.total s) (G.pathMeasure s σ τ) := G.integrable_total s

example : G.estimate s σ τ v 1 =
    (G.auxiliary v s).expectedCost (σ 0 (s, Fin.elim0)) (τ 0 (s, Fin.elim0)) :=
  G.estimate_one s σ τ v

-- A one-step equation suffices even for two nonstationary strategies.
example (h : ∀ n a, (G.auxiliary v (current a)).expectedCost (σ n a) (τ n a) = v (current a)) :
    G.discountedCost s σ τ = v s :=
  G.discountedCost_eq_of_auxiliary_eq s σ τ v h

variable [Nonempty U] [Nonempty W]

example (h : G.shapley v = v) : v = G.value := (G.value_eq_of_fixedPoint h).symm

-- The same mixtures work against every behavioral deviation in every initial state.
example : ∃ (p : S → MixedStrategy U) (q : S → MixedStrategy W),
    ∀ s σ τ, G.discountedCost s (stationary p) τ ≤ G.value s ∧
      G.value s ≤ G.discountedCost s σ (stationary q) := by
  obtain ⟨p, q, h⟩ := G.exists_auxiliary_saddles G.value
  exact ⟨p, q, fun s σ τ => G.stationary_guarantees s σ τ h⟩

example : ∃ (p : S → MixedStrategy U) (q : S → MixedStrategy W),
    (G.strategyGame s).IsSaddlePoint (stationary p) (stationary q) ∧
      G.discountedCost s (stationary p) (stationary q) = G.value s := by
  obtain ⟨p, q, h⟩ := G.exists_stationary_saddle
  exact ⟨p, q, h s⟩

end ArbitraryGame

section Bounds

variable {S U W : Type*} [Fintype S] [Fintype U] [Fintype W]
  (G : ZeroSumStochasticGame S U W) (s : S) (σ : Strategy S U W U) (τ : Strategy S U W W)

example (n : ℕ) (v : S → ℝ) :
    ‖G.estimate s σ τ v n - G.discountedCost s σ τ‖ ≤
      G.discount ^ n * (‖G.cost‖ / (1 - G.discount) + ‖v‖) :=
  G.estimate_error s σ τ v n

-- At discount zero even a one-step truncation has no error.
example (h : G.discount = 0) (v : S → ℝ) :
    G.discountedCost s σ τ =
      (G.auxiliary v s).expectedCost (σ 0 (s, Fin.elim0)) (τ 0 (s, Fin.elim0)) := by
  have he := G.estimate_error s σ τ v 1
  rw [h, pow_one, zero_mul, norm_le_zero_iff, sub_eq_zero, G.estimate_one] at he
  exact he.symm

example [Nonempty U] [Nonempty W] (v w : S → ℝ) :
    ‖G.shapley v - G.shapley w‖ ≤ G.discount * ‖v - w‖ :=
  G.norm_shapley_sub_le v w

end Bounds

section AnyNumberOfPlayers

open Convexity

variable {N S : Type*} {A : N → Type*} [Fintype N] [DecidableEq N] [Finite S]
  (G : StochasticGame N S A) (π : StochasticGame.Policy S A) (s : S) (i : N)

example : G.value π s i = (G.stateGame s).expectedPayoff (fun j => π j s) i +
    G.discount * (G.nextState π s).iConvexComb fun y => G.value π y i := by
  rw [G.value_eq, G.expectedPayoff_auxiliary]

-- At discount zero only the current stage counts.
example (h : G.discount = 0) :
    G.value π s i = (G.stateGame s).expectedPayoff (fun j => π j s) i := by
  rw [G.value_eq, G.expectedPayoff_auxiliary, h, zero_mul, add_zero]

-- Strategies that depend on the past also have a path law.
example [∀ i, Finite (A i)] (σ : ∀ i, StochasticGame.Strategy S A i) :
    IsProbabilityMeasure (G.pathMeasure s σ) := inferInstance

-- The path expectation solves the one-step equations.
example [∀ i, Finite (A i)] :
    G.discountedPayoff s (fun j => StochasticGame.stationary (π j)) i =
      (G.auxiliary (fun y k => G.discountedPayoff y (fun j => StochasticGame.stationary (π j)) k)
        s).expectedPayoff (fun j => π j s) i := by
  have h : (fun y k => G.discountedPayoff y (fun j => StochasticGame.stationary (π j)) k) =
      G.value π :=
    funext₂ fun y k => G.discountedPayoff_stationary π y k
  rw [h, G.discountedPayoff_stationary]
  exact G.value_eq π s i

example {R : ℝ} (hR : ∀ s a i, |G.payoff s a i| ≤ R) : |G.value π s i| ≤ R / (1 - G.discount) :=
  G.abs_value_le π hR s i

-- Only the gains at visited states matter for a change of policy.
example (q : S → MixedStrategy (A i)) (h : ∀ y, G.value π y i = (q y).iConvexComb
    (G.actionValue π i y)) : G.value (Function.update π i q) s i = G.value π s i := by
  rw [← sub_eq_zero, G.value_update_sub]
  simp only [← h, sub_self]
  rw [discountedSum_const G.abs_discount_lt_one, zero_div]

-- In a Nash policy, a deviation that remembers the whole past does not pay.
example [∀ i, Finite (A i)] (h : G.IsNashPolicy π) (τ : StochasticGame.Strategy S A i) :
    G.discountedPayoff s (Function.update (fun j => StochasticGame.stationary (π j)) i τ) i ≤
      G.value π s i :=
  StochasticGame.isNashPolicy_iff_forall_strategy.mp h s i τ

-- A small change of the policy changes the difference of two action values only a little.
example [∀ i, Finite (A i)] (a b : A i) :
    Continuous fun π => G.actionValue π i s a - G.actionValue π i s b :=
  (G.continuous_actionValue i s a).sub (G.continuous_actionValue i s b)

-- Some stationary policy is an equilibrium even if deviations can remember the whole past.
example [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] :
    ∃ π : StochasticGame.Policy S A, ∀ s i (τ : StochasticGame.Strategy S A i),
      G.discountedPayoff s (Function.update (fun j => StochasticGame.stationary (π j)) i τ) i ≤
        G.value π s i :=
  G.exists_isNashPolicy.imp fun _ h => StochasticGame.isNashPolicy_iff_forall_strategy.mp h

-- Every player has a deterministic policy that no strategy beats.
example [∀ i, Finite (A i)] : ∃ d : S → A i, ∀ τ : StochasticGame.Strategy S A i,
    G.discountedPayoff s (Function.update (fun j => StochasticGame.stationary (π j)) i τ) i ≤
      G.value (Function.update π i fun s => .single (d s)) s i :=
  let ⟨d, hd⟩ := G.exists_deterministic_bestResponse π i
  ⟨d, hd s⟩

-- If all players have the same payoff, some Nash policy uses no mixing.
example [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] {r : S → (∀ i, A i) → ℝ}
    (h : ∀ s a i, G.payoff s a i = r s a) :
    ∃ d : ∀ i, S → A i, G.IsNashPolicy fun i s => .single (d i s) :=
  (StochasticGame.isMarkovPotential_of_payoff_eq_add (c := fun _ => 0) fun s a i => by
    rw [h, add_zero]).exists_deterministic_nash

-- If each state repeats forever, potentials of the state games are enough.
example {φ : S → (∀ i, A i) → ℝ} (hP : ∀ s a, G.transition s a = .single s)
    (hφ : ∀ s, (G.stateGame s).IsExactPotential (φ s)) : ∃ Φ, G.IsMarkovPotential Φ :=
  ⟨_, StochasticGame.isMarkovPotential_of_isExactPotential_stateGame hP hφ⟩

section Gradient

variable [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)] {μ : StdSimplex ℝ S}

-- Four equally likely first states: a policy that is stationary up to `ε` loses at most
-- `4 * ε / (1 - β)`.
example {ε : ℝ} {π : StochasticGame.Policy S A} (hμ : ∀ y, μ.weights y = 1 / 4)
    (h : G.IsApproxStationary μ ε π) : G.IsApproxNashPolicy (4 * ε / (1 - G.discount)) π := by
  have hD := G.hasMismatchBound_of_le (μ := μ) (m := 1 / 4) (by norm_num) fun y => (hμ y).ge
  rw [one_div_one_div] at hD
  exact h.isApproxNashPolicy hD

-- Stationary policies are Nash policies when every state is a possible first state.
example {π : StochasticGame.Policy S A} (hμ : ∀ y, 0 < μ.weights y)
    (h : ∀ i q, G.linearGain μ π i q ≤ 0) : G.IsNashPolicy π :=
  (StochasticGame.isApproxStationary_zero_iff hμ).mp h

-- A policy without any linearized gain in the unit ball is a Nash policy.
example {π : StochasticGame.Policy S A} (hμ : ∀ y, 1 / 4 ≤ μ.weights y)
    (h : G.IsUnitBallStationary μ 0 π) : G.IsNashPolicy π := by
  have := h.isApproxNashPolicy (G.hasMismatchBound_of_le (by norm_num) hμ)
  rwa [mul_zero, zero_div, StochasticGame.isApproxNashPolicy_zero_iff] at this

-- Every player's policy gradient is the gradient of the potential.
example {Φ : S → StochasticGame.Policy S A → ℝ} (hΦ : G.IsMarkovPotential Φ)
    (q : S → MixedStrategy (A i)) :
    derivWithin (fun t => μ.iConvexComb fun s =>
      Φ s (Function.update π i fun y => mix (π i y) (q y) t)) (Set.Icc 0 1) 0 =
        ∑ s, ∑ a, G.policyGradient μ π i s a * ((q s).weights a - (π i s).weights a) :=
  (hΦ.hasDerivWithinAt μ π i q).derivWithin (uniqueDiffOn_Icc_zero_one 0 (by simp))

-- From a Nash policy, a joint move raises the potential at most quadratically.
example {R : ℝ} {Φ : S → StochasticGame.Policy S A → ℝ} (hΦ : G.IsMarkovPotential Φ)
    (hR : ∀ s a i, |G.payoff s a i| ≤ R) {π : StochasticGame.Policy S A} (h : G.IsNashPolicy π)
    (hμ : ∀ y, 0 < μ.weights y) (π' : StochasticGame.Policy S A) :
    (μ.iConvexComb fun s => Φ s π') - (μ.iConvexComb fun s => Φ s π) ≤
      G.smoothness R / 2 * StochasticGame.sqDist π' π := by
  have h₁ := (abs_le.mp (hΦ.abs_sub_sub_sum_linearGain_le hR μ π π')).2
  have h₂ := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) =>
    (StochasticGame.isApproxStationary_zero_iff hμ).mpr h i (π' i)
  linarith

-- For every positive error, gradient play reaches an approximate Nash policy at some round.
example [Nonempty N] [∀ i, Nonempty (A i)] {R m ε : ℝ} {Φ : S → StochasticGame.Policy S A → ℝ}
    (hΦ : G.IsMarkovPotential Φ) (hR₀ : 0 < R) (hR : ∀ s a i, |G.payoff s a i| ≤ R) (hm : 0 < m)
    (hμ : ∀ y, m ≤ μ.weights y) (hε : 0 < ε) (π₀ : StochasticGame.Policy S A) :
    ∃ t, G.IsApproxNashPolicy ε (G.gradientPlay μ (1 / G.smoothness R) π₀ t) := by
  have hβ : 0 < 1 - G.discount := sub_pos.mpr G.discount_lt_one
  obtain ⟨T, hT⟩ := exists_nat_ge (32 * (1 + G.discount) * Fintype.card N * Fintype.card S *
    (∑ i, (Fintype.card (A i) : ℝ)) * R ^ 2 / ((1 - G.discount) ^ 6 * m ^ 2 * ε ^ 2))
  rw [div_le_iff₀ (by positivity)] at hT
  obtain ⟨t, -, ht⟩ := hΦ.exists_isApproxNashPolicy_gradientPlay_of_le hR₀ hR hm hμ hε.le π₀
    T.succ_pos (hT.trans (mul_le_mul_of_nonneg_right (by simp) (by positivity)))
  exact ⟨t, ht⟩

end Gradient

end AnyNumberOfPlayers

section IncompleteInformation

open Convexity IncompleteInfoGame MathlibExtras

variable {S U W : Type*} [Finite S] [Finite U] [Finite W] [Nonempty U] [Nonempty W]
  [MeasurableSpace U] [MeasurableSpace W] [MeasurableSingletonClass U] [MeasurableSingletonClass W]
  (G : IncompleteInfoGame S U W) (p : StdSimplex ℝ S)

-- The informed player never loses by knowing the state, in games of any length.
example {n : ℕ} (hn : 0 < n) : G.averageGameValue p ≤ G.lowerValue p n :=
  (le_concaveEnvelope (isCompact_range G.continuous_averageGameValue).bddAbove p).trans
    (G.concaveEnvelope_le_lowerValue p hn)

-- For costs between zero and one, the diameter is at most the square root of the number of states.
example [Fintype S] (hG : ∀ s u w, G.cost s u w ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) :
    G.upperValue p n ≤ concaveEnvelope G.averageGameValue p +
      2 * √(Fintype.card S) / √n := by
  refine G.upperValue_le p (Real.sqrt_nonneg _) (fun u w u' w' => ?_) hn
  rw [Real.sq_sqrt (Nat.cast_nonneg _), ← nsmul_one, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
  have h₁ := hG s u w
  have h₂ := hG s u' w'
  nlinarith [h₁.1, h₁.2, h₂.1, h₂.2]

-- Finite games have the same limit for both players.
example : Filter.Tendsto (fun n => G.upperValue p n - G.lowerValue p n) Filter.atTop (nhds 0) := by
  simpa using (G.tendsto_upperValue p).sub (G.tendsto_lowerValue p)

end IncompleteInformation

section Learning

open NoRegret Real

variable {A : Type*} [Fintype A] [Nonempty A] {T : ℕ} (loss : ℕ → A → ℝ)

example (η : ℝ) : hedge η loss 0 = .barycenter := hedge_zero η loss

example (η : ℝ) (a : A) (t : ℕ) :
    (hedge η loss t).weights a * hedgeMass η loss t =
      exp (-η * ∑ s ∈ Finset.range t, loss s a) := by
  rw [hedge_weights]
  exact div_mul_cancel₀ _ (hedgeMass_pos η loss t).ne'

-- A fixed observer can evaluate the empirical law without enumerating its support.
example {X : Type*} (p : ℕ → MixedStrategy X) (hT : 0 < T) (f : X → ℝ) :
    (empirical hT p).iConvexComb f * T = ∑ t ∈ Finset.range T, (p t).iConvexComb f := by
  rw [iConvexComb_empirical, div_mul_cancel₀ _ (by positivity)]

-- Only losses inside this prefix need to be bounded.
example {η : ℝ} (hη : 0 < η) (hl : ∀ t < T, ∀ a, loss t a ∈ Set.Icc (0 : ℝ) 1) (a : A) :
    (∑ t ∈ Finset.range T, (hedge η loss t).iConvexComb (loss t)) -
      (∑ t ∈ Finset.range T, loss t a) ≤ log (Fintype.card A) / η + η * T / 8 :=
  (externalRegret_le_iff _ _).mp (externalRegret_hedge_le hη hl) a

example (hT : 0 < T) (hA : 1 < Fintype.card A)
    (hl : ∀ t < T, ∀ a, loss t a ∈ Set.Icc (0 : ℝ) 1) :
    externalRegret (hedge (√(8 * log (Fintype.card A) / T)) loss) loss T ≤
      √(T * log (Fintype.card A) / 2) :=
  externalRegret_hedge_tuned_le hT hA hl

end Learning

section JointPlay

open NoRegret

variable {N : Type*} [Fintype N] [DecidableEq N] (G : StrategicGame N ℝ)
  [∀ i, Finite (G.strategy i)] {T : ℕ} (hT : 0 < T) (p : ℕ → G.mixedExtension.Profile)

example (i : N) (t : ℕ) :
    (p t i).iConvexComb (G.deviationLoss (p t) i) = -G.expectedPayoff (p t) i :=
  G.iConvexComb_deviationLoss (p t) i

-- A common guarantee does not require the player type to be inhabited.
example (ε : ℝ) (h : ∀ i,
    externalRegret (fun t => p t i) (fun t => G.deviationLoss (p t) i) T / T ≤ ε) :
    G.IsApproxCCE (empirical hT fun t => independentProduct (p t)) ε :=
  (G.isApproxCCE_empirical_iff hT p ε).mpr h

example [Nonempty N] (ε : N → ℝ) (h : ∀ i,
    externalRegret (fun t => p t i) (fun t => G.deviationLoss (p t) i) T / T ≤ ε i)
    (i : N) (a : G.strategy i) :
    let μ := empirical hT fun t => independentProduct (p t)
    (μ.iConvexComb fun s => G.payoff (StrategicGame.deviate s i a) i) ≤
      (μ.iConvexComb fun s => G.payoff s i) + ⨆ j, ε j :=
  G.isApproxCCE_of_externalRegret_le hT p ε h i a

end JointPlay

section PriceOfAnarchy

open NoRegret

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
  [∀ i, Finite (G.strategy i)] {lam mu : ℝ} {T : ℕ} (p : ℕ → G.mixedExtension.Profile)

-- Bounds on the regrets of the players add up.
example (h : G.IsSmooth G.socialCost lam mu) (r : N → ℝ) (hr : ∀ i,
    externalRegret (fun t => p t i) (fun t => G.deviationLoss (p t) i) T ≤ r i) (τ : G.Profile) :
    (1 - mu) * ∑ t ∈ Finset.range T, (independentProduct (p t)).iConvexComb G.socialCost ≤
      T * (lam * G.socialCost τ) + ∑ i, r i :=
  ((h τ).mul_sum_iConvexComb_le (fun _ => le_rfl) p T).trans
    (add_le_add_right (Finset.sum_le_sum fun i _ => hr i) _)

-- The empirical law gives a bound for the average cost through the largest regret.
example [Nonempty N] (h : G.IsSmooth G.socialCost lam mu) (hT : 0 < T) (ε : N → ℝ) (hε : ∀ i,
    externalRegret (fun t => p t i) (fun t => G.deviationLoss (p t) i) T / T ≤ ε i)
    (τ : G.Profile) :
    (1 - mu) * ((∑ t ∈ Finset.range T,
      (independentProduct (p t)).iConvexComb G.socialCost) / T) ≤
        lam * G.socialCost τ + Fintype.card N * ⨆ i, ε i := by
  rw [← iConvexComb_empirical hT]
  exact (h τ).mul_iConvexComb_le_of_isApproxCCE (fun _ => le_rfl)
    (G.isApproxCCE_of_externalRegret_le hT p ε hε)

end PriceOfAnarchy

section EmpiricalSaddles

open NoRegret

variable {U W : Type*} [Finite U] [Finite W] (G : ZeroSumGame U W ℝ)
  (p : ℕ → MixedStrategy U) (q : ℕ → MixedStrategy W) {T : ℕ} (hT : 0 < T)
  {ε₁ ε₂ : ℝ} (hp : externalRegret p (G.rowLoss q) T / T ≤ ε₁)
  (hq : externalRegret q (G.columnLoss p) T / T ≤ ε₂)

example (t : ℕ) :
    (q t).iConvexComb (G.columnLoss p t) = 1 - G.expectedCost (p t) (q t) :=
  G.iConvexComb_columnLoss p q t

-- The opposing action space need not be finite for a one-sided guarantee.
example {Y : Type*} (H : ZeroSumGame U Y ℝ) (y : ℕ → MixedStrategy Y) (x : MixedStrategy U) :
    H.averageCost p y T - externalRegret p (H.rowLoss y) T / T ≤
      H.expectedCost x (empirical hT y) :=
  (H.isLeast_empirical_column p y hT).2 ⟨x, rfl⟩

example {X : Type*} (H : ZeroSumGame X W ℝ) (x : ℕ → MixedStrategy X) (y : MixedStrategy W) :
    H.expectedCost (empirical hT x) y ≤
      H.averageCost x q T + externalRegret q (H.columnLoss x) T / T :=
  (H.isGreatest_empirical_row x q hT).2 ⟨y, rfl⟩

example :
    (⨆ y, G.expectedCost (empirical hT p) y) - (⨅ x, G.expectedCost x (empirical hT q)) =
      externalRegret p (G.rowLoss q) T / T + externalRegret q (G.columnLoss p) T / T :=
  G.mixedSaddleGap_empirical_eq p q hT

include hp hq in
example : G.mixedSaddleGap (empirical hT p) (empirical hT q) ≤ ε₁ + ε₂ :=
  G.mixedSaddleGap_empirical_le p q hT hp hq

include hp hq in
example :
    |G.expectedCost (empirical hT p) (empirical hT q) - (⨅ x, ⨆ y, G.expectedCost x y)| ≤
      ε₁ + ε₂ :=
  (G.empirical_cost_errors_le p q hT hp hq).1

include hT hp hq in
example : |G.averageCost p q T - (⨅ x, ⨆ y, G.expectedCost x y)| ≤ max ε₁ ε₂ :=
  (G.empirical_cost_errors_le p q hT hp hq).2

include hT hp in
example : G.averageCost p q T - ε₁ ≤ ⨅ x, ⨆ y, G.expectedCost x y :=
  (sub_le_sub_left hp _).trans (G.minimax_mem_averageCost_Icc p q hT).1

end EmpiricalSaddles

section DualAveraging

open NoRegret
open scoped RealInnerProductSpace

-- Projected dual averaging with a constant step has the usual regret for unit payoffs.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}
    (hne : K.Nonempty) (hc : IsComplete K) (hv : Convex ℝ K) {v : ℕ → E} (hv₁ : ∀ k, ‖v k‖ ≤ 1)
    {η : ℝ} (hη : 0 < η) {p : E} (hp : p ∈ K) (n : ℕ) :
    ∑ k ∈ Finset.range n, ⟪v k, p - metricProjection hne hc hv (score (fun _ => η) v 0 k)⟫ ≤
      ‖p‖ ^ 2 / (2 * η) + η * n / 2 := by
  have h := sum_inner_le_fenchelCoupling (isMirrorMap_metricProjection hne hc hv)
    (strongConvexOn_half_sq_norm hv) one_pos (fun _ => η) v 0 hp n
  simp only [fenchelCoupling, inner_zero_left, sub_zero, ← Finset.mul_sum] at h
  have hsum : ∑ k ∈ Finset.range n, ‖v k‖ ^ 2 ≤ n := by
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) =>
      pow_le_one₀ (norm_nonneg (v k)) (hv₁ k)
  have hη₂ := mul_le_mul_of_nonneg_left hsum (sq_nonneg η)
  rw [← mul_le_mul_iff_right₀ hη]
  have : η * (‖p‖ ^ 2 / (2 * η) + η * n / 2) = ‖p‖ ^ 2 / 2 + η ^ 2 * n / 2 := by
    field_simp
  rw [this]
  linarith [sq_nonneg ‖(metricProjection hne hc hv 0 : E)‖]

-- Hedge always plays inside the simplex on which entropy regularizes.
example {A : Type*} [Fintype A] [Nonempty A] (η : ℝ) (loss : ℕ → A → ℝ) (t : ℕ) :
    WithLp.toLp 2 (fun a => (hedge η loss t).weights a) ∈ probabilitySimplex A := by
  rw [toLp_hedge_weights]
  exact (isMirrorMap_softmax _).1

end DualAveraging

section Convergence

open Filter Topology

-- Projected steps in the unit ball, from the zero score and for a field of norm at most one.
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} {F : E → E}
    (hne : K.Nonempty) (hc : IsComplete K) (hv : Convex ℝ K) (hK : ∀ x ∈ K, ‖x‖ ≤ 1)
    (hF₁ : ∀ x ∈ K, ‖F x‖ ≤ 1) {μ : ℝ} (hF : StronglyMonotoneOn K F μ) {p : K}
    (hp : SolvesVI K F p) {Y : ℕ → E} {n : ℕ} (h0 : Y 0 = 0)
    (hY : IsDualAveraging F (fun y => metricProjection hne hc hv y) (fun _ => √(1 / n)) Y) :
    μ * ((∑ k ∈ Finset.range n, ‖(metricProjection hne hc hv (Y k) : E) - p‖ ^ 2) / n) ≤
      √(1 / n) := by
  have hpΩ : fenchelCoupling (fun x : E => ‖x‖ ^ 2 / 2)
      (fun y => (metricProjection hne hc hv y : E)) p (Y 0) ≤ 1 / 2 := by
    have := pow_le_one₀ (n := 2) (norm_nonneg _) (hK p p.property)
    simp only [fenchelCoupling, h0, inner_zero_left, sub_zero]
    linarith [sq_nonneg ‖(metricProjection hne hc hv 0 : E)‖]
  simpa using IsDualAveraging.average_sq_norm_sub_le (V := 1) (m := 1) (Ω := 1 / 2)
    (by simpa using hY) (isMirrorMap_metricProjection hne hc hv) (strongConvexOn_half_sq_norm hv)
    one_pos hF hp one_pos hF₁ one_half_pos hpΩ

variable {N : Type*} [Fintype N] [DecidableEq N] {V : N → Type*} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℝ (V i)] [∀ i, CompleteSpace (V i)] {H : ConstrainedGame N V ℝ}

-- Players with their own regularizers approach a set that is stable for unknown weights.
example {h : ∀ i, V i → ℝ} {Q : ∀ i, V i → V i} {S : Set (PiLp 2 V)} {r : N → ℝ} {γ : ℕ → ℝ}
    {Y : ℕ → PiLp 2 V} (hr : ∀ i, 0 < r i)
    (hQ : ∀ i, IsMirrorMap (H.actions i) (h i) (Q i))
    (hh : ∀ i, StrongConvexOn (H.actions i) 1 (h i))
    (hY : ∀ n i, Y (n + 1) i = Y n i +
      γ n • gradient (H.ownPayoff (fun j => Q j (Y n j)) i) (Q i (Y n i)))
    (hK : IsCompact H.feasible) (hF : ContinuousOn (H.weightedGradient r) H.feasible)
    (hS : IsVariationallyStable H.feasible (H.weightedGradient r) S) (hγ : ∀ n, 0 ≤ γ n)
    (hdiv : ¬ Summable γ) (hsq : Summable fun n => γ n ^ 2) :
    Tendsto (fun n => Metric.infDist (WithLp.toLp 2 fun i => Q i (Y n i)) S) atTop (𝓝 0) :=
  ConstrainedGame.tendsto_infDist_of_isVariationallyStable
    (ConstrainedGame.isDualAveraging_iff.mpr hY) hQ hh (fun _ => one_pos) hr hK hF hγ hdiv hsq hS

end Convergence

section FictitiousPlay

open StrategicGame

example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, Finite (G.strategy i)] {Φ : G.Profile → ℝ} {s : ℕ → G.Profile}
    (hΦ : G.IsExactPotential Φ) (hs : G.IsFictitiousPlay s) :
    ∃ t, G.mixedExtension.IsApproxNashEquilibrium (1 / 100) (G.beliefs s t) :=
  (hΦ.eventually_isApproxNashEquilibrium hs (by norm_num)).exists

-- The convergence theorem is not vacuous: a fictitious play exists from every first profile.
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, Finite (G.strategy i)] {Φ : G.Profile → ℝ} (hΦ : G.IsExactPotential Φ) (σ : G.Profile) :
    ∃ s t, s 0 = σ ∧ G.mixedExtension.IsApproxNashEquilibrium (1 / 100) (G.beliefs s t) := by
  obtain ⟨s, h₀, hs⟩ := exists_isFictitiousPlay σ
  obtain ⟨t, ht⟩ := (hΦ.eventually_isApproxNashEquilibrium hs (ε := 1 / 100) (by norm_num)).exists
  exact ⟨s, t, h₀, ht⟩

-- If the payoffs never change, every sequence of profiles is a fictitious play.
example {N : Type*} [Fintype N] [DecidableEq N] {A : N → Type*} (c : N → ℝ)
    (s : ℕ → ∀ i, A i) : (StrategicGame.mk A fun _ i => c i).IsFictitiousPlay s :=
  isFictitiousPlay_iff.mpr fun t i b => by
    simp only [expectedPayoff_eq_expectedValue, expectedValue, Convexity.iConvexComb_const, le_refl]

-- Convergence in beliefs coincides with Cesàro mean convergence (Lemma 1).
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, Finite (G.strategy i)] {s : ℕ → G.Profile} :
    G.ConvergesInBeliefs s ↔ G.ConvergesInBeliefsCesaro s :=
  G.convergesInBeliefs_iff_cesaro

open Filter Topology

-- At the matching-pennies thresholds, the row imbalance is sublinear.
example {u w X Y : ℕ → ℝ} (hu : ∀ t, u t = 0 ∨ u t = 1) (hw : ∀ t, w t = 0 ∨ w t = 1)
    (hx : ∀ t, X (t + 1) = X t + (u (t + 1) - 1 / 2))
    (hy : ∀ t, Y (t + 1) = Y t + (w (t + 1) - 1 / 2))
    (hr₁ : ∀ t, 0 < Y t → u (t + 1) = 1) (hr₀ : ∀ t, Y t < 0 → u (t + 1) = 0)
    (hc₀ : ∀ t, 0 < X t → w (t + 1) = 0) (hc₁ : ∀ t, X t < 0 → w (t + 1) = 1) :
    Tendsto (fun t => X t / ((t : ℝ) + 1)) atTop (𝓝 0) :=
  (TwoPlayerGame.tendsto_zero_interior_twoByTwo (pStar := 1 / 2) (qStar := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu hw hx hy hr₁ hr₀ hc₀ hc₁).1

-- At zero thresholds, a positive empirical frequency forces the opponent's next action.
open Finset in
example {u w : ℕ → ℝ} (hu : ∀ t, u t = 0 ∨ u t = 1) (hw : ∀ t, w t = 0 ∨ w t = 1)
    (hr : ∀ t, 0 < (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1) → u (t + 1) = 1)
    (hc : ∀ t, 0 < (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1) → w (t + 1) = 0) :
    let p := fun t : ℕ => (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1)
    let q := fun t : ℕ => (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1)
    Tendsto (fun t => max ((1 - p t) * q t) (-p t * q t)) atTop (𝓝 0) := by
  have nonneg {a : ℕ → ℝ} (ha : ∀ t, a t = 0 ∨ a t = 1) (t : ℕ) :
      0 ≤ (∑ k ∈ range (t + 1), a k) / ((t : ℝ) + 1) := by
    refine div_nonneg (sum_nonneg fun k _ => ?_) (by positivity)
    rcases ha k with h | h <;> simp [h]
  simpa only [sub_zero] using (TwoPlayerGame.tendsto_gaps_zero_twoByTwo hu hw hr
    (fun t h => ((nonneg hw t).not_gt h).elim) hc (fun t h => ((nonneg hu t).not_gt h).elim)).1

-- Every nondegenerate 2×2 game has the fictitious play property (Miyasawa's theorem).
example (G : TwoPlayerGame (Fin 2) (Fin 2) ℝ) (h : G.IsNondegenerate) :
    G.toStrategicGame.HasFictitiousPlayProperty :=
  h.hasFictitiousPlayProperty

end FictitiousPlay

section Discounted

variable {N : Type*} (G : RepeatedGame N) (σ : G.Profile) (i : N)

-- The Bellman identity still applies after an arbitrary public history.
example {t : ℕ} (h : G.History t) (hb : G.BoundedPayoff i) :
    G.payoffAt G.discount (G.continuation σ h) i =
      (1 - G.discount) * G.stage.payoff (G.action σ h) i +
        G.discount * G.payoffAt G.discount
          (G.continuation σ (Fin.snoc h (G.action σ h))) i := by
  rw [G.payoffAt_eq G.discount_nonneg G.discount_lt_one hb,
    G.outcome_zero, G.action_continuation, Fin.append_elim0, G.continuation_snoc]
  rfl

example {δ ε : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hε : 0 < ε) (hb : G.BoundedPayoff i) :
    ∃ T : ℕ, ∀ x y : ℕ → G.stage.Profile, (∀ n < T, x n = y n) →
      |G.pathPayoff δ x i - G.pathPayoff δ y i| < ε :=
  G.continuousAtInfinity h₀ h₁ hb hε

variable [DecidableEq N] {a p : G.stage.Profile}

-- At a zero discount only the prescribed current action matters.
example (hb : G.BoundedPayoff i) (h : G.IsOptimalAt 0 σ i) {t : ℕ} (k : G.History t)
    (x : G.stage.strategy i) :
    G.stage.payoff (StrategicGame.deviate (G.action σ k) i x) i ≤
      G.stage.payoff (G.action σ k) i := by
  have hdev := (G.isOptimalAt_iff_noOneShotGain le_rfl zero_lt_one hb σ).mp h t k x
  rw [G.payoffAt_eq le_rfl zero_lt_one hb (G.continuation σ k)] at hdev
  simpa [Function.comp_def] using hdev

example [Finite G.stage.Profile] :
    G.IsSubgamePerfect σ ↔ ∀ j, G.NoOneShotGain G.discount σ j :=
  G.isSubgamePerfect_iff_noOneShotGain G.boundedPayoff_of_finite σ

-- Even a departure by several players leads to the same permanent punishment.
example {t : ℕ} (h : G.History t) (j : Fin t) (hx : h j ≠ a) (n : ℕ) :
    G.outcome (G.continuation (G.nashReversion a p) h) n = p := by
  have hbad : ¬ ∀ k, h k = a := fun hc => hx (hc j)
  rw [G.outcome_continuation_nashReversion, ite_eq_right hbad]

-- A player with only one action cannot trigger reversion, even if they prefer it.
example (hb : G.BoundedPayoff i) (hp : G.stage.IsNashEquilibrium p)
    [Subsingleton (G.stage.strategy i)] :
    G.IsOptimalAt G.discount (G.nashReversion a p) i :=
  (G.isOptimalAt_nashReversion_iff_of_ne G.discount_nonneg G.discount_lt_one hb hp).mpr
    fun x hx => (hx (Subsingleton.elim x (a i))).elim

example (hb : ∀ j, G.BoundedPayoff j) (hp : G.stage.IsNashEquilibrium p)
    (hg : ∀ j, G.stage.payoff p j ≤ G.stage.payoff a j)
    (h : ∀ j (x : G.stage.strategy j),
      (1 - G.discount) * G.stage.payoff (StrategicGame.deviate a j x) j +
        G.discount * G.stage.payoff p j ≤ G.stage.payoff a j) :
    G.IsSubgamePerfect (G.nashReversion a p) :=
  (G.isSubgamePerfect_nashReversion_iff hb hp hg).mpr h

-- Player-specific thresholds require no common discount or finite player type.
example (hb : ∀ j, G.BoundedPayoff j) (hp : G.stage.IsNashEquilibrium p)
    (hg : ∀ j, G.stage.payoff p j < G.stage.payoff a j)
    {β d : N → ℝ} (h₀ : ∀ j, 0 ≤ β j) (h₁ : ∀ j, β j < 1)
    (hd : ∀ j, IsLUB (G.deviationPayoffs a j) (d j))
    (h : ∀ j, (d j - G.stage.payoff a j) / (d j - G.stage.payoff p j) ≤ β j) :
    G.IsOptimalAt (β i) (G.nashReversion a p) i :=
  (G.nashReversion_iff_thresholds h₀ h₁ hb hp hg hd).mpr h i

-- The cutoff works inclusively, including when there are no players.
example [Finite N] (S : StrategicGame N ℝ) {a p : S.Profile}
    (hb : ∀ j, ∃ M : ℝ, ∀ b, |S.payoff b j| ≤ M) (hp : S.IsNashEquilibrium p)
    (hg : ∀ j, S.payoff p j < S.payoff a j) :
    ∃ H : RepeatedGame N, H.stage = S ∧ ∃ τ, H.IsSubgamePerfect τ := by
  obtain ⟨δ, hδ, h⟩ := RepeatedGame.friedman S hb hp hg
  exact ⟨⟨S, δ, hδ.1, hδ.2⟩, rfl, _, h δ hδ.1 hδ.2 le_rfl⟩

section PenalCodes

open RepeatedGame

variable (hb : ∀ j, G.BoundedPayoff j) (y : ℕ → G.stage.Profile)
  (q : N → ℕ → G.stage.Profile)

example {W : Type*} (A : G.Automaton W) (w : W) {n : ℕ} (h : G.History n) (k : ℕ) :
    G.outcome (G.continuation (A.profile w) h) k = A.output (A.run (A.state w h) k) := by
  rw [A.continuation_profile, A.outcome_profile]

-- An actual change restarts the corresponding path, regardless of earlier deviations.
example (x : G.stage.strategy i) (hx : x ≠ a i) :
    G.respond a (StrategicGame.deviate a i x) y q = q i :=
  G.respond_deviate a y q hx

include hb

-- On a singleton set of promises, self-generation reduces to repeating a Nash profile.
example (ha : G.stage.IsNashEquilibrium a) : G.stage.payoff a ∈ G.spePayoffs := by
  have hw (j : N) : ∃ M : ℝ, ∀ v ∈ ({G.stage.payoff a} : Set (N → ℝ)), |v j| ≤ M :=
    ⟨|G.stage.payoff a j|, by simp⟩
  refine G.selfGeneration hb hw ?_ (Set.mem_singleton _)
  rintro _ rfl
  refine ⟨a, fun _ => ⟨_, rfl⟩, fun j => ?_, fun j x => ?_⟩
  · dsimp
    ring
  · dsimp
    linarith only [mul_le_mul_of_nonneg_left (ha j x) (sub_nonneg.mpr G.discount_lt_one.le)]

example (hσ : G.IsSubgamePerfect σ) (t : ℕ) :
    G.Decomposable G.spePayoffs (G.tailPayoff (G.outcome σ) t) := by
  obtain ⟨τ, hτ, he⟩ := hσ.tail t
  exact G.decomposable_of_mem_spePayoffs hb
    ⟨τ, hτ, congrArg (G.pathPayoff G.discount) he⟩

example (hσ : G.IsSubgamePerfect σ) : G.stage.pureMinmax i ≤ G.payoffAt G.discount σ i :=
  pureMinmax_le_of_mem_spePayoffs hb ⟨σ, hσ, rfl⟩ i

example (hy : G.Deters y q) (hq : ∀ j, G.Deters (q j) q) :
    G.pathPayoff G.discount y ∈ G.spePayoffs :=
  ⟨_, G.isSubgamePerfect_simpleProfile y q hb hy hq,
    congrArg (G.pathPayoff G.discount) (G.outcome_simpleProfile y q)⟩

example (hp : G.IsOptimalPenalCode q) :
    G.Deters y q ↔ ∃ τ, G.IsSubgamePerfect τ ∧ G.outcome τ = y :=
  (hp.simpleProfile_iff_deters hb y).symm.trans (hp.supports_iff hb y)

-- A one-period punishment is a prefix of weight one minus the discount.
example : G.pathPayoff G.discount (punishmentPath a 1 y) i =
    (1 - G.discount) * G.stage.payoff a i + G.discount * G.pathPayoff G.discount y i := by
  simpa only [pow_one] using pathPayoff_punishmentPath (G := G) a 1 y i (hb i)

omit hb

variable [∀ j, TopologicalSpace (G.stage.strategy j)] [∀ j, CompactSpace (G.stage.strategy j)]
  (hc : Continuous G.stage.payoff)

include hc

-- Compactness does not require existence. A single equilibrium supplies that separately.
example : IsCompact G.spePayoffs := G.isCompact_spePayoffs hc

example (hσ : G.IsSubgamePerfect σ) :
    ∃ p, G.IsOptimalPenalCode p ∧ G.IsSubgamePerfect (G.simpleProfile (G.outcome σ) p) := by
  obtain ⟨p, hp⟩ := exists_isOptimalPenalCode (G := G) hc ⟨_, σ, hσ, rfl⟩
  exact ⟨p, hp, (hp.supports_iff (G.stage.boundedPayoff_of_continuous hc) _).mpr ⟨σ, hσ, rfl⟩⟩

example (h : ∃ τ, G.IsSubgamePerfect τ ∧ G.outcome τ = y) :
    ∃ p, G.IsSubgamePerfect (G.simpleProfile y p) :=
  (exists_simpleProfile_iff (G := G) hc y).mpr h

example [Nonempty G.stage.Profile] :
    ∃ b, G.stage.IsBestResponse b i (b i) ∧ G.stage.payoff b i = G.stage.pureMinmax i :=
  StrategicGame.exists_isPureMinmax (S := G.stage) hc i

end PenalCodes

section PureFolk

open RepeatedGame Filter
open scoped Topology

variable (S : StrategicGame N ℝ) (v : N → ℝ) (hb : ∀ j, ∃ M : ℝ, ∀ b, |S.payoff b j| ≤ M)

-- Exact realization needs no global stage bounds.
example [Finite N] (hd : 0 < G.discount)
    (hn : (Nat.card N + (1 : ℝ)) * (1 - G.discount) ≤ 1) (hv : v ∈ G.stage.feasiblePayoffs) :
    ∃ y, G.pathPayoff G.discount y = v := by
  obtain ⟨y, hy, _⟩ := G.exists_tracking_path hd hn hv
  exact ⟨y, hy⟩

include hb

-- The two-player theorem preserves constant play when the target is pure.
example (hn : Nat.card N = 2) (b : S.Profile) (hv : S.payoff b ∈ S.pureIR) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      let H := S.repeated δ h₀ h₁
      ∃ τ, H.IsSubgamePerfect τ ∧ H.outcome τ = fun _ => b := by
  filter_upwards [eventually_supportsAbove_two hn hb hv] with δ h h₀ h₁ H
  obtain ⟨p, hp⟩ := h h₀ h₁
  exact ⟨_, hp.constant (a := b) le_rfl, H.outcome_simpleProfile _ p⟩

variable [Finite N]

example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      let H := S.repeated δ h₀ h₁
      ∀ z ∈ S.feasiblePayoffs, ∃ y, H.pathPayoff δ y = z ∧ ∀ t j, |H.tailPayoff y t j - z j| < ε :=
  eventually_exists_path S hb hε

example (b : S.Profile) (hne : S.IsNashEquilibrium b)
    (hv : v ∈ S.feasiblePayoffs) (h : ∀ i, S.payoff b i < v i) : S.IsPatientSPEPayoff v :=
  friedman_feasible S hb hne hv h

example (hv : v ∈ S.feasiblePayoffs) (hp : AllowsPlayerSpecificPunishments S.pureIR v) :
    S.IsPatientSPEPayoff v :=
  pureFolk_of_playerSpecific hb hv hp

example (hv : v ∈ S.pureIR) (hne : S.NonEquivalentUtilities) :
    ∃ δ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1), δ₀ ≤ δ →
      v ∈ (S.repeated δ h₀ h₁).spePayoffs :=
  (pureFolk_of_neu hb hne hv).exists_cutoff

-- The textbook's interior assumption on the rational region implies the
-- weaker assumption on the feasible hull. No lower-boundary exclusion.
example (hv : v ∈ S.pureIR) (hi : (interior S.pureIR).Nonempty) : S.IsPatientSPEPayoff v :=
  pureFolk_of_interior hb (hi.mono (interior_mono (Set.sep_subset _ _))) hv

-- The same length works at every sufficiently high discount and for all
-- targets that dominate the diagonal of the reward table.
example (a : N → S.Profile) (w : N → N → ℝ) (hw : ∀ i, w i ∈ S.feasiblePayoffs)
    (hd : ∀ i, ∃ d < w i i, ∀ x, S.payoff (StrategicGame.deviate (a i) i x) i ≤ d)
    (hmin : ∀ i j, w i i ≤ w j i) (hs : ∀ i j, a j = a i ∨ w i i < w j i) :
    ∃ L : ℕ, ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1),
      ∃ r : N → ℕ → S.Profile, (S.repeated δ h₀ h₁).SupportsAbove
        (fun j => punishmentPath (a j) L (r j)) (fun i => w i i) := by
  obtain ⟨L, hL⟩ := exists_fixed_punishment_length hb a w hw hd hmin hs
  refine ⟨L, ?_⟩
  filter_upwards [hL] with δ h h₀ h₁
  exact (h h₀ h₁).imp fun _ hr => hr.2

end PureFolk

end Discounted

section Behavioral

open RepeatedGame StrategicGame Filter Topology

variable {N : Type*} [Fintype N] [DecidableEq N] (G : RepeatedGame N)
  [∀ i, Finite (G.stage.strategy i)]

-- Embedding pure strategies preserves payoffs and allows arbitrary behavioral deviations.
example : G.spePayoffs ⊆ G.behavioralSPEPayoffs := by
  rintro _ ⟨σ, hs, rfl⟩
  exact ⟨G.toBehavioral σ, (G.isBehavioralSPE_toBehavioral_iff σ).mpr hs,
    G.behavioralPayoff_toBehavioral σ⟩

example (σ : G.BehavioralProfile) (h : G.NoBehavioralOneShotGain σ)
    {t : ℕ} (u : G.History t) (i : N) (τ : G.BehavioralStrategy i) :
    G.behavioralPayoff (Function.update (G.behavioralContinuation σ u) i τ) i ≤
      G.behavioralPayoff (G.behavioralContinuation σ u) i :=
  (G.isBehavioralSPE_iff σ).mpr h t u i τ

example (σ : G.BehavioralProfile) (hs : G.IsBehavioralSPE σ) :
    G.NoBehavioralOneShotGain σ :=
  (G.isBehavioralSPE_iff σ).mp hs

example {v : N → ℝ} (hv : v ∈ G.behavioralSPEPayoffs) : G.stage.mixedMinmax ≤ v :=
  G.mixedMinmax_le_of_mem_behavioralSPEPayoffs hv

-- After any history, every supported action has the same continuation return.
example (σ : G.BehavioralProfile) (hs : G.IsBehavioralSPE σ)
    {t : ℕ} (u : G.History t) (i : N) (x : G.stage.strategy i)
    (hx : x ∈ (G.behavioralAction σ u i).weights.support) :
    G.pureReturn (G.behavioralAction σ u)
      (fun a => G.behavioralPayoff (G.behavioralContinuation σ (Fin.snoc u a))) i x =
      G.behavioralPayoff (G.behavioralContinuation σ u) i :=
  ((G.isBehavioralSPE_iff_enforces σ).mp hs t u i x).1 hx

-- Repeating a mixed stage equilibrium needs only one state.
example (α : G.stage.mixedExtension.Profile) (h : G.stage.mixedExtension.IsNashEquilibrium α) :
    G.stage.expectedPayoff α ∈ G.behavioralSPEPayoffs := by
  refine G.behavioralGeneration (fun _ : Unit => G.stage.expectedPayoff α)
    (fun _ => ⟨_, fun _ => le_rfl⟩) ?_ ()
  intro w
  refine ⟨α, fun _ => w, ?_⟩
  intro i x
  rw [G.pureReturn_eq_of_const α _ i x (c := G.stage.expectedPayoff α i) (fun _ _ => rfl)]
  constructor
  · intro hx
    rw [← h.expectedPayoff_eq_of_pos (lt_of_le_of_ne ((α i).weights_nonneg x)
      (Finsupp.mem_support_iff.mp hx).symm)]
    ring
  · intro _
    have hb : G.stage.expectedPayoff (deviate α i (.single x)) i ≤
        G.stage.expectedPayoff α i := h i (.single x)
    linarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr G.discount_lt_one.le)]

variable (S : StrategicGame N ℝ) [∀ i, Finite (S.strategy i)] [∀ i, Nonempty (S.strategy i)]

-- The minimizer can be chosen with its target playing a pure best reply.
example (i : N) : ∃ α : S.mixedExtension.Profile, (∃ x, α i = .single x) ∧
    S.expectedPayoff α i = S.mixedMinmax i ∧
    ∀ x, S.expectedPayoff (deviate α i (.single x)) i ≤ S.mixedMinmax i := by
  obtain ⟨α, h⟩ := S.exists_isMixedMinmax i
  exact ⟨α, h.pure, h.payoff_eq, h.best⟩

example (i j : N) (h : ∀ k, k = i ∨ k = j) (a : S.Profile) :
    S.mixedMinmax i = ⨆ q, ⨅ p, (S.securityGame a i j).expectedCost p q :=
  S.mixedMinmax_eq_maxmin a h

-- A common punishment length certifies credible threats at all patient discounts.
example (b : N → ℝ) (hb : ∀ i, S.mixedMinmax i < b i) (r : N → N → ℝ)
    (hr : ∀ k, r k ∈ interior S.feasiblePayoffs) (he : ∀ k, r k k = b k)
    (hs : ∀ k i, i ≠ k → b i < r k i) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ δ in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ δ) (h₁ : δ < 1) i,
      ∃ z ∈ (S.repeated δ h₀ h₁).behavioralSPEPayoffs,
        z i = (S.repeated δ h₀ h₁).blockPayoff b L i := by
  obtain ⟨L, hL, h⟩ := exists_fixed_mixed_punishment_length hb r hr he hs
  exact ⟨L, hL, h.mono fun _ hδ h₀ h₁ => (hδ h₀ h₁).1⟩

example {v : N → ℝ} (hi : (interior S.feasiblePayoffs).Nonempty) (hv : v ∈ S.mixedIR) :
    S.IsPatientBehavioralSPEPayoff v :=
  mixedFolk_of_interior hi hv

example {v : N → ℝ} (hi : (interior S.mixedIR).Nonempty) (hv : v ∈ S.feasiblePayoffs)
    (hl : ∃ w ∈ S.mixedIR, ∀ i, w i < v i) : S.IsPatientBehavioralSPEPayoff v :=
  mixedFolk hi hv hl

end Behavioral

section PublicMonitoring

open PublicGame Filter Topology

variable {N Y Z Ω W : Type*} [Fintype N] [DecidableEq N]
  (D : PublicGame N Y) [Finite Y] [∀ i, Finite (D.game.stage.strategy i)]

-- Private replies can condition on the past actions of the deviator.
example [Finite Ω] (σ : D.Plan Ω W) (h : σ.NoOneShotGain)
    (w : W) (o : Ω) (i : N) (τ : D.Deviation Ω i) :
    σ.privatePayoff w o i τ ≤ σ.conditional w o i :=
  σ.isPPE_iff.mpr h w o i τ

-- Even outside equilibrium a public best reply exists at every state.
example [Finite Ω] (σ : D.Plan Ω W) (i : N) [Nonempty (D.game.stage.strategy i)] :
    ∃ f : W → Ω → D.game.stage.strategy i, ∀ w o (τ : D.Deviation Ω i),
      σ.privatePayoff w o i τ ≤ σ.privatePayoff w o i (σ.publicReply i f w) :=
  σ.exists_public_bestReply i

example [Finite Ω] (σ : D.Plan Ω W) (h : σ.IsPPE) (w : W) :
    σ.payoff w ∈ D.correlatedPayoffs :=
  D.payoffs_subset_correlatedPayoffs Ω (σ.mem_payoffs h w)

example : D.ppePayoffs ⊆ D.correlatedPayoffs := D.payoffs_subset_correlatedPayoffs Unit

example : D.ppePayoffs = D.B D.ppePayoffs := D.ppePayoffs_eq

example : D.correlatedPayoffs = convexHull ℝ (D.B D.correlatedPayoffs) :=
  D.correlatedPayoffs_eq

example : IsCompact D.correlatedPayoffs ∧ Convex ℝ D.correlatedPayoffs :=
  ⟨D.isCompact_correlatedPayoffs, D.convex_correlatedPayoffs⟩

example : IsCompact D.ppePayoffs := D.isCompact_ppePayoffs

example {v : N → ℝ} (h : ∀ n : ℕ, v ∈ D.B^[n] D.game.stage.feasiblePayoffs) :
    v ∈ D.ppePayoffs := D.iInter_iterate_B.subset (Set.mem_iInter.mpr h)

example {K : Set (N → ℝ)} (hb : ∀ i, ∃ M, ∀ v ∈ K, |v i| ≤ M) (h : K ⊆ D.B K) :
    D.B K ⊆ D.ppePayoffs :=
  D.selfGeneration_B hb h

example {K : Set (N → ℝ)} (hb : ∀ i, ∃ M, ∀ v ∈ K, |v i| ≤ M)
    (h : K ⊆ convexHull ℝ (D.B K)) : K ⊆ D.correlatedPayoffs :=
  h.trans (D.selfGeneration_convexHull hb h)

example {d : ℝ} (hd : D.game.discount < d) (h₁ : d < 1) (hc : Convex ℝ D.ppePayoffs) :
    D.ppePayoffs ⊆ (D.atDiscount d (D.game.discount_nonneg.trans hd.le) h₁).ppePayoffs :=
  D.ppePayoffs_higher_discount hd h₁ hc

example {d : ℝ} (hd : D.game.discount < d) (h₁ : d < 1) :
    D.correlatedPayoffs ⊆ (D.atDiscount d (D.game.discount_nonneg.trans hd.le) h₁).correlatedPayoffs :=
  D.correlatedPayoffs_higher_discount hd h₁

example {K : Set (N → ℝ)} (hk : IsCompact K) (hc : Convex ℝ K) (hl : D.LocallySelfGenerating K) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1), K ⊆ (D.atDiscount d h₀ h₁).ppePayoffs :=
  (D.eventually_selfGeneration hk hc hl).mono fun _ h h₀ h₁ =>
    (h h₀ h₁).1.trans (h h₀ h₁).2

variable (H : RepeatedGame N) [∀ i, Finite (H.stage.strategy i)]

example (σ : H.BehavioralProfile) :
    ((perfect H).ofPublicProfile σ).IsPPE ↔ H.IsBehavioralSPE σ := isPPE_perfect_iff H σ

example : (perfect H).ppePayoffs = H.behavioralSPEPayoffs := ppePayoffs_perfect H

-- The two signal spaces can be unrelated, including in cardinality.
example [Finite Z] {P : Experiment H.stage.Profile Y} {Q : Experiment H.stage.Profile Z}
    (h : Q.IsGarblingOf P) (hc : Convex ℝ (PublicGame.mk H Q).ppePayoffs) :
    (PublicGame.mk H Q).ppePayoffs ⊆ (PublicGame.mk H P).ppePayoffs :=
  ppePayoffs_subset_of_garbling H h hc

example [Finite Z] {P : Experiment H.stage.Profile Y} {Q : Experiment H.stage.Profile Z}
    (h : Q.IsGarblingOf P) :
    (PublicGame.mk H Q).correlatedPayoffs ⊆ (PublicGame.mk H P).correlatedPayoffs :=
  correlatedPayoffs_subset_of_garbling H h

end PublicMonitoring

section PublicFolk

open PublicGame Filter Topology Metric

variable {N Y : Type*} [Fintype N] [DecidableEq N] (D : PublicGame N Y)
  {l v : N → ℝ} {α : D.game.stage.mixedExtension.Profile}

-- At zero discount the forward implication is still available.
example (h : v ∈ D.B {z | l ⬝ᵥ z ≤ l ⬝ᵥ v}) : ((l ⬝ᵥ v : ℝ) : EReal) ≤ D.maxScore l :=
  D.le_maxScore (D.scorable_of_mem_B h)

example (h : v ∈ D.scorable l) {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    v ∈ (D.atDiscount d hd.le hd').B {z | l ⬝ᵥ z ≤ l ⬝ᵥ v} := by
  rwa [PublicGame.mem_B_halfSpace_iff _ hd, atDiscount_scorable]

-- Transfer methods infer the public game from the witness, including after translation.
example {x : Y → N → ℝ} (h : D.EnforcesTransfer α x v) (w : N → ℝ)
    (hx : ∀ y, l ⬝ᵥ (x y + (w - v)) ≤ 0) : l ⬝ᵥ w ≤ l ⬝ᵥ D.game.stage.expectedPayoff α :=
  (h.translate w).score_le hx

-- A minmax target may randomize. Only its opponents need independent deviation rows.
example (p : N → D.game.stage.mixedExtension.Profile)
    (he : ∀ i, D.game.stage.expectedPayoff (p i) i = D.game.stage.mixedMinmax i)
    (hb : ∀ i a, D.game.stage.expectedPayoff (StrategicGame.deviate (p i) i (.single a)) i ≤
      D.game.stage.mixedMinmax i)
    (hr : ∀ i j, j ≠ i → D.IndividualFullRank (p i) j) : D.FullRankAtMinmax :=
  fun i => ⟨p i, (D.game.stage.isPureMinmax_mixedExtension_iff i _).mpr ⟨he i, hb i⟩, hr i⟩

example (h : v ∈ interior D.boundingSet) (hl : l ≠ 0) : ∃ w ∈ D.scorable l, l ⬝ᵥ v < l ⬝ᵥ w :=
  D.exists_higher_score h hl

variable [Finite Y] [∀ i, Finite (D.game.stage.strategy i)]

example {Ω : Type*} [Finite Ω] : D.payoffs Ω ⊆ D.game.stage.weakMixedIR :=
  ((D.payoffs_subset_correlatedPayoffs Ω).trans D.correlatedPayoffs_subset_boundingSet).trans
    D.boundingSet_subset_weakMixedIR

example {v : N → ℝ} (hv : v ∈ D.ppePayoffs) (i : N) : D.game.stage.mixedMinmax i ≤ v i :=
  D.mixedMinmax_le_of_mem_boundingSet (D.ppePayoffs_subset_boundingSet hv) i

example : IsCompact D.boundingSet ∧ Convex ℝ D.boundingSet :=
  ⟨D.isCompact_boundingSet, D.convex_boundingSet⟩

example {c : N → ℝ} {r : ℝ} (hr : 0 < r)
    (hs : euclideanClosedBall c r ⊆ interior D.boundingSet) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
      euclideanClosedBall c r ⊆ (D.atDiscount d h₀ h₁).B (euclideanClosedBall c r) :=
  (D.eventually_selfGeneration (isCompact_euclideanClosedBall _ _) (convex_euclideanClosedBall _ _)
    (D.locallySelfGenerating_ball hr hs)).mono fun _ h h₀ h₁ => (h h₀ h₁).1

-- The threshold can be shared by targets in a disconnected compact set.
example {K : Set (N → ℝ)} (hk : IsCompact K) (hi : K ⊆ interior D.boundingSet) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
      K ⊆ (D.atDiscount d h₀ h₁).correlatedPayoffs := by
  filter_upwards [D.eventually_subset_ppePayoffs hk hi] with d hd h₀ h₁
  exact (hd h₀ h₁).trans ((D.atDiscount d h₀ h₁).ppePayoffs_subset_payoffs (Labels N))

example (hi : (interior D.boundingSet).Nonempty) :
    Tendsto (fun d : Set.Ico (0 : ℝ) 1 =>
      hausdorffDist (D.atDiscount d d.2.1 d.2.2).ppePayoffs D.boundingSet) atTop (𝓝 0) :=
  D.tendsto_hausdorffDist_boundingSet Unit hi

example (hi : (interior D.boundingSet).Nonempty) :
    Tendsto (fun d : Set.Ico (0 : ℝ) 1 =>
      hausdorffDist (D.atDiscount d d.2.1 d.2.2).correlatedPayoffs D.boundingSet) atTop (𝓝 0) :=
  D.tendsto_hausdorffDist_boundingSet (Labels N) hi

-- Rank for one active pair is enough to balance the other coordinates.
example {i j : N} (hr : D.PairwiseFullRank α i j) (hi : l i ≠ 0) (hj : l j ≠ 0)
    (ha : ∀ k, D.IndividualFullRank α k) :
    D.game.stage.expectedPayoff α ∈ D.scorable l := by
  obtain ⟨_, he⟩ := D.exists_enforcesTransfer_of_individualFullRank ha
    (D.game.stage.expectedPayoff α)
  exact (hr.orthogonallyEnforceable hi hj he).mem_scorable

variable [Nontrivial N]

-- A single coordinate threat per player also works with the opposite sign.
example (hr : D.FullRankAtExtremes) (hv : v ∈ D.game.stage.feasiblePayoffs)
    (ht : ∀ i, ∃ β, D.game.stage.expectedPayoff β i ≤ v i ∧
      D.OrthogonallyEnforceable β (Pi.single i 1)) : v ∈ D.boundingSet := by
  apply D.mem_boundingSet_of_threats hr hv
  intro i
  obtain ⟨β, hβ, he⟩ := ht i
  exact ⟨β, hβ, by simpa using he.smul (-1)⟩

-- The target's own deviation laws need no rank assumption.
example (i : N) (hb : D.game.stage.mixedExtension.IsBestResponse α i (α i))
    (hr : ∀ j, j ≠ i → D.IndividualFullRank α j) :
    D.game.stage.expectedPayoff α ∈ D.scorable (Pi.single i (-1)) := by
  apply OrthogonallyEnforceable.mem_scorable
  refine D.orthogonallyEnforceable_single_of_individualFullRank i _ (fun a => ?_) hr
  simpa only [StrategicGame.deviate_eq_self] using hb (.single a)

example (hr : D.FullRankAtExtremes) (hn : D.game.stage.mixedExtension.IsNashEquilibrium α)
    (hv : v ∈ interior {w ∈ D.game.stage.feasiblePayoffs | D.game.stage.expectedPayoff α ≤ w}) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
      v ∈ (D.atDiscount d h₀ h₁).ppePayoffs :=
  D.publicFolk_of_nash hr hn hv

example (hr : D.FullRankAtExtremes) (hm : D.FullRankAtMinmax) :
    D.boundingSet = D.game.stage.weakMixedIR :=
  D.boundingSet_eq_weakMixedIR hr hm

example (hr : D.FullRankAtExtremes) (hm : D.FullRankAtMinmax)
    (hv : v ∈ interior D.game.stage.weakMixedIR) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
      v ∈ (D.atDiscount d h₀ h₁).ppePayoffs :=
  D.publicFolk hr hm hv

example (hr : D.FullRankAtExtremes) (hm : D.FullRankAtMinmax)
    (hi : (interior D.game.stage.weakMixedIR).Nonempty) :
    Tendsto (fun d : Set.Ico (0 : ℝ) 1 =>
      hausdorffDist (D.atDiscount d d.2.1 d.2.2).ppePayoffs D.game.stage.weakMixedIR) atTop (𝓝 0) :=
  D.tendsto_hausdorffDist_weakMixedIR Unit hr hm hi

end PublicFolk

section PrivateMonitoring

open PrivateGame

variable {N : Type*} {Z : N → Type*} {G : PrivateGame N Z} {W : ℕ → N → Type*}
  {A : G.Plan W}

-- Running a local automaton and then restarting it uses only the local prefix.
example (σ : G.Profile) (t : ℕ) (h : ∀ i, G.History i t) (i : N) (n : ℕ) (k : G.History i n) :
    (G.ofHistory σ).profile t h i n k = σ i (t + n) (Fin.append (h i) k) :=
  profile_ofHistory σ t h i n k

example (t : ℕ) (w : ∀ i, W t i) {n : ℕ} (h : Fin n → G.Outcome) :
    G.tails (A.profile t w) h = A.profile (t + n) (A.run t w h) :=
  A.tails_profile t w h

variable [Fintype N] [DecidableEq N] [Finite (∀ i, Z i)] [Finite G.game.stage.Profile]

example {α : G.game.stage.mixedExtension.Profile}
    (h : G.game.stage.mixedExtension.IsNashEquilibrium α) :
    G.game.stage.expectedPayoff α ∈ G.beliefFreePayoffs :=
  G.mem_beliefFreePayoffs_of_nash h

-- A bounded local certificate also gives the payoff after any choice of initial states.
example {V : ∀ t, (∀ i, W t i) → N → ℝ} (he : A.Enforces V) (hb : Plan.Bounded V)
    (t : ℕ) (w : ∀ i, W t i) : V t w ∈ G.beliefFreePayoffs :=
  ⟨_, (he.isBeliefFree hb).profile t w, congrFun (congrFun (he.payoff_eq hb) t) w⟩

example (ha : A.IsBeliefFree) (t : ℕ) (w : ∀ i, W t i) (i : N) (s : W t i) :
    A.payoff t (Function.update w i s) i = A.payoff t w i :=
  ha.payoff_eq _ _ _ fun _ hj => Function.update_of_ne hj _ _

example (ha : A.IsBeliefFree) (t : ℕ) (w : ∀ i, W t i) (i : N) (x : G.game.stage.strategy i) :
    G.game.pureReturn (A.action t w) (G.promise fun o => A.payoff (t + 1) (A.step t w o)) i x ≤
      A.payoff t w i :=
  A.isBeliefFree_iff.mp ha t w i x

variable (two : Nat.card N = 2)

-- Coordinates chosen at different tuples of states can be attained together.
include two in
example (ha : A.IsBeliefFree) (t : ℕ) {v : N → ℝ} (hv : ∀ i, v i ∈ A.menu t i) :
    v ∈ G.beliefFreePayoffs := by
  obtain ⟨w, rfl⟩ := (ha.range_payoff_eq two t).symm.subset hv
  exact ⟨_, ha.profile t w, rfl⟩

example {v : N → ℝ} (h : v ∈ G.beliefFreePayoffs) :
    ∃ (R : G.Regime) (V : ℕ → N → Set ℝ), G.StronglyGenerates two R (V 1) (V 0) ∧
      ∀ i, v i ∈ V 0 i := by
  obtain ⟨R, V, hs, hv⟩ := (G.mem_beliefFreePayoffs_iff two v).mp h
  exact ⟨R 0, V, hs.generates 0, hv⟩

example {R : G.Regime} {V : N → Set ℝ} (h : G.StronglySelfGenerating two R V)
    (hb : ∀ i, ∃ M : ℝ, ∀ v ∈ V i, |v| ≤ M) :
    ∃ (p : ∀ j, Promises two V j → MixedStrategy (G.game.stage.strategy j))
      (s : ∀ j, Promises two V j → G.Observation j → Promises two V j),
      G.StronglySelfGenerating two ((G.stationary p s).regime 0) ((G.stationary p s).menu 0) := by
  obtain ⟨p, s, ha, _⟩ := h.stationary hb
  exact ⟨p, s, stronglySelfGenerating_of_stationary ha two⟩

-- A fixed regime can use convex combinations of next-period promises.
example {R : G.Regime} {V : N → Set ℝ}
    (h : G.StronglyGenerates two R (fun i => convexHull ℝ (V i)) V)
    (hb : ∀ i, ∃ M : ℝ, ∀ v ∈ V i, |v| ≤ M)
    {v : N → ℝ} (hv : ∀ i, v i ∈ convexHull ℝ (V i)) : v ∈ G.beliefFreePayoffs :=
  mem_beliefFreePayoffs_of_convex_generates (R := fun _ => R) (V := fun _ => V)
    (fun i => (hb i).imp fun _ h _ => h) (fun _ => h) hv

variable (H : RepeatedGame N) [Finite H.stage.Profile]
  {P Q : Experiment H.stage.Profile (∀ i, Z i)}

include two

example {Y : N → Type*} {D : Experiment H.stage.Profile (∀ i, Y i)} (j : N)
    (h : ((PrivateGame.mk H D).marginal j).IsGarblingOf ((PrivateGame.mk H P).observationLaw j))
    (R : ∀ i, Set (H.stage.strategy i)) (U : Set ℝ) :
    (PrivateGame.mk H D).strongB two R j U ⊆
      (PrivateGame.mk H P).strongB two R j (convexHull ℝ U) :=
  strongB_subset_of_garbling H two j h R U

example (h : ∀ i, (PrivateGame.mk H Q).marginal i = (PrivateGame.mk H P).marginal i) :
    (PrivateGame.mk H Q).beliefFreePayoffs = (PrivateGame.mk H P).beliefFreePayoffs :=
  beliefFreePayoffs_eq_of_marginal H two h

example {Y : N → Type*} [Finite (∀ i, Y i)] {D : Experiment H.stage.Profile (∀ i, Y i)}
    (h : ∀ i, ((PrivateGame.mk H D).marginal i).IsGarblingOf ((PrivateGame.mk H P).marginal i)) :
    (PrivateGame.mk H D).beliefFreePayoffs ⊆ (PrivateGame.mk H P).beliefFreePayoffs :=
  beliefFreePayoffs_subset_of_garbling H two h

end PrivateMonitoring

section StochasticFolk

open StochasticGame Filter Topology Convexity

variable {N S W T : Type*} {A : N → Type*} [DecidableEq N] [Finite S]
  {G : StochasticGame N S A} {P : Plan S A W}

-- Normalization agrees with the existing stationary value in the stochastic library.
example [Fintype N] [∀ i, Finite (A i)] (a : S → ∀ i, A i) (s : S) (i : N) :
    G.pureValue (purePolicy a) s i =
      (1 - G.discount) * G.value (fun j y => .single (a y j)) s i :=
  (G.pureValue_policy a s i).trans (Plan.value_ofPolicy G a s i)

variable [Finite N] [∀ i, Finite (A i)]

example (h : P.NoOneShotGain G) (w : W) (s : S) (i : N) (τ : Reply S A W i) :
    P.replyValue G i τ w s ≤ P.value G w s i := h.isSPE w s i τ

example (h : P.IsSPE G) : P.NoOneShotGain G := (P.isSPE_iff G).mp h

example (hp : P.Deterministic) (hs : P.IsSPE G) (z : W) (s : S) :
    G.Decomposable (fun y => Set.range fun t => P.value G t y) s (P.value G z s) :=
  P.decomposes hp hs z s fun t _ => Set.mem_range_self t

-- The memory universe is independent of the players, states and actions.
example (hp : P.Deterministic) (hs : P.IsSPE G) (z : W) (s : S) :
    P.value G z s ∈ G.pureSPEPayoffs s :=
  P.mem_pureSPEPayoffs hp hs z s

example {V : S → Set (N → ℝ)} (hb : ∀ i, ∃ B, ∀ s, ∀ v ∈ V s, |v i| ≤ B)
    (h : ∀ s, ∀ v ∈ V s, G.Decomposable V s v) (s : S) :
    V s ⊆ G.pureSPEPayoffs s := G.selfGeneration hb h s

example {s : S} {v : N → ℝ} (hv : v ∈ G.pureSPEPayoffs s) :
    G.Decomposable G.pureSPEPayoffs s v :=
  G.isGreatest_pureSPEPayoffs.1.2 s v hv

example (a : S → ∀ i, A i) (i : N) :
    ∃ g : S → ℝ, ∀ s, Tendsto (fun d => (G.withDiscount d).pureValue (purePolicy a) s i)
      atTop (𝓝 (g s)) := G.exists_tendsto_purePolicy a i

example (C : Clock G.discount) (i : N) (b : ℝ) :
    P.BlockValue G C i (fun w s => C.k * P.value (G.during C) w s i + (1 - C.k) * b)
      (fun _ => b) := P.scaled G C i b

example (D : G.Scheme T W) (t : T) (s : S) (i : N) :
    D.plan.value G (.main t) s i = D.target.value G t s i := D.value_main t s i

example (D : G.Scheme T W) (i : N) (c : ℝ) (s : S) {v : S → ℝ}
    (hp : (G.during D.long).IsSecurityPolicy i v (D.policy i)) (hr : ∀ y, D.prize i y i = c) :
    D.plan.value G (.punish i) s i = D.long.k * v s + (1 - D.long.k) * c :=
  D.value_punish hp hr s

example {l c h : N → ℝ} (hl : ∀ i, l i < c i) (hh : ∀ i, c i < h i)
    (a b : Discount) (M : ℝ) :
    ∀ᶠ δ : Discount in atTop, ∃ B D : Clock δ.val, B.b = b.val ∧ a.val ≤ D.b ∧
      Incentives δ B D M l c h := eventually_clocks a b M hl hh

example {c h : N → ℝ} (hs : G.Separated c h) (hh : ∀ i, c i < h i) :
    ∃ μ : N → S → MixedStrategy (Pure S A), ∀ j s, G.lotteryValue s (μ j s) j = c j := by
  obtain ⟨μ, he, _⟩ := hs.equalize hh
  exact ⟨μ, he⟩

variable [∀ i, Nonempty (A i)]

example (i : N) : ∃ a, G.IsSecurityPolicy i (G.pureMinmax i) a := G.exists_securityPolicy i

example (i : N) (s : S) :
    Tendsto (fun d => (G.withDiscount d).pureMinmax i s) atTop (𝓝 (G.limitingMinmax i s)) :=
  G.tendsto_pureMinmax i s

example {u : N → ℝ} {s : S} (hc : G.Communicating) (hu : G.Feasible s u) :
    u ∈ G.commonFeasible := hc.mem_commonFeasible hu

example {i : N} (hc : G.CommunicatesWithout i) (s t : S) :
    G.limitingMinmax i s = G.limitingMinmax i t := hc.limitingMinmax_eq s t

example [Nonempty N] {u : N → ℝ} {s : S} (hg : G.Irreducible)
    (hu : u ∈ interior {w | G.Feasible s w}) (hir : ∀ i, G.limitingMinmax i s < u i) :
    G.PatientPayoff (fun _ => u) := hg.folk hu hir

example [Nonempty N] {u : N → ℝ} {s : S} (hg : G.Irreducible)
    {F : Set (N → ℝ)} (hf : ∀ v ∈ F, ∃ σ : Discount → Pure S A, ∀ i,
      Tendsto (fun d => (G.withDiscount d).pureValue (σ d) s i) atTop (𝓝 (v i)))
    (hu : u ∈ interior (convexHull ℝ F)) (hir : ∀ i, G.limitingMinmax i s < u i) :
    G.PatientPayoff (fun _ => u) := hg.folk_of_convexHull hf hu hir

variable [Nonempty S] {v : S → N → ℝ} {r : N → S → N → ℝ}

example (p : G.PlayerSpecific v r) (s t : S) (i : N) :
    G.limitingMinmax i s < v t i := p.strictIR s t i

example (p : G.PlayerSpecific v r) (a : Discount → S → ∀ i, A i)
    (h : ∀ s i, Tendsto (fun d => (G.withDiscount d).pureValue (purePolicy (a d)) s i)
      atTop (𝓝 (v s i))) : G.PatientPayoff v := p.stationary_folk a h

example (p : G.PlayerSpecific v r) (h : ∀ s, v s ∈ G.commonFeasible) :
    G.PatientPayoff v := p.folk_of_common h

example {u : N → ℝ} (hu : u ∈ interior G.commonFeasible)
    (h : ∀ i s, G.limitingMinmax i s < u i) : G.PatientPayoff (fun _ => u) :=
  folk_of_interior hu h

-- One equilibrium must cover every initial state, even for an arbitrary small tolerance.
example (hc : G.Communicating) (p : G.PlayerSpecific v r) (h : ∀ s, G.Feasible s (v s))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d : Discount in atTop,
    ∃ u ∈ (G.withDiscount d).spePayoffs, ∀ s i, |u s i - v s i| < ε :=
  hc.folk p h ε hε

example (hc : G.Communicating) (σ : Discount → Pure S A) (τ : N → Pure S A)
    (hv : ∀ s i, Tendsto (fun d => (G.withDiscount d).pureValue (σ d) s i) atTop (𝓝 (v s i)))
    (hr : ∀ j s i, Tendsto (fun d => (G.withDiscount d).pureValue (τ j) s i)
      atTop (𝓝 (r j s i)))
    (hl : ∀ i s t, G.limitingMinmax i s < r i t i)
    (ht : ∀ i s t, r i s i < v t i)
    (ho : ∀ i j, i ≠ j → ∀ s t, r i s i < r j t i) :
    G.PatientPayoff v := hc.pureFolk σ τ hv hr hl ht ho

end StochasticFolk
