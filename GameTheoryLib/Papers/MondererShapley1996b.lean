module

public import GameTheoryLib.Examples.Repeated.FictitiousPlay
public import GameTheoryLib.Examples.Repeated.FictitiousPlayTransform
public import GameTheoryLib.Repeated.Learning.FictitiousPlay.Cesaro
public import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Miyasawa

import GameTheoryLib.Repeated.Learning.FictitiousPlay.Potential

/-!
# Fictitious Play Property for Games with Identical Interests

One theorem per numbered or named result in Monderer and Shapley,
*Fictitious Play Property for Games with Identical Interests*,
Journal of Economic Theory 68(1) (1996), 258–265.

The names follow the journal numbering across §1 (Lemma 1 and Theorem A,
together with the identical-interests corollary on p. 263) and §2
(Remarks 1–3). See `plans/MS96b-errata.md` for the source checks, including
the three-player counterexample to eq. (1.6), the missing tie-breaking rule
in Remark 2, and the counterexample to FPPS invariance under increasing
utility transformations in Remark 3.
-/

namespace GameTheoryLib.Papers.MondererShapley1996b

public section

open Filter StrategicGame Topology TwoPlayerGame
open Examples.Coordination Examples.FictitiousPlay Examples.FictitiousPlayTransform

/-! ### §1 · Fictitious play -/

/-- In any finite strategic game, a fictitious play process converges in
beliefs to equilibrium if and only if it converges to equilibrium in the
Cesàro mean.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with
Identical Interests* (1996), Lemma 1. -/
theorem lemma1 {N : Type*} [Fintype N] [DecidableEq N]
    (G : StrategicGame N ℝ) [∀ i, Finite (G.strategy i)] (s : ℕ → G.Profile) :
    G.ConvergesInBeliefs s ↔ G.ConvergesInBeliefsCesaro s :=
  G.convergesInBeliefs_iff_cesaro

/-- Every finite game with identical payoff functions—and more generally
every finite game with identical interests (mixed best-response equivalent
to an identical-payoff game)—has the fictitious play property. The
intermediate bound (1.6) uses too small a constant for three players,
without affecting the theorem.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with
Identical Interests* (1996), Theorem A. -/
theorem theoremA {N : Type*} [Fintype N] [DecidableEq N]
    (G : StrategicGame N ℝ) [∀ i, Finite (G.strategy i)] :
    ((∃ u : G.Profile → ℝ, ∀ σ i, G.payoff σ i = u σ) → G.HasFictitiousPlayProperty) ∧
    (G.HasIdenticalInterests → G.HasFictitiousPlayProperty) :=
  ⟨fun ⟨u, hu⟩ s hs ε hε =>
      IsExactPotential.eventually_isApproxNashEquilibrium (Φ := u)
        (fun σ i a => by simp [hu]) hs hε,
    HasIdenticalInterests.hasFictitiousPlayProperty⟩

/-! ### §2 · Remarks -/

/-- Every 2×2 game with nonzero diagonal payoff differences (the diagonal
property) is best-response equivalent in mixed strategies either to an
identical-payoff game or to a zero-sum game with the same property, and
therefore has the fictitious play property (Miyasawa's theorem).

Reference: Monderer & Shapley, *Fictitious Play Property for Games with
Identical Interests* (1996), Remark 1. -/
theorem remark1 (G : TwoPlayerGame (Fin 2) (Fin 2) ℝ) (h : G.IsNondegenerate) :
    (G.toStrategicGame.HasIdenticalInterests ∨
      ∃ Z : ZeroSumGame (Fin 2) (Fin 2) ℝ,
        Z.toTwoPlayerGame.IsNondegenerate ∧
        G.toStrategicGame.IsMixedBestResponseEquiv Z.toStrategicGame.payoff) ∧
    G.toStrategicGame.HasFictitiousPlayProperty :=
  ⟨h.identicalInterests_or_zeroSum, h.hasFictitiousPlayProperty⟩

/-- In the 2×2 pure-coordination game starting from differing actions,
every fictitious play obeying Footnote 6's tie-breaking rule converges in
beliefs to the mixed equilibrium `(1/2, 1/2)`. Without a
tie-breaking rule, another fictitious play with the same first two rounds
converges to a pure equilibrium instead.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with
Identical Interests* (1996), Remark 2. -/
theorem remark2 :
    (∀ s : ℕ → Examples.Coordination.game.Profile,
      Examples.Coordination.game.IsFictitiousPlay s →
      Examples.Coordination.game.StaysOnBestResponse s →
      s 0 true ≠ s 0 false →
      ∀ i b, Tendsto (fun t => (Examples.Coordination.game.beliefs s t i).weights b)
        atTop (𝓝 (1 / 2))) ∧
    (settle 0 = stayPlay true 0 ∧ settle 1 = stayPlay true 1 ∧
      settle 0 true ≠ settle 0 false ∧
      Examples.Coordination.game.IsFictitiousPlay settle ∧
      ∀ i, Tendsto (fun t => (Examples.Coordination.game.beliefs settle t i).weights true)
        atTop (𝓝 1)) :=
  ⟨fun _ hs hstay hne => tendsto_beliefs_of_staysOnBestResponse hs hstay hne,
    funext fun i => by cases i <;> rfl,
    funext fun i => by cases i <;> rfl,
    by decide,
    isFictitiousPlay_settle, tendsto_beliefs_settle⟩

/-- The 2×2 coordination game lacks the FPPS, and in any finite two-player
identical-payoff game under Footnote 6's rule the improvement principle
forces eventual constancy when players never switch simultaneously.
Contrary to Remark 3, FPPS is not invariant under strictly increasing
utility transformations: a single strictly increasing map turns a 2×2 game
without FPPS into one with FPPS.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with
Identical Interests* (1996), Remark 3. -/
theorem remark3 :
    (¬ Examples.Coordination.game.HasFPPS) ∧
    (∀ {A B : Type} [Finite A] [Finite B] (G : TwoPlayerGame A B ℝ)
      {s : ℕ → G.toStrategicGame.Profile},
      G.payoff₁ = G.payoff₂ →
      G.toStrategicGame.IsFictitiousPlay s →
      G.toStrategicGame.StaysOnBestResponse s →
      (∀ t, s (t + 1) .row = s t .row ∨ s (t + 1) .col = s t .col) →
      ∃ σ, G.toStrategicGame.IsNashEquilibrium σ ∧ ∀ᶠ t in atTop, s t = σ) ∧
    (StrictMono transform ∧
      (∀ a b,
        transformed.payoff₁ a b =
          transform (Examples.FictitiousPlayTransform.game.payoff₁ a b) ∧
        transformed.payoff₂ a b =
          transform (Examples.FictitiousPlayTransform.game.payoff₂ a b)) ∧
      transformed.toStrategicGame.HasFPPS ∧
      ¬ Examples.FictitiousPlayTransform.game.toStrategicGame.HasFPPS) :=
  ⟨not_hasFPPS,
    fun G => G.eventually_const_of_no_simultaneous_switch,
    strictMono_transform,
    fun _ _ => ⟨rfl, rfl⟩,
    hasFPPS_transformed, not_hasFPPS_game⟩

end

end GameTheoryLib.Papers.MondererShapley1996b
