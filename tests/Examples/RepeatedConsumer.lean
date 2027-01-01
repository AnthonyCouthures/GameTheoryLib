import GameTheoryLib.Repeated
import GameTheoryLib.Examples.Repeated
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

section CoordinationPlay

open GameTheoryLib.Examples GameTheoryLib.StochasticGame

-- In a game played once, the potential is not affine: the constant zero is too small.
example (μ : Convexity.StdSimplex ℝ Unit) : ¬ ∀ π π',
    ∑ i, (CoordinationPlay.game ⟨0, by simp⟩).linearGain μ π i (π' i) - 0 / 2 * sqDist π' π ≤
      (μ.iConvexComb fun s => (CoordinationPlay.game ⟨0, by simp⟩).value π' s false) -
        μ.iConvexComb fun s => (CoordinationPlay.game ⟨0, by simp⟩).value π s false := fun h => by
  have := CoordinationPlay.one_div_le_of_lower_bound _ h
  norm_num at this

-- Gradient play can stay at a Nash policy that is worse than another policy for both players.
example (b : Set.Ico (0 : ℝ) 1) (μ : Convexity.StdSimplex ℝ Unit) (t : ℕ) :
    (CoordinationPlay.game b).gradientPlay μ 1 CoordinationPlay.uniform t =
      CoordinationPlay.uniform ∧ ∃ π, ∀ s i, (CoordinationPlay.game b).value
        CoordinationPlay.uniform s i < (CoordinationPlay.game b).value π s i :=
  ⟨CoordinationPlay.gradientPlay_uniform b μ one_pos t, _,
    CoordinationPlay.value_uniform_lt b true⟩

end CoordinationPlay

section CournotCollusion

open CournotCollusion

example {N : Type*} [Fintype N] [DecidableEq N] {capacity : N → ℝ} {a b c δ : ℝ}
    (hn : 2 ≤ Fintype.card N) (hb : 0 < b) (hca : c < a)
    (hc : ∀ i, bestOutput a b c (Fintype.card N) ≤ capacity i) (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    (repeated a b c capacity h₀ h₁).IsSubgamePerfect (collusion h₀ h₁ hn hb hca hc) ↔
      (Fintype.card N + 1 : ℝ) ^ 2 / ((Fintype.card N + 1 : ℝ) ^ 2 + 4 * Fintype.card N) ≤ δ :=
  collusion_iff hn hb hca hc h₀ h₁

-- With demand intercept eight and unit slope, capacity three just fits a best deviation.
example :
    let h₀ : (0 : ℝ) ≤ 9 / 17 := by norm_num
    let h₁ : (9 : ℝ) / 17 < 1 := by norm_num
    let cap : Fin 2 → ℝ := fun _ => 3
    let hc : ∀ i, bestOutput 8 1 0 (Fintype.card (Fin 2)) ≤ cap i := by
      intro i
      norm_num [bestOutput, cap]
    (repeated 8 1 0 cap h₀ h₁).IsSubgamePerfect
      (collusion h₀ h₁ (by decide) one_pos (by norm_num) hc) := by
  intro h₀ h₁ cap hc
  exact (duopoly_iff h₀ h₁ one_pos (by norm_num) hc).mpr le_rfl

end CournotCollusion

section CournotLearning

open Filter Set Topology

-- Identical firms with quadratic costs learn the equilibrium quantities.
example {N : Type*} [Fintype N] [DecidableEq N]
    {σ : (Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2) fun _ => 1).toStrategicGame.Profile}
    (hσ : (Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2)
      fun _ => 1).toStrategicGame.IsNashEquilibrium σ)
    {Q : EuclideanSpace ℝ N → EuclideanSpace ℝ N} {γ : ℕ → ℝ} {Y : ℕ → EuclideanSpace ℝ N}
    (hY : IsDualAveraging ((Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2)
      fun _ => 1).weightedGradient fun _ => 1) Q γ Y)
    (hQ : IsMirrorMap (Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2) fun _ => 1).feasible
      (fun x => ‖x‖ ^ 2 / 2) Q)
    (hγ : ∀ n, 0 ≤ γ n) (hdiv : ¬ Summable γ) (hsq : Summable fun n => γ n ^ 2) :
    Tendsto (fun n => Q (Y n)) atTop (𝓝 ((Examples.Cournot.game 1 1 (fun (_ : N) t => t ^ 2)
      fun _ => 1).profileEquiv σ)) :=
  Examples.Cournot.tendsto_dualAveraging one_pos
    (fun _ => (convexOn_pow 2).subset Icc_subset_Ici_self (convex_Icc 0 1))
    (fun _ => contDiff_id.pow 2) (fun _ => zero_le_one) hσ hY hQ
    (strongConvexOn_half_sq_norm fun _ hx _ hy _ _ ha hb hab i =>
      convex_Icc 0 1 (hx i) (hy i) ha hb hab) one_pos hγ hdiv hsq

end CournotLearning

section DiscProjection

open Filter Metric Topology

-- For projections to the unit disc, the played points can converge while the coupling does not.
example {Q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hQ : IsMirrorMap (closedBall 0 1) (fun x => ‖x‖ ^ 2 / 2) Q) :
    ∃ y : ℕ → EuclideanSpace ℝ (Fin 2), Tendsto (fun n => Q (y n)) atTop (𝓝 DiscProjection.limit) ∧
      ¬ Tendsto (fun n => fenchelCoupling (fun x => ‖x‖ ^ 2 / 2) Q DiscProjection.limit (y n))
        atTop (𝓝 0) := by
  obtain ⟨y, hy, h⟩ := DiscProjection.exists_tendsto_one_le_fenchelCoupling hQ
  exact ⟨y, hy, fun h₀ => absurd (ge_of_tendsto' h₀ h) (by norm_num)⟩

end DiscProjection

section FictitiousPlay

open Filter Topology

example : ¬ ∃ t, Examples.FictitiousPlay.play t false = Examples.FictitiousPlay.play t true := by
  rintro ⟨t, h⟩
  have := Examples.FictitiousPlay.payoff_play t false
  simp [h] at this

-- The coordination game's beliefs are eventually an approximate equilibrium.
example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, Examples.Coordination.game.mixedExtension.IsApproxNashEquilibrium ε
      (Examples.Coordination.game.beliefs Examples.FictitiousPlay.play t) :=
  Examples.Coordination.isExactPotential.eventually_isApproxNashEquilibrium
    Examples.FictitiousPlay.isFictitiousPlay hε

-- Two fictitious plays with the same first two rounds can have different limits.
example : (∀ t < 2, Examples.FictitiousPlay.settle t = Examples.FictitiousPlay.play t) ∧
    Tendsto (fun t => (Examples.Coordination.game.beliefs
      Examples.FictitiousPlay.settle t true).weights true) atTop (𝓝 1) ∧
    Tendsto (fun t => (Examples.Coordination.game.beliefs
      Examples.FictitiousPlay.play t true).weights true) atTop (𝓝 (1 / 2)) := by
  refine ⟨fun t ht => funext fun i => ?_, Examples.FictitiousPlay.tendsto_beliefs_settle true,
    Examples.FictitiousPlay.tendsto_beliefs true true⟩
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  all_goals simp [Examples.FictitiousPlay.settle, Examples.FictitiousPlay.play]

end FictitiousPlay

section FictitiousPlayStep

-- The bound (1.6) of Monderer & Shapley (1996) does not hold for all fictitious plays.
example : ¬ ∀ s, Examples.FictitiousPlayStep.game.IsFictitiousPlay s →
    1 / 2 * ∑ j, (Examples.FictitiousPlayStep.game.expectedPayoff
        (StrategicGame.deviate (Examples.FictitiousPlayStep.game.beliefs s 0) j (.single (s 1 j))) j -
      Examples.FictitiousPlayStep.game.expectedPayoff
        (Examples.FictitiousPlayStep.game.beliefs s 0) j) - (1 / 2) ^ 2 ≤
      Examples.FictitiousPlayStep.game.expectedPayoff
          (Examples.FictitiousPlayStep.game.beliefs s 1) 0 -
        Examples.FictitiousPlayStep.game.expectedPayoff
          (Examples.FictitiousPlayStep.game.beliefs s 0) 0 := by
  obtain ⟨s, hs, h⟩ := Examples.FictitiousPlayStep.exists_isFictitiousPlay_rise_lt
  exact fun H => (H s hs).not_gt (h 0)

-- If two of three players mix equally and one never chooses `true`, the common payoff is zero.
example {μ : Examples.FictitiousPlayStep.game.mixedExtension.Profile} (h₀ : (μ 0).weights true = 0)
    (h₁ : (μ 1).weights true = 1 / 2) (h₂ : (μ 2).weights true = 1 / 2) :
    Examples.FictitiousPlayStep.game.expectedPayoff μ 0 = 0 := by
  rw [Examples.FictitiousPlayStep.expectedPayoff_eq, h₀, h₁, h₂]
  norm_num

end FictitiousPlayStep

section FictitiousPlayTransform

-- A single strictly increasing utility map turns a 2×2 game without FPPS into one with FPPS.
example : StrictMono Examples.FictitiousPlayTransform.transform ∧
    Examples.FictitiousPlayTransform.transformed.toStrategicGame.HasFPPS ∧
    ¬ Examples.FictitiousPlayTransform.game.toStrategicGame.HasFPPS :=
  ⟨Examples.FictitiousPlayTransform.strictMono_transform,
    Examples.FictitiousPlayTransform.hasFPPS_transformed,
    Examples.FictitiousPlayTransform.not_hasFPPS_game⟩

end FictitiousPlayTransform

section HiddenState

-- Two equally likely states: the value is one quarter of the cost, or zero if the cost is a gain.
example : (HiddenState.game 1).IsUniformValue
    (.duple 0 1 (s := 1 / 2) (t := 1 / 2) (by norm_num) (by norm_num) (by norm_num)) (1 / 4) := by
  convert HiddenState.isUniformValue_of_nonneg 1 _ zero_le_one using 1
  simp [Convexity.StdSimplex.duple]
  norm_num

example (p : Convexity.StdSimplex ℝ (Fin 2)) : (HiddenState.game (-1)).IsUniformValue p 0 :=
  HiddenState.isUniformValue_zero _ p (by norm_num)

-- If the first state has probability `1 / 4`, the target of the textbook is not approachable.
example (p : Convexity.StdSimplex ℝ (Fin 2)) (hp : p.weights 0 = 1 / 4) :
    ¬ (HiddenState.game 1).costVector.IsApproachable
      (convexHull ℝ {!₂[0, 0], !₂[p.weights 1 / 2, 0], !₂[0, p.weights 0 / 2],
        !₂[p.weights 1 / 2, p.weights 0 / 2]}) := by
  have h₀ := p.weights_nonneg 0
  have h₁ := p.weights_nonneg 1
  refine HiddenState.not_isApproachable_of_subset_below p (by rw [hp]; norm_num) ?_
    (convexHull_nonempty_iff.mpr ⟨_, Set.mem_insert _ _⟩)
    ((Set.toFinite _).isCompact_convexHull ℝ).isClosed (convex_convexHull ℝ _)
  refine convexHull_min ?_ fun x hx y hy a b ha hb hab s => ?_
  · rintro x (rfl | rfl | rfl | rfl) s <;> fin_cases s <;> simp <;> linarith
  · calc a * x s + b * y s ≤ a * _ + b * _ :=
          add_le_add (mul_le_mul_of_nonneg_left (hx s) ha) (mul_le_mul_of_nonneg_left (hy s) hb)
      _ = _ := by rw [← add_mul, hab, one_mul]

end HiddenState

section MinimaxVsNashReversion

open MinimaxVsNashReversion

example : two.IsNashEquilibrium (fun _ => true) :=
  (PotentialPrisonersDilemma.isNashEquilibrium_iff
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (2 : ℝ) < 4) _).mpr rfl

-- A pure minmax of one leaves room beneath the unique Nash payoff of four.
example (p : two.Profile) (hp : two.IsNashEquilibrium p) (i : Bool) :
    two.pureMinmax i < 2 ∧ 2 < two.payoff p i := by
  rw [two_pureMinmax, two_nash_payoff hp]
  norm_num

example : (fun _ => (2 : ℝ)) ∈ two.pureIR := two_target_mem

example : ∃ δ₀ ∈ Set.Ico (0 : ℝ) 1, ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1), δ₀ ≤ δ →
    (fun _ => (2 : ℝ)) ∈ (two.repeated δ h₀ h₁).spePayoffs :=
  two_target_patient.exists_cutoff

example (p : two.Profile) (hp : two.IsNashEquilibrium p) (y : ℕ → two.Profile)
    (hy : (two.repeated (3 / 4) (by norm_num) (by norm_num)).pathPayoff (3 / 4) y false = 2) :
    let H := two.repeated (3 / 4) (by norm_num) (by norm_num)
    ¬H.IsSubgamePerfect (H.simpleProfile y (fun _ _ => p)) :=
  two_no_reversion _ _ (by norm_num) hp y hy

-- In a coordination game, matching pays one or two and mismatching pays zero.
-- A genuine change gives 0 now and 2 thereafter. Charging the same switch to
-- an unchanged action would incorrectly give 1 now and 2 thereafter.
example :
    let H := RepeatedPrisonersDilemma.repeated 0 1 2 0 (δ := 1 / 2) (by norm_num) (by norm_num)
    let y : ℕ → H.stage.Profile := fun _ _ => false
    let p : Bool → ℕ → H.stage.Profile := fun _ _ _ => true
    H.IsSubgamePerfect (H.simpleProfile y p) ∧ ¬H.Deters y p := by
  intro H y p
  let : Finite H.stage.Profile := inferInstanceAs (Finite (Bool → Bool))
  have ht (b : Bool) (t : ℕ) (i : Bool) :
      H.tailPayoff (fun _ _ => b) t i = if b then 2 else 1 := by
    exact (discountedAverage_const H.discount_nonneg H.discount_lt_one
      (H.stage.payoff (fun _ => b) i)).trans (by cases b <;> cases i <;> rfl)
  have hp (i : Bool) : H.pathPayoff H.discount (p i) i = 2 := ht true 0 i
  have hd : H.discount = 1 / 2 := rfl
  constructor
  · apply (H.isSubgamePerfect_simpleProfile_iff y p H.boundedPayoff_of_finite).mpr
    intro j t _ i x hx
    have hzero : H.stage.payoff (StrategicGame.deviate (j.elim y p t) i x) i = 0 := by
      change Bool at x
      cases j <;> cases i <;> cases x <;> first | rfl | exact (hx rfl).elim
    rw [hzero, hp, hd]
    cases j <;> norm_num [Option.elim, y, p, ht]
  · intro h
    specialize h 0 false false
    rw [hp, hd, StrategicGame.deviate_eq_self, show H.stage.payoff (y 0) false = 1 from rfl] at h
    norm_num [y, ht] at h

-- The unanimity example violates the utility hypothesis.
example : ¬three.NonEquivalentUtilities := by
  intro h
  apply h 0 1 (by decide)
  exact ⟨0, 1, zero_lt_one, fun a => by simp⟩

-- Blocking a given player is possible, but someone can always force unanimity.
example (a : three.Profile) : ∃ i x,
    three.pureMinmax i < three.payoff (StrategicGame.deviate a i x) i := by
  obtain ⟨i, x, hx⟩ := three_can_match a
  exact ⟨i, x, by rw [three_pureMinmax, hx]; norm_num⟩

example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) {v : Fin 3 → ℝ}
    (hv : v ∈ (three.repeated δ h₀ h₁).spePayoffs) (i : Fin 3) : 1 / 4 ≤ v i :=
  le_trans (by norm_num) (three_spe_lower_bound h₀ h₁ hv i)

example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    ¬ (three.pureIR ⊆ (three.repeated δ h₀ h₁).spePayoffs) :=
  fun h => (three_counterexample h₀ h₁).2 (h (three_counterexample h₀ h₁).1)

end MinimaxVsNashReversion

section MixedMinimaxPunishment

open MixedMinimaxPunishment

example : game.mixedMinmax false < game.pureMinmax false := by
  rw [row_mixedMinmax, row_pureMinmax]
  norm_num

example : ∃ δ₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ (δ : ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1), δ₀ ≤ δ →
    (fun _ => (3 / 4 : ℝ)) ∈
      (game.repeated δ h₀ h₁).behavioralSPEPayoffs \ (game.repeated δ h₀ h₁).spePayoffs := by
  obtain ⟨d, hd, h⟩ := target_patient.exists_cutoff
  exact ⟨d, hd, fun δ h₀ h₁ hδ => ⟨h δ h₀ h₁ hδ, target_not_pure h₀ h₁⟩⟩

-- A shared private coin makes every reply worse than independent minmax.
example : ∃ μ : MixedStrategy guessing.Profile, ∀ x : guessing.strategy 0,
    (μ.iConvexComb fun a => guessing.payoff (StrategicGame.deviate a 0 x) 0) <
      guessing.mixedMinmax 0 := by
  obtain ⟨μ, h⟩ := shared_guess
  exact ⟨μ, fun x => by rw [h x, guessing_mixedMinmax]; norm_num⟩

end MixedMinimaxPunishment

section NoisyPrisonersDilemma

open NoisyPrisonersDilemma

example :
    (policy informative (δ := 1/2) (by norm_num) (by norm_num) false).payoff false true = 20/11 := by
  rw [policy_payoff]
  norm_num [informative, recovery, value]

-- At this discount either rule can sustain effort. Erasing the output
-- signal destroys the grim equilibrium and strictly reduces the payoff set.
example : (policy informative (δ := 1/2) (by norm_num) (by norm_num) true).IsPPE := by
  rw [forgiving_iff]
  norm_num [informative]

example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) : ¬ (policy blind h₀ h₁ false).IsPPE :=
  (grim_separation h₀ h₁).2

example : (monitored blind (δ := 1/2) (by norm_num) (by norm_num)).correlatedPayoffs ⊂
    (monitored informative (δ := 1/2) (by norm_num) (by norm_num)).correlatedPayoffs :=
  strict_garbling

-- Losing one fifth of good reports moves the cutoff past one half.
example :
    ¬ (policy (thin informative ⟨4/5, by constructor <;> norm_num⟩)
      (δ := 1/2) (by norm_num) (by norm_num) false).IsPPE := by
  rw [(grim_cutoffs (δ := 1/2) (by norm_num) (by norm_num)).2]
  norm_num

example (c : Noise) (t : Set.Icc (0 : ℝ) 1) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    (monitored (thin c t) h₀ h₁).correlatedPayoffs ⊆ (monitored c h₀ h₁).correlatedPayoffs :=
  PublicGame.correlatedPayoffs_subset_of_garbling (stage.repeated _ h₀ h₁) (thin_garbling c t)

open Filter Topology

example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) {v : Bool → ℝ}
    (hv : v ∈ (monitored pooled h₀ h₁).ppePayoffs) : v true + v false < 4 :=
  binary_inefficiency pooled h₀ h₁ (by norm_num [pooled]) (by norm_num [pooled])
    (by norm_num [pooled]) ((monitored pooled h₀ h₁).payoffs_subset_correlatedPayoffs Unit hv)

example (α : stage.mixedExtension.Profile) :
    (inspected (δ := 0) le_rfl zero_lt_one).IndividualFullRank α false :=
  (inspection_pairwise le_rfl zero_lt_one α true false (by decide)).symm.individual

example : (inspected (δ := 0) le_rfl zero_lt_one).boundingSet = stage.weakMixedIR :=
  inspection_boundingSet le_rfl zero_lt_one

-- The anonymous version loses the common target 3/2 even with public lotteries.
example : ∀ᶠ d in 𝓝[<] (1 : ℝ), ∀ (h₀ : 0 ≤ d) (h₁ : d < 1),
    (monitored pooled h₀ h₁).correlatedPayoffs ⊂ (inspected h₀ h₁).correlatedPayoffs := by
  filter_upwards [inspection_patient (t := 3/2) (by norm_num) (by norm_num)] with d h h₀ h₁
  refine ⟨PublicGame.correlatedPayoffs_subset_of_garbling (stage.repeated d h₀ h₁)
    pooled_garbling, fun hs => ?_⟩
  exact pooled_exclusion h₀ h₁ (t := 3/2) (by norm_num)
    (hs ((inspected h₀ h₁).payoffs_subset_correlatedPayoffs Unit (h h₀ h₁)))

end NoisyPrisonersDilemma

section OneMistake

open Convexity GameTheoryLib.Examples GameTheoryLib.StochasticGame

-- With one state, the loss is one, but the bound with `√|S|` is only `1 / √2`.
example (μ : StdSimplex ℝ Unit) :
    (OneMistake.game Unit).IsUnitBallStationary μ (1 / √2) (OneMistake.mistake ()) ∧
      ¬ (OneMistake.game Unit).IsApproxNashPolicy (1 / √2) (OneMistake.mistake ()) := by
  have hμ : μ.weights () = 1 := by simp
  refine ⟨hμ ▸ OneMistake.isUnitBallStationary, fun h => ?_⟩
  rw [OneMistake.isApproxNashPolicy_iff, le_div_iff₀ (by positivity), one_mul] at h
  exact h.not_gt (Real.one_lt_sqrt_two)

-- With two equally likely states, the factor `√(2 * |S|)` does not save the coefficient one.
example {μ : StdSimplex ℝ Bool} (hμ : μ.weights true = 1 / 2) :
    ¬ (OneMistake.game Bool).IsApproxNashPolicy (√(2 * Fintype.card Bool) * 1 *
      (μ.weights true / √2) / (1 - (OneMistake.game Bool).discount)) (OneMistake.mistake true) := by
  refine OneMistake.not_isApproxNashPolicy_corrected ?_
  rw [hμ, Fintype.card_bool, Nat.cast_ofNat]
  nlinarith only [Real.sq_sqrt (zero_le_two (α := ℝ)), Real.sqrt_nonneg 2]

end OneMistake

section OnlineLearning

open NoRegret Set

-- With unit steps the learner loses one payoff unit every two rounds.
example {Q : ℝ → ℝ} (hQ : IsMirrorMap (Icc (-1) 1) (fun x : ℝ => ‖x‖ ^ 2 / 2) Q) (p : ℝ) :
    ∑ k ∈ Finset.range (2 * 10), Examples.OnlineLinear.payoff k *
      (p - Q (score (fun _ => 1) Examples.OnlineLinear.payoff 0 k)) = 10 := by
  simpa using Examples.OnlineLinear.regret_eq hQ zero_le_one le_rfl p 10

-- Equal cumulative losses give equal probabilities.
example (η : ℝ) (t : ℕ) : (hedge η (fun _ (_ : Bool) => (1 : ℝ)) t).weights true = 1 / 2 := by
  rw [Examples.LogisticHedge.hedge_weights_true]
  norm_num

end OnlineLearning

section OpposingStates

open GameTheoryLib.Examples

-- At discount one half, moving to a fair coin costs the player who likes the current state one.
example : (OpposingStates.game ⟨1 / 2, by norm_num⟩).value OpposingStates.stay true true = 4 ∧
    (OpposingStates.game ⟨1 / 2, by norm_num⟩).value (fun _ _ => .barycenter) true true = 3 := by
  rw [OpposingStates.value_stay, OpposingStates.value_of_fair _ (k := true) fun _ => rfl]
  norm_num

-- Every state has a potential and a Nash policy exists, but there is no Markov potential.
example (b : Set.Ico (0 : ℝ) 1) (hb : 0 < b.val) :
    (∀ s, ((OpposingStates.game b).stateGame s).IsExactPotentialGame) ∧
      (∃ π, (OpposingStates.game b).IsNashPolicy π) ∧
        ¬ ∃ Φ, (OpposingStates.game b).IsMarkovPotential Φ :=
  ⟨fun s => ⟨_, OpposingStates.isExactPotential_stateGame b s⟩,
    ⟨_, OpposingStates.isNashPolicy_fair b⟩, OpposingStates.not_exists_isMarkovPotential b hb⟩

-- Mixing is needed: a Nash policy exists, but never a deterministic one.
example (b : Set.Ico (0 : ℝ) 1) (hb : 0 < b.val) :
    (∃ π, (OpposingStates.game b).IsNashPolicy π) ∧
      ¬ ∃ d : Bool → Bool → Bool, (OpposingStates.game b).IsNashPolicy fun i s => .single (d i s) :=
  ⟨(OpposingStates.game b).exists_isNashPolicy,
    fun ⟨d, hd⟩ => OpposingStates.not_isNashPolicy_single b hb d hd⟩

end OpposingStates

section PlanarTargets

open VectorGame

-- The average can approach the target with a sum of at least one half, but not of two thirds.
example : PlanarTargets.game.IsApproachable (PlanarTargets.target (1 / 2)) :=
  PlanarTargets.isApproachable_target_iff.mpr le_rfl

example : ¬ PlanarTargets.game.IsApproachable (PlanarTargets.target (2 / 3)) := by
  rw [PlanarTargets.isApproachable_target_iff]
  norm_num

end PlanarTargets

section PrisonersDilemma

open RepeatedPrisonersDilemma

-- The threshold is inclusive and every lower discount fails.
example {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) (h : δ < 1 / 2) :
    ¬ (repeated 5 3 1 0 h₀ h₁).IsSubgamePerfect (grimTrigger 5 3 1 0 h₀ h₁) := by
  rw [grimTrigger_iff h₀ h₁ (by norm_num) (by norm_num) (by norm_num)]
  norm_num at h ⊢
  exact h

example :
    let h₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
    let h₁ : (1 : ℝ) / 2 < 1 := by norm_num
    (repeated 5 3 1 0 h₀ h₁).IsSubgamePerfect (grimTrigger 5 3 1 0 h₀ h₁) := by
  intro h₀ h₁
  exact (grimTrigger_iff h₀ h₁ (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

end PrisonersDilemma

section PrivatePayoffRange

open PrivatePayoffRange

variable {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)

example (w : Fin 3 → Bool) :
    (monitored h₀ h₁).IsBeliefFree ((copy h₀ h₁).profile 0 w) :=
  (isBeliefFree h₀ h₁).profile 0 w

example (u w : Fin 3 → Bool) :
    ∃ o ∈ ((monitored h₀ h₁).draw ((copy h₀ h₁).action 0 u)).weights.support,
      (copy h₀ h₁).step 0 u o = w :=
  reachable h₀ h₁ 0 u w

example (w : Fin 3 → Bool) : (copy h₀ h₁).payoff 1 w 1 = (copy h₀ h₁).payoff 1 w 2 := by
  rw [payoff, payoff]
  rfl

example : Set.range ((copy h₀ h₁).payoff 1) ≠ {v | ∀ i, v i ∈ (copy h₀ h₁).menu 1 i} :=
  range_ne_product h₀ h₁ 1

end PrivatePayoffRange

section PrivatePrisonersDilemma

open PrivatePrisonersDilemma Filter Topology
open NoisyPrisonersDilemma (informative stage coin_eq)

local notation "pGood" => informative.p
local notation "qGood" => informative.r

-- When only the reporter cooperates the good report has probability 1/10.
example :
    ((monitored pGood qGood (δ := 1/2) (by norm_num) (by norm_num)).marginal false id).iConvexComb
      (fun z => if z then (1 : ℝ) else 0) = 1/10 := by
  rw [marginal, coin_eq]
  norm_num [informative]

example (v : Bool → ℝ) (j : Bool) :
    Nat.card (PrivateGame.Promises two (menu pGood qGood (1/2) v) j) ≤ 5 :=
  card_menu_le _ _ _ _ _

-- Both boundary payoffs at once, with different initial states.
example : (fun i : Bool => if i then (15/8 : ℝ) else 1/8) ∈
    (monitored pGood qGood (δ := 1/2) (by norm_num) (by norm_num)).beliefFreePayoffs := by
  apply mem_beliefFreePayoffs _ _ (by norm_num [informative]) (by norm_num [informative])
  intro i
  cases i <;> norm_num [Set.mem_Icc, low, high, informative]

-- The cutoff is attained even though both reports are noisy.
example (j : Bool) : ∃ S : Set ℝ, S.Nonempty ∧ Bornology.IsBounded S ∧
    S ⊆ (monitored pGood qGood (δ := 5/12) (by norm_num) (by norm_num)).strongB two full j S := by
  rw [exists_menu_iff _ _ (by norm_num [informative])]
  norm_num [informative]

example (j : Bool) (δ : ℝ) (h₀ : 0 ≤ δ) (h : δ < 5/12) :
    ¬ ∃ S : Set ℝ, S.Nonempty ∧ Bornology.IsBounded S ∧ S ⊆
      (monitored pGood qGood h₀ (h.trans (by norm_num))).strongB two full j S := by
  rw [exists_menu_iff _ _ (by norm_num [informative])]
  norm_num [informative]
  linarith

variable {Z : Bool → Type*} [Finite (∀ i, Z i)] (P : Experiment stage.Profile (∀ i, Z i))

-- Only individual accuracy bounds are needed, even at the cutoff.
example (ha : Accurate P (9/10) (1/10)) :
    (fun _ => (1 : ℝ)) ∈
      (PrivateGame.mk (stage.repeated (5/12) (by norm_num) (by norm_num)) P).beliefFreePayoffs := by
  apply mem_of_accurate (p := pGood) (q := qGood) _ _ P (by norm_num [informative]) ha
    (by norm_num [informative])
  intro i
  norm_num [Set.mem_Icc, low, high, informative]

example {v : Bool → ℝ} (hv : ∀ i, v i ∈ Set.Ioo (0 : ℝ) 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Accurate P (1 - ε) ε →
      v ∈ (PrivateGame.mk (stage.repeated (1/2) (by norm_num) (by norm_num)) P).beliefFreePayoffs := by
  filter_upwards [almostPerfect hv (d := 1/2) (by norm_num)] with ε he
  exact he _ _ le_rfl P

end PrivatePrisonersDilemma

section RepeatedMatchingPennies

open MatchingPennies NoRegret Real

example (k : ℕ) :
    externalRegret cycleRow ((game ℝ).rowLoss cycleColumn) (4 * k) = 0 ∧
      externalRegret cycleColumn ((game ℝ).columnLoss cycleRow) (4 * k) = 0 :=
  cycle_regrets k

example {k : ℕ} (h : 0 < 4 * k) :
    (game ℝ).mixedSaddleGap (empirical h cycleRow) (empirical h cycleColumn) <
      (game ℝ).mixedSaddleGap (cycleRow (4 * k - 1)) (cycleColumn (4 * k - 1)) := by
  rw [cycle_empirical_gap, cycle_gap]
  exact zero_lt_one

example : (game ℝ).mixedExtension.IsSaddlePoint
    (empirical (T := 8) (by decide) cycleRow) (empirical (T := 8) (by decide) cycleColumn) :=
  cycle_saddle (k := 2) (by decide)

-- A concrete simultaneous Hedge path. Both signs tie against a fair opponent.
open Convexity in
example (η : ℝ) (t : ℕ) :
    let fair : ℕ → MixedStrategy Bool := fun _ => .barycenter
    hedge η ((game ℝ).rowLoss fair) t = fair t ∧
      hedge η ((game ℝ).columnLoss fair) t = fair t := by
  intro fair
  have tied (loss : ℕ → Bool → ℝ) (h : ∀ s b, loss s b = 1 / 2) :
      hedge η loss t = StdSimplex.barycenter := by
    ext b
    rw [hedge_weights, StdSimplex.weights_barycenter_apply]
    simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_mul_eq_div_div_swap, div_self (Real.exp_pos _).ne', one_div]
  constructor
  · apply tied
    intro s b
    simpa only [ZeroSumGame.rowLoss, fair, ZeroSumGame.expectedCost, iConvexComb_single] using
      expectedCost_uniform_right (.single b)
  · apply tied
    intro s b
    have h := expectedCost_uniform_left (.single b)
    rw [ZeroSumGame.expectedCost_eq_iConvexComb_right, iConvexComb_single] at h
    change 1 - (StdSimplex.barycenter (K := ℝ)).iConvexComb (fun u => (game ℝ).cost u b) = 1 / 2
    rw [h]
    norm_num

example {T : ℕ} (hT : 0 < T) (p q : ℕ → MixedStrategy Bool)
    (hp : ∀ t < T, p t = hedge (√(8 * log 2 / T)) ((game ℝ).rowLoss q) t)
    (hq : ∀ t < T, q t = hedge (√(8 * log 2 / T)) ((game ℝ).columnLoss p) t) :
    (game ℝ).mixedSaddleGap (empirical hT p) (empirical hT q) ≤ √(2 * log 2 / T) :=
  hedge_gap_le hT p q hp hq

end RepeatedMatchingPennies

section StochasticPrisonersDilemma

open StochasticPrisonersDilemma StochasticGame Filter Topology

private noncomputable def halfDiscount : Discount := ⟨1/2, by constructor <;> norm_num⟩

example : game.CommunicatesWithout true := irreducible.communicatesWithout true

-- A slump and a boom have different values at the same discount.
example : (game.withDiscount halfDiscount).pureValue (purePolicy cooperate) false true = 19/8 := by
  rw [cooperation_value]
  norm_num [cooperationValue, halfDiscount]

example : (game.withDiscount halfDiscount).pureValue (purePolicy cooperate) true true = 23/8 := by
  rw [cooperation_value]
  norm_num [cooperationValue, halfDiscount]

example : (game.withDiscount halfDiscount).pureMinmax true false = 1/8 := by
  rw [(security _ _).pureMinmax_eq]
  norm_num [securityValue, halfDiscount]

example : (game.withDiscount halfDiscount).pureValue (purePolicy (reward true)) false true = -1/3 := by
  rw [reward_value]
  norm_num [rewardValue, halfDiscount]

example (s i : Bool) : game.limitingMinmax i s = 1/4 := limiting_minmax i s

example (s : Bool) :
    Tendsto (fun d => (game.withDiscount d).pureValue (purePolicy (reward true)) s false)
      atTop (𝓝 3) := reward_limit true s false

-- The policy itself is vulnerable at every discount, yet its payoff is sustainable.
example (d : Discount) : ¬ (Plan.ofPolicy cooperate).IsSPE (game.withDiscount d) := by
  intro h
  have he := ((Plan.ofPolicy cooperate).isSPE_iff _).mp h () false true true
  have hv (u : Unit) (y : Bool) :
      (Plan.ofPolicy cooperate).value (game.withDiscount d) u y true = cooperationValue d y :=
    ((game.withDiscount d).pureValue_policy cooperate y true).symm.trans (cooperation_value d y true)
  simp only [hv] at he
  simp only [Plan.eval, Plan.ofPolicy, Convexity.iConvexComb_single] at he
  exact (deviation_gain d false true).not_ge he

example : ∀ᶠ d : Discount in atTop,
    (fun s _ => cooperationValue d s) ∈ (game.withDiscount d).spePayoffs :=
  eventually_cooperation

example : game.PatientPayoff (fun _ _ => 11/4) := folk

end StochasticPrisonersDilemma

section TruncatedTarget

open TruncatedTarget VectorGame

-- The part of a closed B-set in a ball that contains the payoffs need not be a B-set.
example : ∃ S : Set (EuclideanSpace ℝ (Fin 2)), IsClosed S ∧ game.IsBSet S ∧
    (∀ u w, game.payoff u w ∈ Metric.closedBall 0 4) ∧
      ¬ game.IsBSet (S ∩ Metric.closedBall 0 4) :=
  ⟨target, (((Set.finite_singleton _).insert _).insert _).isClosed, isBSet_target,
    fun u w => mem_closedBall_zero_iff.mpr (norm_payoff_le u w), not_isBSet_inter_closedBall⟩

-- An approachable set need not be a B-set.
example : ∃ S : Set (EuclideanSpace ℝ (Fin 2)), game.IsApproachable S ∧ ¬ game.IsBSet S :=
  ⟨_, isApproachable_inter_closedBall, not_isBSet_inter_closedBall⟩

end TruncatedTarget

section TwoState

open GameTheoryLib.Examples GameTheoryLib.ZeroSumStochasticGame

variable (τ : Strategy Bool (Option Bool) Bool Bool)

-- At the threshold the two policies tie, including against behavioral deviations.
example : (TwoState.game ⟨1 / 2, by norm_num⟩).discountedCost false
    (stationary fun _ => TwoState.greedy) τ =
    (TwoState.game ⟨1 / 2, by norm_num⟩).discountedCost false
      (stationary fun _ => .single none) τ := by
  rw [TwoState.greedy_cost, TwoState.exit_cost]
  norm_num [TwoState.playCost]

-- At discount 3/4 the value is one while greedy play costs two.
example : (TwoState.game ⟨3 / 4, by norm_num⟩).value false = 1 ∧
    (TwoState.game ⟨3 / 4, by norm_num⟩).discountedCost false
      (stationary fun _ => TwoState.greedy) τ = 2 := by
  rw [TwoState.value_eq, TwoState.greedy_cost]
  norm_num [TwoState.playCost]

example (b : Set.Ico (0 : ℝ) 1) (hb : 1 / 2 < b.val)
    (σ : Strategy Bool (Option Bool) Bool (Option Bool))
    (h : ∀ τ, (TwoState.game b).discountedCost false σ τ ≤ (TwoState.game b).value false) :
    σ 0 (false, Fin.elim0) = .single none :=
  TwoState.optimal_first_move b hb σ h

end TwoState
