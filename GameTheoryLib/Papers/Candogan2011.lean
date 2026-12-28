module

public import GameTheoryLib.Examples.NormalForm.CMOP11
public import GameTheoryLib.NormalForm.Decomposition.GenericRank
public import GameTheoryLib.NormalForm.Decomposition.NearPotential

/-!
# Flows and Decompositions of Games

One theorem per numbered result or example in Candogan, Menache, Ozdaglar
and Parrilo, *Flows and Decompositions of Games: Harmonic and Potential
Games*, Mathematics of Operations Research 36 (2011), 474–503.
The names use journal numbering, including the lemmas inside proofs.
The final namespace separates footnote 7 and arXiv:1005.2405v2 §5.3.

`potentialSubspace` and `harmonicSubspace` include nonstrategic games.
Their normalized parts are the paper's P and H. We use incoming divergence
for the gradient adjoint and count each triangle once. Generic means outside
a Haar-null set. See `plans/CMOP11-errata.md` for the edition checks.
-/

namespace GameTheoryLib.Papers.Candogan2011

public section

open PayoffSpace TwoPlayerGame MathlibExtras Convexity MeasureTheory Module
open Examples.CMOP11
open scoped RealInnerProductSpace

/-! ### Examples and flows -/

/-- The road-sharing cube splits into a gradient and a six-edge circulation.
The three entries at each vertex correspond to s, d₁ and d₂.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Example 1.1. -/
theorem example1_1 (p : Fin 3 → Bool) :
    let x : ℝ := if p 0 = p 1 then 1 else -1
    let y : ℝ := if p 0 = p 2 then 1 else -1
    let z : ℝ := if p 1 = p 2 then 1 else -1
    (roadGains roadSharing p, roadGains (potentialComponent Roads roadSharing) p,
        roadGains (harmonicComponent Roads roadSharing) p) =
      (![2 * (x + y), z, -z], ![x + y, x, y], ![x + y, z - x, -z - y]) :=
  roadSharing_flows p

/-- A uniform payoff error δ increases the equilibrium tolerance by at most
2δ in either direction.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma 2.1. -/
theorem lemma2_1 {N : Type*} {A : N → Type*} [DecidableEq N]
    (u v : PayoffSpace A ℝ) {δ : ℝ} (hd : ∀ p i, |v p i - u p i| ≤ δ)
    (ε : ℝ) (p : ∀ i, A i) :
    ((StrategicGame.ofPayoff A u).IsApproxNashEquilibrium ε p →
      (StrategicGame.ofPayoff A v).IsApproxNashEquilibrium (2 * δ + ε) p) ∧
    ((StrategicGame.ofPayoff A v).IsApproxNashEquilibrium ε p →
      (StrategicGame.ofPayoff A u).IsApproxNashEquilibrium (2 * δ + ε) p) := by
  rw [two_mul, ← two_nsmul]
  exact ⟨fun h => h.perturb hd,
    fun h => h.perturb fun q i => (abs_sub_comm _ _).le.trans (hd q i)⟩

/-- Battle of the Sexes has four improving edges and two diagonal pure
equilibria. Figure 2 uses the modified payoffs in preprint Table 1(b).
The square is the Cartesian product of the action graphs.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Example 2.1. -/
theorem example2_1 :
    let X := payoffDiff BinaryActions battle.toPayoffSpace
    (X (battle.profile 0 1) .col (0 : Fin 2), X (battle.profile 1 0) .row (0 : Fin 2),
      X (battle.profile 0 1) .row (1 : Fin 2), X (battle.profile 1 0) .col (1 : Fin 2)) =
      (2, 3, 2, 3) ∧
    ∀ a b, battle.toStrategicGame.IsNashEquilibrium (battle.profile a b) ↔ a = b :=
  ⟨battle_flows, battle_nash_iff⟩

open GraphFlow in
/-- Helmholtz decomposition on a finite simple graph. Harmonic flows have
zero curl and zero divergence. A curl-free nongradient can still have a
gradient component. Weighting ordered triangles by 1/6 preserves the split.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 3.1. -/
theorem theorem3_1 {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsOrthogonalDecomposition (grad G).range (GraphFlow.laplacian₁ G).ker
      (GraphFlow.curl G).adjoint.range ∧
    (GraphFlow.laplacian₁ G).ker = (GraphFlow.curl G).ker ⊓ (grad G).adjoint.ker :=
  ⟨GraphFlow.helmholtz G, GraphFlow.ker_laplacian₁ G⟩

section Games

variable {N : Type*} (A : N → Type*) [DecidableEq N] [Fintype N] [∀ i, Fintype (A i)]

/-! ### Operators and canonical decomposition -/

/-- Each player Laplacian is the action count times the centering projection.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma 4.1. -/
theorem lemma4_1 (i : N) :
    playerLaplacian A i = (Fintype.card (A i) : ℝ) • playerProjection A i :=
  playerLaplacian_eq_smul_projection A i

/-- The gradient, projection and Laplacian for a player have the same kernel.
Its basis consists of the indicators of fixed opponents' profiles.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma 4.2. -/
theorem lemma4_2 (i : N) [Nonempty (A i)] [DecidableEq (OpponentProfile A i)] :
    ((playerProjection A i).ker, (playerLaplacian A i).ker) =
      ((playerDiff A i).ker, (playerDiff A i).ker) ∧
    ∀ (q : OpponentProfile A i) (a : ∀ j, A j), (playerKernelBasis A i q).val a =
      if (fun j : {j // j ≠ i} => a j.val) = q then 1 else 0 :=
  ⟨Prod.ext (ker_playerProjection A i) (ker_playerLaplacian A i), playerKernelBasis_apply A i⟩

/-- The zero eigenspace of the game Laplacian is the line of constants
when every player has an action.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma 4.3. -/
theorem lemma4_3 [∀ i, Nonempty (A i)] :
    (laplacian₀ A).ker = Submodule.span ℝ {WithLp.toLp 2 (fun _ : ∀ i, A i => (1 : ℝ))} ∧
      finrank ℝ (laplacian₀ A).ker = 1 :=
  ⟨ker_laplacian₀_eq_span A, finrank_ker_laplacian₀ A⟩

/-- The five pseudoinverse identities. Part (i) divides by the action count,
as stated, correcting the reciprocal lost in Appendix A. Parts (iii) and
(iv) use the ordinary product of player functions from §4.1.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma 4.4. -/
theorem lemma4_4 :
    (∀ i, pinv (playerDiff A i) = (Fintype.card (A i) : ℝ)⁻¹ • (playerDiff A i).adjoint) ∧
    (∀ i, pinv (coboundary A) ∘ₗ playerDiff A i = pinv (laplacian₀ A) ∘ₗ playerLaplacian A i) ∧
    (∀ X i, pinv (unweightedPayoffDiff A) X i = pinv (playerDiff A i) X) ∧
    (∀ v i, pinv (unweightedPayoffDiff A) (unweightedPayoffDiff A v) i =
      playerProjection A i (v i)) ∧
    (∀ φ, payoffDiff A (pinv (payoffDiff A) (coboundary A φ)) = coboundary A φ) :=
  ⟨pinv_playerDiff A, pinv_coboundary_comp_playerDiff A,
    fun X i => by rw [pinv_unweightedPayoffDiff]; exact playerPayoff_pinv_payoffDiff A i X,
    pinv_unweightedPayoffDiff_apply A, payoffDiff_pinv_coboundary A⟩

/-- Normalization means zero own-action sums, equivalently a fixed point of
the block projection (each player projection fixes its block), or membership
in the orthogonal complement of the nonstrategic space.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma 4.5. -/
theorem lemma4_5 (u : PayoffSpace A ℝ) :
    (u ∈ (nonStrategicSubspace A)ᗮ ↔
      ∀ p i, ∑ b : A i, u (Function.update p i b) i = 0) ∧
    (u ∈ (nonStrategicSubspace A)ᗮ ↔
      ∀ i, playerProjection A i (playerPayoff A i u) = playerPayoff A i u) :=
  ⟨mem_orthogonal_nonStrategicSubspace_iff A,
    mem_orthogonal_nonStrategicSubspace_iff_playerProjection A⟩

/-- The unique normalized representative with the same flow is obtained
by projecting each player's payoff.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma 4.6. -/
theorem lemma4_6 (u : PayoffSpace A ℝ) :
    (∃! v, payoffDiff A v = payoffDiff A u ∧ v ∈ (nonStrategicSubspace A)ᗮ) ∧
    ∀ v, payoffDiff A v = payoffDiff A u → v ∈ (nonStrategicSubspace A)ᗮ →
      ∀ i, playerPayoff A i v = playerProjection A i (playerPayoff A i u) := by
  refine ⟨existsUnique_normalized_of_payoffDiff A u, fun v h hv i => ?_⟩
  change v ∈ (payoffDiff A).kerᗮ at hv
  rw [← playerPayoff_pinv_payoffDiff_apply_payoffDiff, ← h, pinv_apply_apply,
    Submodule.starProjection_eq_self_iff.mpr hv]

/-- Every game splits uniquely into potential, harmonic and nonstrategic
components, given by the three pseudoinverse formulas.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 4.1. -/
theorem theorem4_1 :
    DirectSum.IsInternal (hodgeSubspace A) ∧ ∀ u,
      let D := payoffDiff A
      let g := coboundary A (pinv (coboundary A) (D u))
      (potentialComponent A u, harmonicComponent A u, nonStrategicComponent A u) =
        (pinv D g, pinv D (D u - g), u - pinv D (D u)) :=
  ⟨isInternal_hodgeSubspace A, fun u => Prod.ext (potentialComponent_eq_pinv A u)
    (Prod.ext (harmonicComponent_eq_pinv A u) (nonStrategicComponent_eq_sub_pinv A u))⟩

/-- Dimensions of the normalized potential, normalized harmonic and
nonstrategic summands, with positive action counts and at least one player.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Proposition 4.1. -/
theorem proposition4_1 [Nonempty N] [∀ i, Nonempty (A i)] :
    let e := ∏ i, Fintype.card (A i)
    let n := ∑ i, ∏ j ∈ Finset.univ.erase i, Fintype.card (A j)
    (finrank ℝ (normalizedPotentialSubspace A), finrank ℝ (normalizedHarmonicSubspace A),
      finrank ℝ (nonStrategicSubspace A)) = (e - 1, (Fintype.card N - 1) * e + 1 - n, n) :=
  Prod.ext (finrank_normalizedPotentialSubspace A)
    (Prod.ext (finrank_normalizedHarmonicSubspace A) (finrank_nonStrategicSubspace A))

/-- Table 2 splits generalized rock-paper-scissors into three games.
Only the sum of the three stakes enters the harmonic component.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Example 4.1. -/
theorem example4_1 (x y z : ℝ) :
    let u := (generalizedRPS x y z).toPayoffSpace
    (nonStrategicComponent Actions u, potentialComponent Actions u, harmonicComponent Actions u) =
      ((rpsNonStrategic x y z).toPayoffSpace, (rpsPotential x y z).toPayoffSpace,
        (rpsHarmonic x y z).toPayoffSpace) :=
  Prod.ext (generalizedRPS_nonStrategicComponent x y z)
    (Prod.ext (generalizedRPS_potentialComponent x y z) (generalizedRPS_harmonicComponent x y z))

/-! ### Potential and harmonic games -/

/-- Exact potential games are precisely the sums of normalized potential
and nonstrategic games.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 5.1. -/
theorem theorem5_1 (u : PayoffSpace A ℝ) :
    (StrategicGame.ofPayoff A u).IsExactPotentialGame ↔
      u ∈ normalizedPotentialSubspace A ⊔ nonStrategicSubspace A := by
  rw [← potentialSubspace_eq_sup, mem_potentialSubspace_iff_isExactPotentialGame]

/-- Dimension of the full space of potential games.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Corollary 5.1. -/
theorem corollary5_1 [∀ i, Nonempty (A i)] :
    finrank ℝ (potentialSubspace A) = (∏ i, Fintype.card (A i)) +
      (∑ i, ∏ j ∈ Finset.univ.erase i, Fintype.card (A j)) - 1 :=
  finrank_potentialSubspace A

omit [Fintype N] [∀ i, Fintype (A i)] in
/-- The pure equilibria are exactly those of the common-payoff game
defined by the potential. At least one exists for finite nonempty play.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 5.2. -/
theorem theorem5_2 [Finite (∀ i, A i)] [Nonempty (∀ i, A i)]
    (u : PayoffSpace A ℝ) (φ : PotentialSpace A)
    (h : (StrategicGame.ofPayoff A u).IsExactPotential φ) :
    (∀ p, (StrategicGame.ofPayoff A u).IsNashEquilibrium p ↔
      (StrategicGame.ofPayoff A (identicalInterest A φ)).IsNashEquilibrium p) ∧
    ∃ p, (StrategicGame.ofPayoff A u).IsNashEquilibrium p :=
  ⟨h.isOrdinalPotential.isNashEquilibrium_iff,
    h.isOrdinalPotential.isGeneralizedOrdinalPotential.exists_isNashEquilibrium⟩

/-- The sum of unilateral payoff changes vanishes at each profile exactly
for harmonic games, including arbitrary nonstrategic terms.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 5.3. -/
theorem theorem5_3 (u : PayoffSpace A ℝ) :
    u ∈ normalizedHarmonicSubspace A ⊔ nonStrategicSubspace A ↔
      ∀ p, ∑ i, ∑ b : A i, (u p i - u (Function.update p i b) i) = 0 := by
  rw [← harmonicSubspace_eq_sup, mem_harmonicSubspace_iff_sum_sub_eq_zero]

/-- At a pure equilibrium of a harmonic game every player is indifferent
between all actions.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma 5.1. -/
theorem lemma5_1 {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) {p : ∀ i, A i}
    (hp : (StrategicGame.ofPayoff A u).IsNashEquilibrium p) :
    ∀ i (a : A i), u p i = u (Function.update p i a) i :=
  (isNashEquilibrium_iff_of_mem_harmonic A hu p).mp hp

/-- Pure equilibria occur only on a Haar-null set of harmonic games when
two distinct players each have at least two actions. The conclusion can
fail with only one active player.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Proposition 5.1. -/
theorem proposition5_1 [MeasurableSpace (harmonicSubspace A)] [BorelSpace (harmonicSubspace A)]
    (ν : Measure (harmonicSubspace A)) [ν.IsAddHaarMeasure]
    {i j : N} (h : i ≠ j) [Nontrivial (A i)] [Nontrivial (A j)] :
    ν {v : harmonicSubspace A | ∃ p, (StrategicGame.ofPayoff A v.val).IsNashEquilibrium p} = 0 :=
  addHaar_pureEquilibria A ν h

/-- Dimension of the full harmonic space for a nonempty player set.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 5.4. -/
theorem theorem5_4 [Nonempty N] [∀ i, Nonempty (A i)] :
    finrank ℝ (harmonicSubspace A) = (Fintype.card N - 1) * (∏ i, Fintype.card (A i)) + 1 :=
  finrank_harmonicSubspace A

open Classical in
/-- Correlated equilibrium is equivalent to zero switch losses (36).
For normalized harmonic games it is also equivalent to zero weighted
payoffs for each recommendation (37). Only the second test needs normalization.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Proposition 5.2. -/
theorem proposition5_2 {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A)
    (μ : StdSimplex ℝ (∀ i, A i)) :
    ((StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ↔
      ∀ i (a b : A i), switchLoss A u i a b μ.weights = 0) ∧
    (u ∈ (nonStrategicSubspace A)ᗮ →
      ((StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ↔
        ∀ i (a b : A i), ∑ s : ∀ j, A j, (if s i = a then
          μ.weights s * u (Function.update s i b) i else 0) = 0)) :=
  ⟨isCorrelatedEquilibrium_iff_switchLoss_eq_zero A hu μ,
    fun hn => isCorrelatedEquilibrium_iff_of_mem_normalizedHarmonic A ⟨hn, hu⟩ μ⟩

/-- Mixed Nash equilibrium in harmonic games means indifference across
all actions, even unused ones. General games guarantee equality only on
positive support, correcting the first case of (40).

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Corollary 5.2. -/
theorem corollary5_2 {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A)
    (p : ∀ i, MixedStrategy (A i)) :
    let G := StrategicGame.ofPayoff A u
    G.mixedExtension.IsNashEquilibrium p ↔ ∀ i (a : A i),
      G.expectedPayoff p i = G.expectedPayoff (Function.update p i (.single a)) i :=
  isNashEquilibrium_mixedExtension_iff_of_mem_harmonic A hu p

/-- Uniform play is always a mixed Nash equilibrium of a harmonic game.
The uniqueness assertion in Table 3 needs the genericity of Corollary B.1.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 5.5. -/
theorem theorem5_5 [∀ i, Nonempty (A i)] {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) :
    (StrategicGame.ofPayoff A u).mixedExtension.IsNashEquilibrium
      (fun i => (StdSimplex.barycenter : MixedStrategy (A i))) :=
  isNashEquilibrium_mixedExtension_uniform_of_mem_harmonic A hu

/-- Summing over opponents gives the same payoff total for each action
of a player in a harmonic game.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma 5.2. -/
theorem lemma5_2 {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) (i : N) (a b : A i) :
    ∑ q : OpponentProfile A i, (u ((Equiv.piSplitAt i A).symm (a, q)) i -
      u ((Equiv.piSplitAt i A).symm (b, q)) i) = 0 :=
  sum_opponents_sub_eq_zero_of_mem_harmonic A hu i a b

/-- Normalized harmonic payoffs sum to zero with action-count weights.
In (43) the projection and payoff must both use the summation index.
Equal counts give ordinary zero-sum for normalized games.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 5.6. -/
theorem theorem5_6 (u : PayoffSpace A ℝ) :
    u ∈ normalizedHarmonicSubspace A ↔
      u ∈ (nonStrategicSubspace A)ᗮ ∧ ∀ p, ∑ i, (Fintype.card (A i) : ℝ) * u p i = 0 :=
  mem_normalizedHarmonicSubspace_iff_sum_eq_zero A

/-- Every bimatrix game splits uniquely into zero-sum and identical-interest games.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma 5.3. -/
theorem lemma5_3 (F : TwoPlayer → Type*) :
    IsCompl (zeroSumSubspace F) (identicalInterestSubspace F) :=
  isCompl_zeroSum_identicalInterest F

section Table

variable (B : Type*) [Fintype B] [Nonempty B]

local notation "F" => action B B
local notation "Z" => zeroSumSubspace F
local notation "I" => identicalInterestSubspace F
local notation "P" => potentialSubspace F
local notation "H" => harmonicSubspace F

/-- All nine dimensions of Table 4 for equal positive action counts.
The rows are potential, harmonic and all games. The columns are zero-sum,
identical-interest and all games. The last column uses Proposition 4.1.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 5.7. -/
theorem theorem5_7 :
    let h := Fintype.card B
    let dim := fun S : Submodule ℝ (PayoffSpace F ℝ) => finrank ℝ S
    ((dim (P ⊓ Z), dim (P ⊓ I), dim P), (dim (H ⊓ Z), dim (H ⊓ I), dim H),
      (dim Z, dim I, finrank ℝ (PayoffSpace F ℝ))) =
    ((2 * h - 1, h ^ 2, h ^ 2 + 2 * h - 1), ((h - 1) ^ 2 + 1, 1, h ^ 2 + 1),
      (h ^ 2, h ^ 2, 2 * h ^ 2)) := by
  dsimp only
  rw [finrank_potential_inf_zeroSum, finrank_potential_inf_identicalInterest, finrank_potential,
    finrank_harmonic_inf_zeroSum B B rfl, finrank_harmonic_inf_identicalInterest, finrank_harmonic,
    finrank_zeroSum, finrank_identicalInterest, finrank_bimatrix, sq (Fintype.card B),
    two_mul (Fintype.card B)]

end Table

/-! ### Weighted projections -/

/-- The three summands are pairwise orthogonal in the weighted inner
product (44). The second normalized block in the proof is harmonic.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 6.1. -/
theorem theorem6_1 :
    OrthogonalFamily ℝ (fun p => hodgeSubspace A p)
      (fun p => (hodgeSubspace A p).subtypeₗᵢ) :=
  orthogonalFamily_hodgeSubspace A

/-- The nearest potential and harmonic games keep the nonstrategic part.
The two projections give the following payoffs for each player.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 6.2. -/
theorem theorem6_2 (u : PayoffSpace A ℝ) (i : N) :
    playerPayoff A i ((potentialSubspace A).starProjection u) =
      playerProjection A i (hodgePotential A u) +
        (playerPayoff A i u - playerProjection A i (playerPayoff A i u)) ∧
    playerPayoff A i ((harmonicSubspace A).starProjection u) =
      playerPayoff A i u - playerProjection A i (hodgePotential A u) :=
  ⟨playerPayoff_closestPotential A u i, playerPayoff_closestHarmonic A u i⟩

/-- Equilibria transfer in either direction between a game and its nearest
potential game. The extra tolerance is the maximum of twice the residual
norm divided by the square root of each player's action count.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem 6.3. -/
theorem theorem6_3 [Nonempty N] (u : PayoffSpace A ℝ) (p : ∀ i, A i) (ε : ℝ) :
    let v := (potentialSubspace A).starProjection u
    let η := equilibriumError A ‖harmonicComponent A u‖ + ε
    ((StrategicGame.ofPayoff A v).IsApproxNashEquilibrium ε p →
      (StrategicGame.ofPayoff A u).IsApproxNashEquilibrium η p) ∧
    ((StrategicGame.ofPayoff A u).IsApproxNashEquilibrium ε p →
      (StrategicGame.ofPayoff A v).IsApproxNashEquilibrium η p) :=
  approxNash_closestPotential A u p ε

/-! ### Appendix A -/

open Classical in
/-- Summing incoming divergence over a set of profiles leaves only the
incoming flow across its boundary.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma A.1. -/
theorem lemmaA_1 (X : FlowSpace A) (S : Set (∀ i, A i)) :
    ∑ p, (if p ∈ S then divergence A X p else 0) =
      ∑ p, if p ∈ S then ∑ i, ∑ b : A i,
        if Function.update p i b ∈ S then 0 else X (Function.update p i b) i (p i)
      else 0 :=
  sum_divergence_eq_cut A X S

end Games

/-! ### Appendix B -/

/-- Adjacent weighted checkerboards form a basis for normalized harmonic
games of size (m + 1) by (n + 1).

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem B.1. -/
theorem theoremB_1 (m n : ℕ) :
    ∃ b : Basis (Fin m × Fin n) ℝ
        (normalizedHarmonicSubspace (action (Fin (m + 1)) (Fin (n + 1)))),
      ∀ i j, (b (i, j)).val = (adjacentGame i j).toPayoffSpace :=
  ⟨harmonicBasis m n, harmonicBasis_apply⟩

/-- Table B.1 spans the normalized family. Uniform row play is necessary
except in the zero game. Every harmonic 2 × 3 game still has a continuum
of mixed equilibria, including after nonstrategic shifts.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Example B.1. -/
theorem exampleB_1 :
    (∀ α β p q, (tableB α β).toStrategicGame.mixedExtension.IsNashEquilibrium (mixedPair p q) ↔
      (p = .barycenter ∨ (α = 0 ∧ β = 0)) ∧
        q.weights 0 * (6 * α) + q.weights 1 * (-6 * α + 6 * β) + q.weights 2 * (-6 * β) = 0) ∧
    ∀ u ∈ harmonicSubspace RectActions, ∃ f : ℝ → MixedStrategy (Fin 3), Function.Injective f ∧
      ∀ t, (StrategicGame.ofPayoff _ u).mixedExtension.IsNashEquilibrium
        (mixedPair .barycenter (f t)) :=
  ⟨tableB_mixed_iff, fun _ => rectangular_continuum⟩

section Bimatrix

universe u

variable {A B : Type u} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  [MeasurableSpace (harmonicSubspace (action A B))]
  [BorelSpace (harmonicSubspace (action A B))]
  (ν : Measure (harmonicSubspace (action A B))) [ν.IsAddHaarMeasure]

/-- Generically every correlated equilibrium is a product Nash law with
uniform column play when columns are no more numerous than rows.
The affine dimension is the difference of the counts. The qualifier
is essential in Table 3 and the opening of Appendix B.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem B.2. -/
theorem theoremB_2 (h : Fintype.card B ≤ Fintype.card A) :
    ∀ᵐ v ∂ν, (∀ μ, (StrategicGame.ofPayoff _ v.val).IsCorrelatedEquilibrium μ →
      ∃ p : MixedStrategy A, μ = independentProduct (mixedPair p .barycenter) ∧
        (StrategicGame.ofPayoff _ v.val).mixedExtension.IsNashEquilibrium
          (mixedPair p .barycenter)) ∧
      finrank ℝ (vectorSpan ℝ (correlatedWeights _ v.val)) = Fintype.card A - Fintype.card B :=
  (ae_correlatedEquilibrium ν h).and (ae_finrank_correlatedWeights ν h)

omit [MeasurableSpace (harmonicSubspace (action A B))]
  [BorelSpace (harmonicSubspace (action A B))] in
/-- Generically both normalized payoff matrices have rank one less than
the smaller action count. A nonzero minor supplies the genericity argument.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Lemma B.1. -/
theorem lemmaB_1 [MeasurableSpace (normalizedHarmonicSubspace (action A B))]
    [BorelSpace (normalizedHarmonicSubspace (action A B))]
    (μ : Measure (normalizedHarmonicSubspace (action A B))) [μ.IsAddHaarMeasure]
    (h : Fintype.card B ≤ Fintype.card A) :
    ∀ᵐ v ∂μ, (rowMatrix v.val).rank = Fintype.card B - 1 ∧
      (colMatrix v.val).rank = Fintype.card B - 1 :=
  ae_rank_normalized μ h

/-- For equal action counts the uniform joint law is generically the
unique correlated equilibrium. The zero game shows why genericity matters.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Corollary B.1. -/
theorem corollaryB_1 (h : Fintype.card A = Fintype.card B) :
    ∀ᵐ v ∂ν, ∀ μ, (StrategicGame.ofPayoff _ v.val).IsCorrelatedEquilibrium μ ↔ μ = .barycenter :=
  ae_unique_uniform ν h

end Bimatrix

/-- A nonproduct correlated equilibrium exists when the number of profiles
exceeds one plus the sum of squared action counts minus one per player.
The dimension bounds use joint laws for correlated equilibria and marginal
coordinates for mixed equilibria. The size test allows unequal counts.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Theorem B.3. -/
theorem theoremB_3 {N : Type*} (A : N → Type*) [Fintype N] [DecidableEq N]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A)
    (hs : 1 + ∑ i, (Fintype.card (A i) ^ 2 - 1) < ∏ i, Fintype.card (A i)) :
    (∃ μ : StdSimplex ℝ (∀ i, A i), (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ∧
      ∀ p : ∀ i, MixedStrategy (A i), μ ≠ independentProduct p) ∧
    (∏ i, Fintype.card (A i)) - 1 - (∑ i, Fintype.card (A i) * (Fintype.card (A i) - 1)) ≤
      finrank ℝ (vectorSpan ℝ (correlatedWeights A u)) ∧
    finrank ℝ (vectorSpan ℝ (mixedEquilibriumWeights A u)) ≤ ∑ i, (Fintype.card (A i) - 1) :=
  ⟨exists_nonproduct_correlatedEquilibrium A hu hs, le_finrank_correlatedWeights A hu,
    finrank_mixedEquilibriumWeights_le A u⟩

/-! ### Footnote 7 and arXiv v2 §5.3 (outside the journal numbering) -/

namespace Companion

variable {N : Type*} (A : N → Type*) [DecidableEq N]

/-- The journal's inclusion holds even without a pure equilibrium.
Subtracting the best own-action payoff preserves incentives and makes
every pure Nash equilibrium Pareto optimal.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Footnote 7. -/
theorem footnote7 [∀ i, Fintype (A i)] (u : PayoffSpace A ℝ) :
    payoffDiff A (negativeRegret A u) = payoffDiff A u ∧
    ∀ p, (StrategicGame.ofPayoff A u).IsNashEquilibrium p →
      (StrategicGame.ofPayoff A (negativeRegret A u)).IsParetoOptimal p :=
  ⟨payoffDiff_negativeRegret A u, fun _ => isParetoOptimal_negativeRegret_of_isNashEquilibrium A⟩

/-- The shift preserves both strategic components and makes all payoffs
zero exactly at pure equilibria. It also covers the case where the
equilibrium is the endpoint of the comparison.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (arXiv v2, 2010), Lemma 5.4. -/
theorem lemma5_4 [Fintype N] [∀ i, Fintype (A i)] (u : PayoffSpace A ℝ) :
    (potentialComponent A (negativeRegret A u) = potentialComponent A u ∧
      harmonicComponent A (negativeRegret A u) = harmonicComponent A u) ∧
    ∀ p, (∀ i, negativeRegret A u p i = 0) ↔ (StrategicGame.ofPayoff A u).IsNashEquilibrium p :=
  ⟨negativeRegret_components A u, negativeRegret_eq_zero_iff A u⟩

/-- Corrected equivalence. On a nonempty finite profile space a
nonstrategic shift can make the Pareto and pure Nash sets coincide
exactly if a pure Nash equilibrium exists. Matching pennies rules out
the unconditional preprint claim.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (arXiv v2, 2010), corrected Theorem 5.9. -/
theorem theorem5_9 [Finite N] [∀ i, Finite (A i)] [Nonempty (∀ i, A i)] (u : PayoffSpace A ℝ) :
    (∃ v, payoffDiff A v = payoffDiff A u ∧ ∀ p,
      (StrategicGame.ofPayoff A v).IsParetoOptimal p ↔
        (StrategicGame.ofPayoff A v).IsNashEquilibrium p) ↔
      ∃ p, (StrategicGame.ofPayoff A u).IsNashEquilibrium p :=
  exists_pareto_iff_nash_iff A u

end Companion

end

end GameTheoryLib.Papers.Candogan2011
