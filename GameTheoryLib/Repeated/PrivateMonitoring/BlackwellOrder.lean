module

public import GameTheoryLib.Repeated.PrivateMonitoring.Factorization
public import Mathlib.Analysis.Convex.Hull

import GameTheoryLib.Information.Experiments.Blackwell
import GameTheoryLib.Information.Experiments.Posterior
import GameTheoryLib.MathlibExtras.ConcaveEnvelope
import Mathlib.Analysis.Convex.Combination

/-!
# Convexification and comparison of private reports

Mix decompositions by conditioning the choice of decomposition on the
promisor's realized action. This is a calculation with their own mixture.
It uses no inference about the opponent's history. Convex continuation
menus then absorb both the mixture and any garbling of the reports.
-/

namespace GameTheoryLib.PrivateGame

public section

open MathlibExtras Convexity

variable {N : Type*} {Z : N → Type*} (G : PrivateGame N Z)

/-- With a convex continuation menu the set of strongly decomposable values
is convex. Promises must be mixed using action-conditional weights.

Reference: Ely, Hörner & Olszewski, *Belief-Free Equilibria in Repeated Games*
(2005), Proposition 3, fixed regime. -/
theorem convex_strongB (two : Nat.card N = 2) (R : G.Regime) (j : N) {U : Set ℝ} (hu : Convex ℝ U) :
    Convex ℝ (G.strongB two R j U) := by
  refine convexHull_eq_self.mp (Set.Subset.antisymm ?_ (subset_convexHull _ _))
  intro v hv
  obtain ⟨μ, f, hf, he⟩ := exists_fin_simplex_of_mem_convexHull hv le_rfl
  have heq : μ.iConvexComb f = v := by
    rw [iConvexComb_eq_univ_sum]
    exact he
  choose p γ hγ hs using hf
  obtain ⟨q, hq⟩ := Experiment.exists_isPosterior μ p
  let g (z : G.Observation j) := (q z.1).iConvexComb fun k => γ k z
  have hret (x) : G.response two j (μ.iConvexComb p) g x =
      μ.iConvexComb fun k => G.response two j (p k) (γ k) x := by
    unfold response
    rw [← hq.iConvexComb_iConvexComb]
    refine iConvexComb_congr fun y _ => ?_
    dsimp only [g]
    rw [iConvexComb_add, iConvexComb_const, iConvexComb_const_mul, iConvexComb_comm]
  refine ⟨μ.iConvexComb p, g, fun z => ?_, fun y hy => ?_, fun x => ?_⟩
  · unfold g
    rw [iConvexComb_eq_sum]
    exact hu.sum_mem (fun k _ => (q z.1).weights_nonneg k) (q z.1).total (fun k _ => hγ k z)
  · by_contra h
    apply Finsupp.mem_support_iff.mp hy
    rw [weights_iConvexComb_apply]
    have hz (k) : (p k).weights y = 0 := by
      by_contra hn
      exact h ((hs k).1 y (Finsupp.mem_support_iff.mpr hn))
    simp only [hz, iConvexComb_const]
  · rw [hret, ← heq]
    exact ⟨iConvexComb_mono fun k _ => ((hs k).2 x).1,
      fun hx => iConvexComb_congr fun k _ => ((hs k).2 x).2 hx⟩

/-- Promises in the convex hull suffice for strong generation after convexifying
both menus. This implements the fixed-regime convexification by private actions. -/
theorem StronglyGenerates.convexHull {G : PrivateGame N Z} {two : Nat.card N = 2}
    {R : G.Regime} {U V : N → Set ℝ}
    (h : G.StronglyGenerates two R (fun i => convexHull ℝ (U i)) V) :
    G.StronglyGenerates two R (fun i => convexHull ℝ (U i)) (fun i => convexHull ℝ (V i)) :=
  fun j => convexHull_min (h j) (G.convex_strongB two R j (convex_convexHull _ _))

/-- Allowing promises in the convex hull of each next menu still delivers
all initial payoff combinations. With a fixed regime this is the
no-public-lottery case of strong generation with convexified promises.

Reference: Ely, Hörner & Olszewski, *Belief-Free Equilibria in Repeated Games*
(2005), Definition 3 and Proposition 2. -/
theorem mem_beliefFreePayoffs_of_convex_generates {G : PrivateGame N Z} {two : Nat.card N = 2}
    [Fintype N] [DecidableEq N]
    [Finite G.game.stage.Profile] [Finite (∀ i, Z i)] {R : ℕ → G.Regime} {V : ℕ → N → Set ℝ}
    (hb : ∀ i, ∃ M : ℝ, ∀ t v, v ∈ V t i → |v| ≤ M)
    (hg : ∀ t, G.StronglyGenerates two (R t) (fun i => convexHull ℝ (V (t + 1) i)) (V t))
    {v : N → ℝ} (hv : ∀ i, v i ∈ convexHull ℝ (V 0 i)) : v ∈ G.beliefFreePayoffs := by
  refine mem_beliefFreePayoffs_of_generates (V := fun t i => convexHull ℝ (V t i)) ?_
    (fun t => (hg t).convexHull) hv
  intro i
  obtain ⟨M, hM⟩ := hb i
  refine ⟨M, fun t x hx => abs_le.mpr ?_⟩
  exact convexHull_min (t := Set.Icc (-M) M)
    (fun a ha => abs_le.mp (hM t a ha)) (convex_Icc _ _) hx

/-- A player can use their realized action as well as their private signal
when simulating a coarser report. -/
@[expose] noncomputable def observationLaw (j : N) :
    Experiment G.game.stage.Profile (G.Observation j) :=
  fun a => (G.marginal j a).map (Prod.mk (a j))

variable {Y : N → Type*} (H : RepeatedGame N)
  {P : Experiment H.stage.Profile (∀ i, Y i)} {Q : Experiment H.stage.Profile (∀ i, Z i)}

/-- Simulating a report from the promisor's private observation preserves
all their decompositions when the continuation menu can be convexified. -/
theorem strongB_subset_of_garbling (two : Nat.card N = 2) (j : N)
    (h : ((PrivateGame.mk H Q).marginal j).IsGarblingOf ((PrivateGame.mk H P).observationLaw j))
    (R : ∀ i, Set (H.stage.strategy i)) (U : Set ℝ) :
    (PrivateGame.mk H Q).strongB two R j U ⊆
      (PrivateGame.mk H P).strongB two R j (convexHull ℝ U) := by
  obtain ⟨K, hK⟩ := h
  rintro v ⟨p, γ, hγ, hp, hs⟩
  let g (z : H.stage.strategy j × Y j) := (K z).iConvexComb fun k => γ (z.1, k)
  have he (x) : (PrivateGame.mk H P).response two j p g x =
      (PrivateGame.mk H Q).response two j p γ x := by
    unfold response
    refine iConvexComb_congr fun y _ => ?_
    dsimp only
    rw [← hK, Experiment.postprocess, ← iConvexComb_assoc, observationLaw, iConvexComb_map,
      pair_self]
    rfl
  refine ⟨p, g, fun z => ?_, hp, fun x => by rw [he]; exact hs x⟩
  unfold g
  rw [iConvexComb_eq_sum]
  exact (convex_convexHull ℝ U).sum_mem (fun k _ => (K z).weights_nonneg k) (K z).total
    (fun k _ => subset_convexHull ℝ _ (hγ _))

variable [Fintype N] [DecidableEq N] [Finite H.stage.Profile]
  [Finite (∀ i, Y i)] [Finite (∀ i, Z i)]

/-- The decoder of a private signal can depend on the player's realized
action. Each player needs to reproduce only their own marginal. -/
theorem beliefFreePayoffs_subset_of_observation (two : Nat.card N = 2)
    (h : ∀ i, ((PrivateGame.mk H Q).marginal i).IsGarblingOf
      ((PrivateGame.mk H P).observationLaw i)) :
    (PrivateGame.mk H Q).beliefFreePayoffs ⊆ (PrivateGame.mk H P).beliefFreePayoffs := by
  intro v hv
  obtain ⟨R, V, hV, h₀⟩ := ((PrivateGame.mk H Q).mem_beliefFreePayoffs_iff two v).mp hv
  exact mem_beliefFreePayoffs_of_convex_generates (V := V) hV.bounded
    (fun t j => (hV.generates t j).trans (strongB_subset_of_garbling H two j (h j) _ _))
    (fun i => subset_convexHull ℝ _ (h₀ i))

/-- Two-player belief-free payoffs increase weakly with each player's
marginal information. Neither private report independence nor a public
randomization device is needed. -/
theorem beliefFreePayoffs_subset_of_garbling (two : Nat.card N = 2)
    (h : ∀ i, ((PrivateGame.mk H Q).marginal i).IsGarblingOf ((PrivateGame.mk H P).marginal i)) :
    (PrivateGame.mk H Q).beliefFreePayoffs ⊆ (PrivateGame.mk H P).beliefFreePayoffs := by
  apply beliefFreePayoffs_subset_of_observation H two
  intro i
  obtain ⟨K, hK⟩ := h i
  refine ⟨fun z => K z.2, funext fun a => ?_⟩
  rw [← hK, Experiment.postprocess, Experiment.postprocess, observationLaw, iConvexComb_map]

/-- Correlation between private reports can change while the entire
two-player belief-free payoff set remains fixed. -/
theorem beliefFreePayoffs_eq_of_marginal (two : Nat.card N = 2)
    {P : Experiment H.stage.Profile (∀ i, Z i)}
    (h : ∀ i, (PrivateGame.mk H Q).marginal i = (PrivateGame.mk H P).marginal i) :
    (PrivateGame.mk H Q).beliefFreePayoffs = (PrivateGame.mk H P).beliefFreePayoffs := by
  apply Set.Subset.antisymm
  · exact beliefFreePayoffs_subset_of_garbling H two fun i =>
      (h i).symm ▸ Experiment.IsGarblingOf.refl _
  · exact beliefFreePayoffs_subset_of_garbling H two fun i =>
      (h i) ▸ Experiment.IsGarblingOf.refl _

end

end GameTheoryLib.PrivateGame
