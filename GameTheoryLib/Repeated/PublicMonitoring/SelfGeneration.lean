module

public import GameTheoryLib.Repeated.PublicMonitoring.Deviation
public import Mathlib.Analysis.Convex.Hull

import GameTheoryLib.MathlibExtras.ConcaveEnvelope
import GameTheoryLib.Repeated.Discounted.MixedMinmax
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Self-generation and factorization of public equilibrium payoffs

One proof handles ordinary play and public correlation. Each public draw
selects a decomposition, and future public states can be the promised
vectors themselves.
-/

namespace GameTheoryLib.PublicGame

public section

open MathlibExtras Convexity Set

universe u

variable {N : Type u} {Y Ω W : Type*} [Fintype N] [DecidableEq N] (G : PublicGame N Y)

/-- Public lotteries with one more label than the number of players. -/
abbrev Labels (N : Type*) [Fintype N] := Fin (Fintype.card N + 1)

/-- One round of public randomization over decomposable payoffs. -/
@[expose] def generated (Ω : Type*) (K : Set (N → ℝ)) : Set (N → ℝ) :=
  {v | ∃ (μ : MixedStrategy Ω) (z : Ω → N → ℝ), (∀ o, z o ∈ G.B K) ∧
    ∀ i, (μ.iConvexComb fun o => z o i) = v i}

/-- A larger menu of promises allows all the same public lotteries. -/
theorem monotone_generated (Ω : Type*) : Monotone (G.generated Ω) := by
  rintro _ _ h _ ⟨μ, z, hz, he⟩
  exact ⟨μ, z, fun o => G.monotone_B h (hz o), he⟩

/-- A deterministic lottery selects a single decomposition. -/
theorem B_subset_generated (Ω : Type*) [Nonempty Ω] (K : Set (N → ℝ)) :
    G.B K ⊆ G.generated Ω K := by
  intro v hv
  exact ⟨.single (Classical.arbitrary Ω), fun _ => v, fun _ => hv, fun _ => iConvexComb_const _ _⟩

@[simp]
theorem generated_unit (K : Set (N → ℝ)) : G.generated Unit K = G.B K := by
  refine Subset.antisymm ?_ (G.B_subset_generated Unit K)
  rintro v ⟨μ, z, hz, he⟩
  have heq : z () = v := by
    funext i
    simpa only [show μ = .single () from Subsingleton.elim _ _, iConvexComb_single] using he i
  exact heq ▸ hz ()

/-- Every public lottery takes values in the convex hull of decompositions. -/
theorem generated_subset_convexHull (Ω : Type*) (K : Set (N → ℝ)) :
    G.generated Ω K ⊆ convexHull ℝ (G.B K) := by
  rintro _ ⟨μ, z, hz, he⟩
  exact (funext he) ▸ average_mem_convexHull μ hz

/-- A fixed finite public alphabet realizes the entire convex hull. -/
theorem generated_labels (K : Set (N → ℝ)) :
    G.generated (Labels N) K = convexHull ℝ (G.B K) := by
  refine Subset.antisymm (G.generated_subset_convexHull _ _) ?_
  intro v hv
  obtain ⟨p, f, hf, rfl⟩ := exists_fin_simplex_of_mem_convexHull hv
    (n := Fintype.card N + 1) (by rw [Module.finrank_pi])
  exact ⟨p, f, hf, fun i => by rw [iConvexComb_eq_univ_sum, Finset.sum_apply]; rfl⟩

variable [Finite Y] [∀ j, Finite (G.game.stage.strategy j)]

/-- Payoffs of equilibrium plans. A state space in the universe of the
players suffices because the continuation payoffs can serve as states.
`Plan.mem_payoffs` admits plans with arbitrary state spaces. -/
@[expose] def payoffs (Ω : Type*) [Finite Ω] : Set (N → ℝ) :=
  {v | ∃ (S : Type u) (σ : G.Plan Ω S) (w : S), σ.IsPPE ∧ σ.payoff w = v}

/-- Ordinary perfect public equilibrium payoffs. -/
@[expose] def ppePayoffs := G.payoffs Unit

/-- PPE payoffs with a public random draw before each stage. -/
@[expose] def correlatedPayoffs := G.payoffs (Labels N)

variable [Finite Ω]

/-- Every equilibrium plan decomposes its values using its own continuations. -/
theorem Plan.decomposes {G : PublicGame N Y} [∀ j, Finite (G.game.stage.strategy j)]
    (σ : G.Plan Ω W) (h : σ.IsPPE) (w : W) {K : Set (N → ℝ)} (hk : ∀ s, σ.payoff s ∈ K) :
    σ.payoff w ∈ G.generated Ω K := by
  refine ⟨σ.lottery w, σ.conditional w, fun o => ?_, fun i => (σ.payoff_eq w i).symm⟩
  exact ⟨σ.play w o, fun y => σ.payoff (σ.next w o y), fun _ => hk _,
    σ.isPPE_iff_enforces.mp h w o⟩

/-- Public plans with arbitrary state spaces are uniformly bounded. -/
theorem payoffs_bounded (Ω : Type*) [Finite Ω] (i : N) :
    ∃ M, ∀ v ∈ G.payoffs Ω, |v i| ≤ M := by
  obtain ⟨M, hM⟩ := G.game.stage.mixedExtension.boundedPayoff_of_continuous
    G.game.stage.continuous_expectedPayoff i
  exact ⟨M, by rintro _ ⟨_, σ, w, _, rfl⟩; exact σ.abs_payoff_le hM w⟩

variable {G} {K : Set (N → ℝ)}

/-- Read a bounded self-generating set as the states of a public plan. -/
theorem subset_payoffs_of_selfGenerating (hb : ∀ i, ∃ M, ∀ v ∈ K, |v i| ≤ M)
    (h : K ⊆ G.generated Ω K) : K ⊆ G.payoffs Ω := by
  choose μ z hz he using fun v : K => h v.property
  choose α γ hγ hα using fun (v : K) o => hz v o
  let σ : G.Plan Ω K := ⟨μ, α, fun v o y => ⟨γ v o y, hγ v o y⟩⟩
  have hv (v : K) (o : Ω) : G.eval (α v o) (γ v o) = z v o :=
    ((G.enforces_iff _ _ _).mp (hα v o)).1
  have hp : σ.payoff = fun v => v.val := by
    apply σ.payoff_eq_of_eval
    · intro i
      obtain ⟨M, hM⟩ := hb i
      exact ⟨M, fun v => hM _ v.property⟩
    · intro v i
      exact (iConvexComb_congr (g := fun o => z v o i) fun o _ =>
        congrFun (hv v o) i).trans (he v i)
  intro v hv'
  refine ⟨K, σ, ⟨v, hv'⟩, σ.isPPE_iff_enforces.mpr ?_, congrFun hp _⟩
  intro s o
  simp only [Plan.conditional, hp]
  change G.Enforces (α s o) (γ s o) (G.eval (α s o) (γ s o))
  rw [hv]
  exact hα s o

/-- A bounded self-generating set supports even one extra round of decomposition.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 7.3.1. -/
theorem selfGeneration (hb : ∀ i, ∃ M, ∀ v ∈ K, |v i| ≤ M)
    (h : K ⊆ G.generated Ω K) : G.generated Ω K ⊆ G.payoffs Ω := by
  intro v hv
  have sub : K ⊆ insert v K := subset_insert _ _
  refine subset_payoffs_of_selfGenerating (K := insert v K) ?_ ?_ (mem_insert _ _)
  · intro i
    obtain ⟨M, hM⟩ := hb i
    refine ⟨max |v i| M, ?_⟩
    rintro u (rfl | hu)
    · exact le_max_left _ _
    · exact (hM u hu).trans (le_max_right _ _)
  · exact (insert_subset hv h).trans (G.monotone_generated Ω sub)

/-- An equilibrium on any state space contributes its payoffs. -/
theorem Plan.mem_payoffs (σ : G.Plan Ω W) (h : σ.IsPPE) (w : W) :
    σ.payoff w ∈ G.payoffs Ω := by
  refine subset_payoffs_of_selfGenerating (K := range σ.payoff) ?_ ?_ (mem_range_self w)
  · intro i
    obtain ⟨M, hM⟩ := G.game.stage.mixedExtension.boundedPayoff_of_continuous
      G.game.stage.continuous_expectedPayoff i
    exact ⟨M, by rintro _ ⟨s, rfl⟩; exact σ.abs_payoff_le hM s⟩
  · rintro _ ⟨s, rfl⟩
    exact σ.decomposes h s (fun _ => mem_range_self _)

/-- The equilibrium payoff set factors into enforceable prescriptions and
signal-contingent equilibrium promises.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 7.3.2. -/
theorem factorization (G : PublicGame N Y) [∀ j, Finite (G.game.stage.strategy j)]
    (Ω : Type*) [Finite Ω] : G.payoffs Ω = G.generated Ω (G.payoffs Ω) := by
  have hs : G.payoffs Ω ⊆ G.generated Ω (G.payoffs Ω) := by
    rintro _ ⟨_, σ, w, h, rfl⟩
    exact σ.decomposes h w (σ.mem_payoffs h)
  exact Subset.antisymm hs (selfGeneration (G.payoffs_bounded Ω) hs)

variable (G)

/-- Ordinary public equilibrium payoffs are a fixed point of the APS operator. -/
theorem ppePayoffs_eq : G.ppePayoffs = G.B G.ppePayoffs := by
  simpa only [ppePayoffs, generated_unit] using G.factorization Unit

/-- Public randomization convexifies the APS operator at the fixed point. -/
theorem correlatedPayoffs_eq :
    G.correlatedPayoffs = convexHull ℝ (G.B G.correlatedPayoffs) := by
  simpa only [correlatedPayoffs, generated_labels] using G.factorization (Labels N)

/-- Correlated public equilibrium payoffs form a convex set. -/
theorem convex_correlatedPayoffs : Convex ℝ G.correlatedPayoffs := by
  rw [G.correlatedPayoffs_eq]
  exact convex_convexHull _ _

/-- The ordinary self-generation principle.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 7.3.1. -/
theorem selfGeneration_B (hb : ∀ i, ∃ M, ∀ v ∈ K, |v i| ≤ M)
    (h : K ⊆ G.B K) : G.B K ⊆ G.ppePayoffs := by
  rw [← G.generated_unit] at h ⊢
  exact selfGeneration hb h

/-- Self-generation with public correlation. -/
theorem selfGeneration_convexHull (hb : ∀ i, ∃ M, ∀ v ∈ K, |v i| ≤ M)
    (h : K ⊆ convexHull ℝ (G.B K)) : convexHull ℝ (G.B K) ⊆ G.correlatedPayoffs := by
  rw [← G.generated_labels] at h ⊢
  exact selfGeneration hb h

/-- Public randomization on the fixed alphabet covers any finite public device. -/
theorem payoffs_subset_correlatedPayoffs (Ω : Type*) [Finite Ω] :
    G.payoffs Ω ⊆ G.correlatedPayoffs := by
  have h := (G.factorization Ω).subset.trans (G.generated_subset_convexHull Ω _)
  exact h.trans (G.selfGeneration_convexHull (G.payoffs_bounded Ω) h)

end

end GameTheoryLib.PublicGame
