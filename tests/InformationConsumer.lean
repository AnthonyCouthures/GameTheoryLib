import GameTheoryLib.Information
import GameTheoryLib.Dynamic.Observation

open GameTheoryLib

section Communication

open Convexity Experiment MathlibExtras PersuasionGame

variable {Ω A S M : Type*} [Finite Ω] [Finite A] [Nonempty A] (G : PersuasionGame Ω A)
  (μ : StdSimplex ℝ Ω)

-- An experiment never hurts a sender who can choose it.
example : ∃ P : Experiment Ω A, G.IsOptimalRule μ P id ∧
    G.senderValue μ ≤ G.expectedSenderPayoff μ P id := by
  obtain ⟨P, hP, h, -⟩ := G.exists_expectedSenderPayoff_eq μ
  exact ⟨P, hP, h ▸ le_concaveEnvelope G.bddAbove_range_senderValue μ⟩

-- A linear function above the sender's value bounds their payoff under every experiment.
example {P : Experiment Ω S} {δ : S → A} (hδ : G.IsOptimalRule μ P δ) {a : Ω → ℝ}
    (ha : ∀ q, G.senderValue q ≤ q.iConvexComb a) :
    G.expectedSenderPayoff μ P δ ≤ μ.iConvexComb a :=
  (G.expectedSenderPayoff_le hδ).trans (concaveEnvelope_le_iConvexComb ha μ)

-- Cheap talk with any nonempty set of messages has an equilibrium.
example [Nonempty M] : ∃ (σ : Experiment Ω M) (ρ : Experiment M A),
    G.IsCheapTalkEquilibrium μ σ ρ := by
  obtain ⟨a, ha⟩ := G.exists_isBestResponse μ
  exact ⟨_, _, ha.isCheapTalkEquilibrium (.single (Classical.arbitrary M))⟩

-- The posterior beliefs average to the prior, for infinitely many signals too.
example (P : Experiment Ω S) : ∃ q : S → StdSimplex ℝ Ω, (μ.iConvexComb P).iConvexComb q = μ := by
  obtain ⟨q, hq⟩ := exists_isPosterior μ P
  exact ⟨q, hq.iConvexComb_eq⟩

end Communication

section Teams

variable {N Ω : Type*} {Y E : N → Type*} (T : StaticTeam N Ω Y E)
  (γ : ∀ i, Y i → E i)

-- A deviation replaces an entire local rule. No finiteness is needed yet.
example [DecidableEq N] (σ : T.policyGame.toStrategicGame.Profile) :
    T.policyGame.toStrategicGame.IsNashEquilibrium σ ↔
      T.IsPersonByPersonOptimal (fun i => (σ i).val) :=
  T.isNashEquilibrium_iff_isPersonByPersonOptimal σ

example [DecidableEq N] (h : T.IsTeamOptimal γ) (i : N) (δ : Y i → E i)
    (hδ : δ ∈ T.admissible i) :
    T.expectedCost γ ≤ T.expectedCost (Function.update γ i δ) :=
  h.isPersonByPersonOptimal.2 i δ hδ

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

example (hc : ∀ ω ∈ T.prior.weights.support, StrictConvexOn ℝ Set.univ (T.cost ω))
    (hs : ∀ i y, ∃ ω ∈ T.prior.weights.support, T.signal i ω = y) :
    StrictConvexOn ℝ Set.univ T.expectedCost :=
  T.strictConvexOn_expectedCost hc hs

variable [Finite N] [DecidableEq N] [∀ i, Finite (Y i)]

-- At a boundary, a derivative within the feasible set is enough.
example (hc : ConvexOn ℝ T.feasible T.expectedCost)
    (hd : DifferentiableWithinAt ℝ T.expectedCost T.feasible γ) :
    T.IsPersonByPersonOptimal γ ↔ T.IsTeamOptimal γ :=
  T.isPersonByPersonOptimal_iff_isTeamOptimal hc hd

-- Check only supported states and the actions realized at the candidate.
example (hs : ∀ i, Convex ℝ (T.admissible i))
    (hc : ∀ ω ∈ T.prior.weights.support, ConvexOn ℝ Set.univ (T.cost ω))
    (hd : ∀ ω ∈ T.prior.weights.support, DifferentiableAt ℝ (T.cost ω) (T.actionsAt γ ω))
    (hp : T.IsPersonByPersonOptimal γ) (δ : ∀ i, Y i → E i) (hδ : δ ∈ T.feasible) :
    T.expectedCost γ ≤ T.expectedCost δ := by
  have h := T.isPersonByPersonOptimal_iff_isTeamOptimal
    ((T.convexOn_expectedCost hc).subset (Set.subset_univ _) (T.convex_feasible hs))
    (T.differentiableAt_expectedCost hd).differentiableWithinAt
  exact isMinOn_iff.mp (h.mp hp).2 δ hδ

end Teams

section Experiments

open Convexity Experiment

-- States, signals and actions can all be infinite.
variable {Θ Y Z W A : Type*} (P : Experiment Θ Y) (K : Experiment Y Z)
  (δ : Experiment Z A) (loss : Θ → A → ℝ) (π : StdSimplex ℝ Θ)

example (y : Y) (a : A) :
    (K.postprocess δ y).weights a = (K y).iConvexComb fun z => (δ z).weights a :=
  K.weights_postprocess δ y a

example : (P.postprocess (deterministic id)).postprocess K = P.postprocess K := by
  simp

example (θ : Θ) : P.postprocess (K.postprocess δ) θ = (P.postprocess K).postprocess δ θ :=
  congrFun (P.postprocess_assoc K δ) θ

example (θ : Θ) : P.risk loss (K.postprocess δ) θ =
    (P.postprocess K θ).iConvexComb fun z => (δ z).iConvexComb (loss θ) := by
  rw [risk_postprocess, risk_eq]

example : P.IsGarblingOf P := IsGarblingOf.refl P

variable {Q : Experiment Θ Z} {R : Experiment Θ W}

example (h : Q.IsGarblingOf P) (g : R.IsGarblingOf Q) (τ : Experiment W A) :
    ∃ γ, P.risk loss γ = R.risk loss τ := by
  obtain ⟨L, rfl⟩ := g.trans h
  exact ⟨_, P.risk_postprocess L _ _⟩

example (h : Q.IsGarblingOf P) : ∃ γ, P.risk loss γ = Q.risk loss δ :=
  h.riskSet_subset loss (Set.mem_range_self δ)

example (h : Q.IsGarblingOf P) (F : (Θ → ℝ) → EReal) :
    (⨅ γ, F (P.risk loss γ)) ≤ ⨅ γ, F (Q.risk loss γ) :=
  h.iInf_le loss F

example (h : Q.IsGarblingOf P) : P.bayesRisk loss π ≤ Q.bayesRisk loss π :=
  h.bayesRisk_le loss π

example (h : Q.IsGarblingOf P) : P.minimaxRisk loss ≤ Q.minimaxRisk loss :=
  h.minimaxRisk_le loss

example : P.bayesRisk loss π ≤ P.minimaxRisk loss := P.bayesRisk_le_minimaxRisk loss π

-- A comparison with the signals of `Q` as actions extends to every action set and to minimax risk.
example [Finite Θ] [Finite Y] [Finite Z] (hπ : ∀ θ, 0 < π.weights θ)
    (h : ∀ ℓ : Θ → Z → ℝ, P.bayesRisk ℓ π ≤ Q.bayesRisk ℓ π) :
    P.minimaxRisk loss ≤ Q.minimaxRisk loss :=
  (isGarblingOf_of_forall_bayesRisk_le hπ h).minimaxRisk_le loss

example [Finite Θ] [Nonempty Θ] [Finite Y] [Finite Z]
    (h : ∀ (ℓ : Θ → Z → ℝ) (μ : StdSimplex ℝ Θ), P.bayesRisk ℓ μ ≤ Q.bayesRisk ℓ μ) :
    ∃ L, P.postprocess L = Q :=
  isGarblingOf_iff_forall_bayesRisk_le.mpr h

end Experiments

section Refinement

open Convexity DynamicGame Experiment

-- Specialize to a single time of a 3A refinement, with histories as states.
variable {T : ℕ} {X A U : Type*} {Y Z : Fin T → Type*}
  {fine : Observation X A Y} {coarse : Observation X A Z}
  (r : Refinement fine coarse) (t : Fin T)

include r in
example : (deterministic (coarse t)).IsGarblingOf (deterministic (fine t)) :=
  isGarblingOf_of_decode (r.decode t) (r.decode_observe t)

example (p : Policy Z (StdSimplex ℝ U)) :
    (deterministic (r.decode t)).postprocess (p t) = r.lift p t :=
  deterministic_postprocess _ _

end Refinement
