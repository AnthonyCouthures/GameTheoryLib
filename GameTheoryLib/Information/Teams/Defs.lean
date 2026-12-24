module

public import GameTheoryLib.NormalForm.Constrained
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Order.Filter.Extr

/-!
# Static teams with private signals

Each agent commits to a rule depending only on their own observation.
The agents minimize one expected cost. Independent constraints apply to
whole rules, so an agent's choices at different signals can be coupled.
-/

namespace GameTheoryLib

@[expose] public section

/-- A static team with agents `N`, states `Ω`, private signals `Y` and actions
`E`. Only the support of the prior needs to be finite.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), §2.2. -/
structure StaticTeam (N Ω : Type*) (Y E : N → Type*) where
  /-- All agents use the same distribution of the state. -/
  prior : Convexity.StdSimplex ℝ Ω
  /-- Agent `i` observes only this function of the state. -/
  signal : ∀ i, Ω → Y i
  /-- The admissible decision rules of each agent. -/
  admissible : ∀ i, Set (Y i → E i)
  /-- Common cost at the realized state and joint action. -/
  cost : Ω → (∀ i, E i) → ℝ

namespace StaticTeam

variable {N Ω : Type*} {Y E : N → Type*} (T : StaticTeam N Ω Y E)

/-- The product of the agents' admissible sets of rules. -/
def feasible : Set (∀ i, Y i → E i) := {γ | ∀ i, γ i ∈ T.admissible i}

/-- Joint action realized when each agent evaluates their own rule. -/
def actionsAt (γ : ∀ i, Y i → E i) (ω : Ω) : ∀ i, E i :=
  fun i => γ i (T.signal i ω)

/-- Expected common cost, defined even off the feasible set.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), (2.2)–(2.3). -/
noncomputable def expectedCost (γ : ∀ i, Y i → E i) : ℝ :=
  T.prior.iConvexComb fun ω => T.cost ω (T.actionsAt γ ω)

/-- A feasible policy profile minimizing expected cost over all feasible profiles.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), Definition 2.2.1. -/
def IsTeamOptimal (γ : ∀ i, Y i → E i) : Prop :=
  γ ∈ T.feasible ∧ IsMinOn T.expectedCost T.feasible γ

/-- The constrained game in which every agent maximizes negative expected cost. -/
noncomputable def policyGame : ConstrainedGame N (fun i => Y i → E i) ℝ where
  actions := T.admissible
  payoff γ _ := -T.expectedCost γ

variable [DecidableEq N]

/-- A feasible profile at which no agent can reduce cost by replacing their rule.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), (2.24). -/
def IsPersonByPersonOptimal (γ : ∀ i, Y i → E i) : Prop :=
  γ ∈ T.feasible ∧ ∀ i, ∀ δ ∈ T.admissible i,
    T.expectedCost γ ≤ T.expectedCost (Function.update γ i δ)

/-- Person-by-person optimality is precisely pure Nash equilibrium of the
common-payoff game restricted to admissible rules. -/
theorem isNashEquilibrium_iff_isPersonByPersonOptimal
    (σ : T.policyGame.toStrategicGame.Profile) :
    T.policyGame.toStrategicGame.IsNashEquilibrium σ ↔
      T.IsPersonByPersonOptimal (fun i => (σ i).val) := by
  have hu (i : N) (δ : T.admissible i) :
      T.policyGame.toStrategicGame.payoff (Function.update σ i δ) i =
        -T.expectedCost (Function.update (fun j => (σ j).val) i δ.val) :=
    congrArg (fun γ => -T.expectedCost γ)
      (funext (Function.apply_update (fun j (a : T.admissible j) => a.val) σ i δ))
  constructor
  · intro hn
    refine ⟨fun i => (σ i).property, fun i δ hδ => ?_⟩
    exact neg_le_neg_iff.mp ((hu i ⟨δ, hδ⟩).symm.trans_le (hn i ⟨δ, hδ⟩))
  · intro h i δ
    exact (hu i δ).trans_le (neg_le_neg (h.2 i δ.val δ.property))

variable {T} {γ : ∀ i, Y i → E i}

/-- Global optimality rules out every unilateral improvement, without any
convexity or differentiability assumption.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), Fact 2.6.3. -/
theorem IsTeamOptimal.isPersonByPersonOptimal (h : T.IsTeamOptimal γ) :
    T.IsPersonByPersonOptimal γ := by
  refine ⟨h.1, fun i δ hδ => isMinOn_iff.mp h.2 _ ?_⟩
  exact (Function.forall_update_iff γ (fun j a => a ∈ T.admissible j)).mpr
    ⟨hδ, fun j _ => h.1 j⟩

end StaticTeam

end

end GameTheoryLib
