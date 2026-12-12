module

public import Lean4Games.Core.Defs
public import Lean4Games.MathlibExtras.VariationalInequality
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Lean4Games.MathlibExtras.FirstOrder
import Lean4Games.MathlibExtras.PiL2

/-!
# Nash equilibria of concave games

Each player maximizes a payoff over an independent feasible set in a real
Hilbert space. Positive weights preserve the individual optimality tests.
Using the Hilbert product norm makes their sum a single variational inequality.
Only the existence argument needs closed and nonempty action sets.
-/

namespace Lean4Games.ConstrainedGame

@[expose] public section

open scoped NNReal RealInnerProductSpace
open WithLp

variable {N U : Type*} {E : N → Type*}

/-- The product constraint in the ambient space with the `L²` norm. -/
def feasible (G : ConstrainedGame N E U) : Set (PiLp 2 E) :=
  {x | ∀ i, x i ∈ G.actions i}

/-- A strategic profile records feasibility in each coordinate. A point of
the feasible set records the same information for the whole vector. -/
def profileEquiv (G : ConstrainedGame N E U) : G.toStrategicGame.Profile ≃ G.feasible where
  toFun σ := ⟨toLp 2 (fun i => (σ i).val), fun i => (σ i).property⟩
  invFun x i := ⟨x.val i, x.property i⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [DecidableEq N]

/-- Nash optimality in the restricted game is maximization of each ambient
payoff slice over its feasible set. -/
theorem isNashEquilibrium_iff_isMaxOn [Preorder U] (G : ConstrainedGame N E U)
    (σ : G.toStrategicGame.Profile) :
    G.toStrategicGame.IsNashEquilibrium σ ↔
      ∀ i, IsMaxOn (G.ownPayoff (G.profileEquiv σ).val i) (G.actions i) (σ i).val := by
  have h (i : N) (a : G.actions i) :
      G.toStrategicGame.payoff (Function.update σ i a) i =
        G.ownPayoff (G.profileEquiv σ).val i a := by
    have hu := funext (Function.apply_update (fun j (b : G.actions j) => b.val) σ i a)
    exact congrArg (fun x => G.payoff x i) hu
  rw [StrategicGame.isNashEquilibrium_iff_isBestResponse]
  refine forall_congr' fun i => ?_
  rw [isMaxOn_iff]
  constructor
  · intro hn a ha
    exact (h i ⟨a, ha⟩).symm.trans_le ((hn ⟨a, ha⟩).trans_eq (h i (σ i)))
  · intro hm a
    exact (h i a).trans_le ((hm a.val a.property).trans_eq (h i (σ i)).symm)

variable [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]

/-- The negative own-action gradients, scaled by the player weights. The
minus sign accounts for payoff maximization.

Reference: Rosen, *Existence and Uniqueness of Equilibrium Points for Concave
N-Person Games* (1965), §3, equation (3.9). -/
noncomputable def weightedGradient (G : ConstrainedGame N E ℝ) (r : N → ℝ)
    (x : PiLp 2 E) : PiLp 2 E :=
  toLp 2 fun i => (-r i) • gradient (G.ownPayoff x i) (x i)

variable [Fintype N] {G : ConstrainedGame N E ℝ} {r : N → ℝ}

/-- The Nash inequalities are equivalent to the VI for any positive player
weights. Each own-action slice only needs a derivative at the candidate,
and opponents are held fixed at that profile.

Reference: Facchinei & Pang, *Finite-Dimensional Variational Inequalities and
Complementarity Problems* (2003), vol. I, Proposition 1.4.2. -/
theorem isNashEquilibrium_iff_solvesVI (hr : ∀ i, 0 < r i) (σ : G.toStrategicGame.Profile)
    (hconc : ∀ i, ConcaveOn ℝ (G.actions i) (G.ownPayoff (G.profileEquiv σ).val i))
    (hd : ∀ i, DifferentiableAt ℝ (G.ownPayoff (G.profileEquiv σ).val i) (σ i).val) :
    G.toStrategicGame.IsNashEquilibrium σ ↔
      SolvesVI G.feasible (G.weightedGradient r) (G.profileEquiv σ) := by
  rw [G.isNashEquilibrium_iff_isMaxOn]
  let x := G.profileEquiv σ
  refine Iff.trans ?_ (inner_sub_nonneg_on_pi_iff x.property (G.weightedGradient r x)).symm
  refine forall_congr' fun i => ?_
  rw [isMaxOn_iff_fderiv_nonpos (hconc i) (σ i).property (hd i).hasFDerivAt.hasFDerivWithinAt]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  change _ ↔ 0 ≤ ⟪(-r i) • gradient (G.ownPayoff x.val i) (σ i).val, a - (σ i).val⟫
  rw [real_inner_smul_left, inner_gradient_left, neg_mul, ← mul_neg,
    mul_nonneg_iff_of_pos_left (hr i), neg_nonneg]

variable (hr : ∀ i, 0 < r i)
  (hconc : ∀ x ∈ G.feasible, ∀ i, ConcaveOn ℝ (G.actions i) (G.ownPayoff x i))
  (hd : ∀ x ∈ G.feasible, ∀ i, DifferentiableAt ℝ (G.ownPayoff x i) (x i))

include hr hconc hd

/-- Under strict monotonicity any two equilibria coincide. This conclusion
requires neither closedness nor an existence assumption.

Reference: Rosen, *Existence and Uniqueness of Equilibrium Points for Concave
N-Person Games* (1965), Theorem 2. -/
theorem nash_eq_of_strictlyMonotone (hmono : StrictlyMonotoneOn G.feasible (G.weightedGradient r))
    {σ τ : G.toStrategicGame.Profile} (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hτ : G.toStrategicGame.IsNashEquilibrium τ) : σ = τ := by
  have test (s : G.toStrategicGame.Profile) :=
    G.isNashEquilibrium_iff_solvesVI hr s (hconc _ (G.profileEquiv s).property)
      (hd _ (G.profileEquiv s).property)
  exact G.profileEquiv.injective (((test σ).mp hσ).unique ((test τ).mp hτ) hmono)

/-- Strong monotonicity and a Lipschitz bound on the feasible product give
a unique equilibrium by contraction of the projected gradient step.
The action sets can be unbounded.

Reference: Facchinei & Pang, *Finite-Dimensional Variational Inequalities and
Complementarity Problems* (2003), vol. I, Proposition 1.4.2 and Theorem 2.3.3. -/
theorem existsUnique_isNashEquilibrium {m : ℝ} {L : ℝ≥0}
    (hne : ∀ i, (G.actions i).Nonempty) (hc : ∀ i, IsClosed (G.actions i))
    (hmono : StronglyMonotoneOn G.feasible (G.weightedGradient r) m)
    (hlip : LipschitzOnWith L (G.weightedGradient r) G.feasible) (hm : 0 < m) (hL : 0 < L) :
    ∃! σ, G.toStrategicGame.IsNashEquilibrium σ := by
  obtain ⟨x, hx⟩ := Classical.axiomOfChoice hne
  have hx' : toLp 2 x ∈ G.feasible := hx
  have hclosed : IsClosed G.feasible := by
    rw [feasible, Set.ofPred_forall]
    exact isClosed_iInter fun i => (hc i).preimage (PiLp.continuous_apply 2 E i)
  have hv : Convex ℝ G.feasible := by
    intro y hy z hz a b ha hb hab i
    exact (hconc _ hx' i).1 (hy i) (hz i) ha hb hab
  refine (G.profileEquiv.existsUnique_congr
    (q := SolvesVI G.feasible (G.weightedGradient r)) fun σ =>
      G.isNashEquilibrium_iff_solvesVI hr σ (hconc _ (G.profileEquiv σ).property)
        (hd _ (G.profileEquiv σ).property)).mpr ?_
  exact existsUnique_solvesVI ⟨_, hx'⟩ hclosed.isComplete hv hmono hlip hm hL

end

end Lean4Games.ConstrainedGame
