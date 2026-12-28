module

public import GameTheoryLib.ExtensiveForm.Basic
public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.NormalForm.MixedStrategy

/-!
# Reduction to strategic form

Each player chooses a complete plan. Independent randomization draws one plan
per player before play starts. The resulting lottery on terminal histories
evaluates every player's payoff, including after any unilateral change of plan.
Payoffs are maximized throughout.
-/

namespace GameTheoryLib.ExtensiveGame

@[expose] public section

open Convexity MathlibExtras

variable {N : Type*} (G : ExtensiveGame N)

/-- Pure plans of a single player. -/
abbrev Strategy (i : N) := G.info.Strategy i

/-- A profile of complete plans. -/
abbrev Profile := G.info.Profile

/-- Histories from the root to terminal nodes. -/
abbrev Leaf := G.tree.Leaf

/-- The probability distribution on terminal histories under pure plans. -/
noncomputable abbrev outcome (s : G.Profile) : StdSimplex ℝ G.Leaf := G.tree.outcome s

/-- The strategic form retains every contingency plan and pays its expected
terminal utility, including chance moves.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §4.2. -/
noncomputable def toNormalForm : StrategicGame N ℝ where
  strategy := G.Strategy
  payoff s i := (G.outcome s).iConvexComb fun z => G.tree.payoff z i

/-- The reduced payoff can be evaluated directly by recursion on the tree. -/
theorem toNormalForm_payoff (s : G.Profile) (i : N) :
    G.toNormalForm.payoff s i = G.tree.expectedPayoff s i :=
  (G.tree.expectedPayoff_eq s i).symm

/-- Sum over all terminal histories, including those of probability zero. -/
theorem toNormalForm_payoff_eq_sum [Fintype G.Leaf] (s : G.Profile) (i : N) :
    G.toNormalForm.payoff s i = ∑ z : G.Leaf, (G.outcome s).weights z * G.tree.payoff z i := by
  change (G.outcome s).iConvexComb _ = _
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  rfl

/-- No player benefits in the tree from changing their entire contingency plan.

Reference: Osborne & Rubinstein, *A Course in Game Theory* (1994), §§6.1.3, 11.1. -/
def IsNashEquilibrium [DecidableEq N] (s : G.Profile) : Prop :=
  ∀ i (a : G.Strategy i),
    G.tree.expectedPayoff (Function.update s i a) i ≤ G.tree.expectedPayoff s i

/-- Pure Nash equilibria correspond under the normal-form reduction.

Reference: Osborne & Rubinstein, *A Course in Game Theory* (1994), §§6.1.3, 11.1. -/
theorem isNashEquilibrium_iff [DecidableEq N] (s : G.Profile) :
    G.IsNashEquilibrium s ↔ G.toNormalForm.IsNashEquilibrium s := by
  exact forall_congr' fun i => forall_congr' fun a =>
    iff_of_eq (congrArg₂ (· ≤ ·) (G.toNormalForm_payoff (Function.update s i a) i)
      (G.toNormalForm_payoff s i)).symm

/-- Independent lotteries on full contingency plans. A given plan is sampled
once, even if an information set is visited repeatedly. -/
abbrev MixedProfile := ∀ i, MixedStrategy (G.Strategy i)

variable [Fintype N] [DecidableEq N]

/-- First draw the profile of plans independently, then play the chance moves.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §§4.2, 5.1. -/
noncomputable def mixedOutcome (μ : G.MixedProfile) : StdSimplex ℝ G.Leaf :=
  (independentProduct μ).iConvexComb G.outcome

/-- Probability of a terminal history as a sum over all pure plans.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §§4.2, 5.1. -/
theorem mixedOutcome_weights [Fintype G.Profile] (μ : G.MixedProfile) (z : G.Leaf) :
    (G.mixedOutcome μ).weights z =
      ∑ s : G.Profile, (∏ i, (μ i).weights (s i)) * (G.outcome s).weights z := by
  rw [mixedOutcome, weights_iConvexComb_apply, iConvexComb_eq_sum,
    Finsupp.sum_fintype _ _ (by simp)]
  rfl

/-- A profile of point masses leaves exactly the chance lottery of the pure plans. -/
@[simp]
theorem mixedOutcome_single (s : G.Profile) :
    G.mixedOutcome (fun i => .single (s i)) = G.outcome s := by
  ext z
  rw [mixedOutcome, weights_iConvexComb_apply, iConvexComb_independentProduct]
  simp [Fintype.piFinset_singleton]

/-- For any terminal utility, averaging over pure plans and then chance has
the same expectation as integration against the mixed terminal law. -/
theorem mixedOutcome_expectation (μ : G.MixedProfile) (f : G.Leaf → ℝ) :
    (G.mixedOutcome μ).iConvexComb f =
      ∑ s ∈ Fintype.piFinset (fun i => (μ i).weights.support),
        (∏ i, (μ i).weights (s i)) * (G.outcome s).iConvexComb f := by
  rw [mixedOutcome, ← iConvexComb_assoc, iConvexComb_independentProduct]

/-- The mixed extension pays the expected terminal payoff of the mixed profile.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §§4.2, 5.1. -/
theorem mixedExtension_payoff (μ : G.MixedProfile) (i : N) :
    G.toNormalForm.mixedExtension.payoff μ i =
      (G.mixedOutcome μ).iConvexComb fun z => G.tree.payoff z i := by
  rw [mixedOutcome_expectation]
  rfl

/-- With an enumeration of histories, the mixed payoff is a sum over leaves,
even when different histories yield equal utility. -/
theorem mixedExtension_payoff_eq_sum [Fintype G.Leaf] (μ : G.MixedProfile) (i : N) :
    G.toNormalForm.mixedExtension.payoff μ i =
      ∑ z : G.Leaf, (G.mixedOutcome μ).weights z * G.tree.payoff z i := by
  rw [G.mixedExtension_payoff, iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  rfl

/-- Equal terminal laws give the same payoff vector in the mixed extension. -/
theorem mixedExtension_payoff_eq_of_mixedOutcome_eq {μ ν : G.MixedProfile}
    (h : G.mixedOutcome μ = G.mixedOutcome ν) :
    G.toNormalForm.mixedExtension.payoff μ = G.toNormalForm.mixedExtension.payoff ν := by
  funext i
  rw [G.mixedExtension_payoff, G.mixedExtension_payoff, h]

/-- No unilateral replacement lottery improves the deviator's expected
terminal utility.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §5.1. -/
def IsMixedNashEquilibrium (μ : G.MixedProfile) : Prop :=
  ∀ i (p : MixedStrategy (G.Strategy i)),
    (G.mixedOutcome (Function.update μ i p)).iConvexComb (fun z => G.tree.payoff z i) ≤
      (G.mixedOutcome μ).iConvexComb (fun z => G.tree.payoff z i)

/-- Mixed Nash equilibria correspond under the normal-form reduction, without
a recall assumption.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §§4.2, 5.1. -/
theorem isMixedNashEquilibrium_iff (μ : G.MixedProfile) :
    G.IsMixedNashEquilibrium μ ↔ G.toNormalForm.mixedExtension.IsNashEquilibrium μ := by
  exact forall_congr' fun i => forall_congr' fun p =>
    iff_of_eq (congrArg₂ (· ≤ ·) (G.mixedExtension_payoff (Function.update μ i p) i)
      (G.mixedExtension_payoff μ i)).symm

/-- A mixed equilibrium is characterized by optimality of every pure plan
in each player's support, evaluated on the resulting terminal histories. -/
theorem isMixedNashEquilibrium_iff_support (μ : G.MixedProfile) :
    G.IsMixedNashEquilibrium μ ↔
      ∀ i, ∀ a ∈ (μ i).weights.support, ∀ b : G.Strategy i,
        (G.mixedOutcome (Function.update μ i (.single b))).iConvexComb
            (fun z => G.tree.payoff z i) ≤
          (G.mixedOutcome (Function.update μ i (.single a))).iConvexComb
            (fun z => G.tree.payoff z i) := by
  refine (G.isMixedNashEquilibrium_iff μ).trans
    ((G.toNormalForm.isNashEquilibrium_mixedExtension_iff μ).trans ?_)
  exact forall_congr' fun i => forall_congr' fun a => forall_congr' fun _ =>
    forall_congr' fun b => iff_of_eq (congrArg₂ (· ≤ ·)
      (G.mixedExtension_payoff (Function.update μ i (.single b)) i)
      (G.mixedExtension_payoff (Function.update μ i (.single a)) i))

/-- Embedding a pure profile by point masses preserves and reflects Nash equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Corollary 5.8. -/
theorem isMixedNashEquilibrium_single_iff (s : G.Profile) :
    G.IsMixedNashEquilibrium (fun i => .single (s i)) ↔ G.IsNashEquilibrium s := by
  have update (i : N) (a : G.Strategy i) :
      Function.update (fun j => (StdSimplex.single (R := ℝ) (s j))) i (.single a) =
        fun j => StdSimplex.single (R := ℝ) (Function.update s i a j) :=
    (funext (Function.apply_update (fun _ x => StdSimplex.single (R := ℝ) x) s i a)).symm
  rw [isMixedNashEquilibrium_iff_support, isNashEquilibrium_iff]
  simp only [StdSimplex.weights_single, Finsupp.support_single _ one_ne_zero,
    Finset.mem_singleton, forall_eq, update, Function.update_eq_self, mixedOutcome_single]
  rfl

end

end GameTheoryLib.ExtensiveGame
