module

public import GameTheoryLib.Repeated.Discounted.PureMinmax
public import GameTheoryLib.NormalForm.ZeroSum.Minimax

import Mathlib.Data.Fintype.Lattice
import Mathlib.Analysis.Convex.Combination
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Order.Compact

/-!
# Independent mixed minmax

Opponents choose separate mixed actions. Their marginal parameter space
is convex, but its image as independent joint laws need not be convex.
With two or more opponents a private correlating device can thus reduce
the value. For a single opponent the usual zero-sum minimax theorem applies.
-/

namespace GameTheoryLib.StrategicGame

public section

open MathlibExtras Convexity

variable {N : Type*} [Fintype N] [DecidableEq N] (S : StrategicGame N ℝ)

/-- Minimize the player's best-response payoff over independent mixtures.
The player's own coordinate is overwritten. Pure replies suffice by linearity.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (2.7.1). -/
@[expose] noncomputable def mixedMinmax (i : N) : ℝ := S.mixedExtension.pureMinmax i

/-- Feasible payoffs weakly above the independent mixed minmax vector, denoted by `F*`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §8.1. -/
@[expose] def weakMixedIR : Set (N → ℝ) :=
  {v ∈ S.feasiblePayoffs | ∀ i, S.mixedMinmax i ≤ v i}

/-- Feasible payoffs strictly above the independent mixed minmax vector. -/
@[expose] def mixedIR : Set (N → ℝ) :=
  {v ∈ S.feasiblePayoffs | ∀ i, S.mixedMinmax i < v i}

/-- A punishment that attains the minmax and uses a pure best reply for its target. -/
structure IsMixedMinmax (i : N) (α : S.mixedExtension.Profile) : Prop where
  /-- The target plays a single action. -/
  pure : ∃ x, α i = .single x
  /-- Expected payoff at that action. -/
  payoff_eq : S.expectedPayoff α i = S.mixedMinmax i
  /-- No other action does better. -/
  best : ∀ x, S.expectedPayoff (deviate α i (.single x)) i ≤ S.mixedMinmax i

variable [∀ j, Finite (S.strategy j)]

/-- Expected payoffs are continuous in all marginal distributions jointly. -/
theorem continuous_expectedPayoff : Continuous S.expectedPayoff := by
  let (j : N) := Fintype.ofFinite (S.strategy j)
  refine continuous_pi fun i => ?_
  simp_rw [expectedPayoff_eq_sum]
  fun_prop

/-- Independent mixing gives a feasible vector of expected stage payoffs. -/
theorem expectedPayoff_mem_feasiblePayoffs (α : S.mixedExtension.Profile) :
    S.expectedPayoff α ∈ S.feasiblePayoffs := by
  let (j : N) := Fintype.ofFinite (S.strategy j)
  let p := independentProduct α
  refine mem_convexHull_of_exists_fintype p.weights S.payoff p.weights_nonneg
    p.total_of_fintype (fun a => ⟨a, rfl⟩) ?_
  funext i
  rw [expectedPayoff_eq_sum, Finset.sum_apply]
  rfl

omit [∀ j, Finite (S.strategy j)] in
private theorem expectedPayoff_le_of_pure {i : N} (α : S.mixedExtension.Profile) {b : ℝ}
    (h : ∀ x, S.expectedPayoff (deviate α i (.single x)) i ≤ b)
    (p : MixedStrategy (S.strategy i)) : S.expectedPayoff (deviate α i p) i ≤ b := by
  rw [expectedPayoff_update]
  exact (iConvexComb_mono (g := fun _ => b) fun x _ => h x).trans_eq (iConvexComb_const _ _)

omit [∀ j, Finite (S.strategy j)] in
/-- Minmax in the mixed extension allows the target to mix among best replies.
Testing pure deviations suffices even when the action sets are infinite. -/
theorem isPureMinmax_mixedExtension_iff (i : N) (α : S.mixedExtension.Profile) :
    S.mixedExtension.IsPureMinmax i α ↔ S.expectedPayoff α i = S.mixedMinmax i ∧
      ∀ a, S.expectedPayoff (deviate α i (.single a)) i ≤ S.mixedMinmax i := by
  rw [IsPureMinmax, IsBestResponse, deviate_eq_self]
  constructor
  · rintro ⟨hb, he⟩
    exact ⟨he, fun a => (hb (.single a)).trans_eq he⟩
  · rintro ⟨he, hb⟩
    exact ⟨fun p => (S.expectedPayoff_le_of_pure α hb p).trans_eq he.symm, he⟩

/-- The infimum of pure-reply maxima over full mixed profiles. -/
theorem mixedMinmax_eq (i : N) :
    S.mixedMinmax i = ⨅ α : S.mixedExtension.Profile, ⨆ x : S.strategy i,
      S.expectedPayoff (deviate α i (.single x)) i := by
  unfold mixedMinmax pureMinmax
  apply iInf_congr
  intro α
  have : Nonempty (S.strategy i) := (α i).nonempty
  have : Nonempty (MixedStrategy (S.strategy i)) := ⟨α i⟩
  apply le_antisymm
  · refine ciSup_le (S.expectedPayoff_le_of_pure α fun x => ?_)
    exact le_ciSup (Set.finite_range (fun y : S.strategy i =>
      S.expectedPayoff (deviate α i (.single y)) i)).bddAbove x
  · obtain ⟨M, hM⟩ := S.mixedExtension.boundedPayoff_of_continuous S.continuous_expectedPayoff i
    exact ciSup_le fun x => le_ciSup ⟨M, Set.forall_mem_range.mpr fun p =>
      (abs_le.mp (hM (deviate α i p))).2⟩ (.single x)

/-- A bound on pure responses to one profile bounds the mixed minmax. -/
theorem mixedMinmax_le {i : N} (α : S.mixedExtension.Profile) {b : ℝ}
    (h : ∀ x, S.expectedPayoff (deviate α i (.single x)) i ≤ b) : S.mixedMinmax i ≤ b :=
  pureMinmax_le (S.mixedExtension.boundedPayoff_of_continuous S.continuous_expectedPayoff i)
    α (S.expectedPayoff_le_of_pure α h)

variable [∀ j, Nonempty (S.strategy j)]

/-- Finite nonempty actions give an independent minmax with a pure best reply.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.7.1. -/
theorem exists_isMixedMinmax (i : N) : ∃ α, S.IsMixedMinmax i α := by
  have : Nonempty S.mixedExtension.Profile := ⟨fun j => .single (Classical.arbitrary _)⟩
  obtain ⟨α, hα⟩ := exists_isPureMinmax (S := S.mixedExtension) S.continuous_expectedPayoff i
  obtain ⟨he, hu⟩ := (S.isPureMinmax_mixedExtension_iff i α).mp hα
  obtain ⟨x, hx⟩ := (α i).support_weights_nonempty
  have h := (S.isBestResponse_mixedExtension_iff α i (α i)).mp hα.1 x hx
  refine ⟨deviate α i (.single x), ⟨x, by simp⟩, le_antisymm (hu x) ?_, ?_⟩
  · have hl := S.expectedPayoff_le_of_pure α h (α i)
    rw [deviate_eq_self] at hl
    exact he.symm.trans_le hl
  · intro y
    simpa only [deviate, Function.update_idem] using hu y

/-- A pure reply guaranteeing a lower bound against each profile gives a
lower bound on independent mixed minmax. -/
theorem le_mixedMinmax {i : N} {b : ℝ} (h : ∀ α : S.mixedExtension.Profile,
    ∃ x, b ≤ S.expectedPayoff (deviate α i (.single x)) i) : b ≤ S.mixedMinmax i := by
  obtain ⟨α, ha⟩ := S.exists_isMixedMinmax i
  obtain ⟨x, hx⟩ := h α
  exact hx.trans (ha.best x)

/-- Allowing opponents to mix can only decrease the minmax. -/
theorem mixedMinmax_le_pureMinmax (i : N) : S.mixedMinmax i ≤ S.pureMinmax i := by
  apply le_pureMinmax (S.boundedPayoff_of_finite i)
  intro a
  obtain ⟨x, hx⟩ := Finite.exists_max fun y : S.strategy i => S.payoff (deviate a i y) i
  refine ⟨x, S.mixedMinmax_le (fun j => .single (a j)) fun y => ?_⟩
  have he : deviate (G := S.mixedExtension) (fun j => .single (a j)) i (.single y) =
      fun j => .single (deviate a i y j) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  rw [he, expectedPayoff_single]
  exact hx y

/-- Player `j` minimizes the payoff that `i` maximizes. When this pair exhausts
the players, the reference profile disappears after the two updates. -/
@[expose] def securityGame (a : S.Profile) (i j : N) :
    ZeroSumGame (S.strategy j) (S.strategy i) ℝ :=
  ⟨fun y x => S.payoff (deviate (deviate a j y) i x) i⟩

variable (a : S.Profile) {i j : N}

omit [∀ j, Finite (S.strategy j)] [∀ j, Nonempty (S.strategy j)] in
/-- In a two-player game only the opponent's marginal affects the reply problem. -/
theorem expectedPayoff_eq_securityGame (h : ∀ k, k = i ∨ k = j) (α : S.mixedExtension.Profile)
    (q : MixedStrategy (S.strategy i)) :
    S.expectedPayoff (deviate α i q) i = (S.securityGame a i j).expectedCost (α j) q := by
  rw [expectedPayoff_update, ZeroSumGame.expectedCost_eq_iConvexComb_right]
  refine iConvexComb_congr fun x _ => ?_
  rw [← iConvexComb_independentProduct_deviate, ← iConvexComb_independentProduct_resample α j]
  refine iConvexComb_congr fun y _ => ?_
  refine (iConvexComb_congr (g := fun _ => (S.securityGame a i j).cost y x) ?_).trans
    (iConvexComb_const _ _)
  intro b _
  change S.payoff (deviate (deviate b j y) i x) i = S.payoff (deviate (deviate a j y) i x) i
  congr 1
  funext k
  rcases h k with hk | hk <;> subst k
  · simp
  · by_cases he : j = i
    · subst j
      simp
    · simp [he]

/-- A mixed saddle of the two-player security game computes the independent minmax. -/
theorem mixedMinmax_eq_of_saddle (h : ∀ k, k = i ∨ k = j)
    {p : MixedStrategy (S.strategy j)} {q : MixedStrategy (S.strategy i)}
    (hs : (S.securityGame a i j).mixedExtension.IsSaddlePoint p q) :
    S.mixedMinmax i = (S.securityGame a i j).expectedCost p q := by
  obtain ⟨α, ha⟩ := S.exists_isMixedMinmax i
  apply le_antisymm
  · apply S.mixedMinmax_le (deviate α j p)
    intro x
    rw [S.expectedPayoff_eq_securityGame a h, deviate_self]
    exact hs p (.single x)
  · have hb := S.expectedPayoff_le_of_pure α ha.best q
    rw [S.expectedPayoff_eq_securityGame a h] at hb
    exact (hs (α j) q).trans hb

/-- Two-player independent minmax equals the player's mixed security value.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §2.7.1. -/
theorem mixedMinmax_eq_maxmin (h : ∀ k, k = i ∨ k = j) :
    S.mixedMinmax i = ⨆ q, ⨅ p, (S.securityGame a i j).expectedCost p q := by
  let Z := S.securityGame a i j
  obtain ⟨p, q, hs⟩ := Z.exists_mixed_saddlePoint
  rw [Z.mixed_minimax, (Z.mixed_values_eq hs).2]
  exact S.mixedMinmax_eq_of_saddle a h hs

end

end GameTheoryLib.StrategicGame
