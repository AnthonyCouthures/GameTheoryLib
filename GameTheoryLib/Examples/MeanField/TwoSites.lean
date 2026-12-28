module

public import GameTheoryLib.MeanField.BestReplyAveraging

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two sites

Everyone starts at the first site. At time `0` a player stays, or moves to the
other site at cost `c`. At time `1` a player pays `κ` times the share of the
population at the same site. For `0 ≤ c ≤ κ` the equilibria are the policies
that move a share `(1 - c / κ) / 2`. The rest of the policy is arbitrary,
because it concerns an empty site or the last action.

The payoffs are monotone for `κ ≥ 0`. For `κ > 0` the law of the last site is unique in
equilibrium, but the policy is not. If players like company, so that `κ < 0`, the payoffs
are not monotone, and both sites can attract the whole population. The game has a
potential for all `c` and `κ`. With `N` players, the equilibrium policy leaves a gain of
exactly `c (1 - c / κ) / (2 N)`.

For `c = 1 / 2` and `κ = 1`, two rounds of best-reply averaging from "nobody moves" give the
share `1 / 3`. With `N` players the best deviation then gains exactly `1 / 18 + 1 / (9 N)`.
-/

namespace GameTheoryLib.Examples.TwoSites

@[expose] public section

open Convexity MathlibExtras MeanFieldGame

/-- The sites are `false` and `true`, and the action `true` changes the site. -/
noncomputable def game (c κ : ℝ) : MeanFieldGame 1 Bool Bool where
  initial := .single false
  transition _ x a _ := .single (x ^^ a)
  payoff t x a ν := if t = 0 then (if a then -c else 0) else -κ * (stateLaw ν).weights x

variable {c κ : ℝ}

/-- The transitions do not depend on the population. -/
theorem isDecoupled : (game c κ).IsDecoupled := fun _ _ _ _ _ => rfl

/-- The share of the population that moves at time `0`. -/
noncomputable def share (π : Policy 1 Bool Bool) : ℝ := (π 0 false).weights true

/-- The share is nonnegative. -/
theorem share_nonneg (π : Policy 1 Bool Bool) : 0 ≤ share π := (π 0 false).weights_nonneg _

private theorem weights_false (p : StdSimplex ℝ Bool) : p.weights false = 1 - p.weights true := by
  have h := p.total_of_fintype
  rw [Fintype.sum_bool] at h
  linarith

private theorem average (p : StdSimplex ℝ Bool) (f : Bool → ℝ) :
    p.iConvexComb f = (1 - p.weights true) * f false + p.weights true * f true := by
  rw [← weights_false]
  simp [iConvexComb_eq_sum, Finsupp.sum_fintype, add_comm]

/-- The share is at most one. -/
theorem share_le_one (π : Policy 1 Bool Bool) : share π ≤ 1 := by
  have h := (π 0 false).weights_nonneg false
  rw [weights_false] at h
  exact sub_nonneg.mp h

/-- After the move, the law of the sites is the first mixed action. -/
theorem nextState_flow (π : Policy 1 Bool Bool) :
    (game c κ).nextState 0 ((game c κ).flow π 0) ((game c κ).flow π 0) = π 0 false := by
  simp only [flow_zero, nextState, game, iConvexComb_joint, iConvexComb_single, Bool.false_xor,
    StdSimplex.iConvexComb_single]

/-- The payoff of a player who moves with probability `share π'` while the
population uses `π`. -/
theorem value_occupation (π π' : Policy 1 Bool Bool) :
    (game c κ).value ((game c κ).flow π) ((game c κ).occupation π' ((game c κ).flow π)) =
      -c * share π' - κ * ((1 - share π') * (1 - share π) + share π' * share π) := by
  have h1 : (game c κ).flow π 1 = joint (π 0 false) (π 1) := by
    rw [← nextState_flow (c := c) (κ := κ) π]
    exact flow_succ 0
  have h2 : (game c κ).flow π' 1 = joint (π' 0 false) (π' 1) := by
    rw [← nextState_flow (c := c) (κ := κ) π']
    exact flow_succ 0
  rw [isDecoupled.occupation_eq, value, Fin.sum_univ_two, h1, h2, flow_zero]
  simp only [game, iConvexComb_joint, iConvexComb_single, stateLaw_joint, iConvexComb_const,
    ite_true, one_ne_zero, ite_false, average, weights_false, Bool.false_eq_true, share]
  ring

/-- The gain of a player who moves with probability `share π'` over the common policy. -/
theorem value_sub_value (π π' : Policy 1 Bool Bool) :
    (game c κ).value ((game c κ).flow π) ((game c κ).occupation π' ((game c κ).flow π)) -
      (game c κ).value ((game c κ).flow π) ((game c κ).flow π) =
        (share π' - share π) * (κ * (1 - 2 * share π) - c) := by
  have hflow := value_occupation (c := c) (κ := κ) π π
  rw [occupation_flow] at hflow
  rw [hflow, value_occupation]
  ring

/-- A policy is an equilibrium exactly when a share `(1 - c / κ) / 2` moves. The
other entries of the policy do not matter. -/
theorem isEquilibrium_iff (hc : 0 ≤ c) (hcκ : c ≤ κ) (hκ : 0 < κ) (π : Policy 1 Bool Bool) :
    (game c κ).IsEquilibrium π ↔ share π = (1 - c / κ) / 2 := by
  have hiff : share π = (1 - c / κ) / 2 ↔ κ * (1 - 2 * share π) - c = 0 := by
    constructor
    · intro h
      rw [h]
      field_simp
      ring
    · intro h
      field_simp
      linarith
  rw [hiff]
  constructor
  · intro h
    have hstay := h fun _ _ => .single false
    have hmove := h fun _ _ => .single true
    rw [← sub_nonpos, value_sub_value] at hstay hmove
    simp only [share, StdSimplex.weights_single, Finsupp.single_apply] at hstay hmove
    change (0 - share π) * _ ≤ 0 at hstay
    change (1 - share π) * _ ≤ 0 at hmove
    rcases lt_trichotomy (κ * (1 - 2 * share π) - c) 0 with hlt | heq | hgt
    · have : share π ≤ 0 := by
        by_contra! hpos
        exact absurd hstay (not_le.mpr (mul_pos_of_neg_of_neg (by linarith) hlt))
      have h0 : share π = 0 := le_antisymm this (share_nonneg π)
      rw [h0] at hlt
      linarith
    · exact heq
    · have : 1 ≤ share π := by
        by_contra! hlt
        exact absurd hmove (not_le.mpr (mul_pos (by linarith) hgt))
      have h1 : share π = 1 := le_antisymm (share_le_one π) this
      rw [h1] at hgt
      linarith
  · intro h π'
    rw [← sub_nonpos, value_sub_value, h, mul_zero]

/-- The equilibrium share is a probability, so an equilibrium exists. -/
theorem exists_isEquilibrium (hc : 0 ≤ c) (hcκ : c ≤ κ) (hκ : 0 < κ) :
    ∃ π, (game c κ).IsEquilibrium π := by
  have h0 : 0 ≤ c / κ := div_nonneg hc hκ.le
  have h1 : c / κ ≤ 1 := (div_le_one hκ).mpr hcκ
  refine ⟨fun _ _ => .duple true false (s := (1 - c / κ) / 2) (t := (1 + c / κ) / 2)
    (by linarith) (by linarith) (by ring), (isEquilibrium_iff hc hcκ hκ _).mpr ?_⟩
  simp [share, StdSimplex.duple]

/-- At time `1`, the cross gain is a negative square for `κ > 0`. It only depends on the
state laws. -/
theorem crossGain_one (ν ν' : StdSimplex ℝ (Bool × Bool)) : (game c κ).crossGain 1 ν ν' =
    -(2 * κ) * ((stateLaw ν).weights true - (stateLaw ν').weights true) ^ 2 := by
  have hmap (p : StdSimplex ℝ (Bool × Bool)) (f : Bool → ℝ) :
      (p.iConvexComb fun z => f z.1) = (stateLaw p).iConvexComb f := by
    rw [stateLaw, iConvexComb_map]
  simp only [crossGain, game, one_ne_zero, ite_false]
  rw [hmap ν fun x => -κ * (stateLaw ν).weights x - -κ * (stateLaw ν').weights x,
    hmap ν' fun x => -κ * (stateLaw ν).weights x - -κ * (stateLaw ν').weights x,
    average, average, weights_false, weights_false]
  ring

/-- Crowding costs are monotone. -/
theorem isMonotone (hκ : 0 ≤ κ) : (game c κ).IsMonotone := by
  intro t ν ν'
  fin_cases t
  · simp [crossGain, game]
  · exact (crossGain_one ν ν').trans_le
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))

/-- At time `1`, the cross gain is strict in the state law. It is not strict in the joint
law, because the payoff ignores the last action. -/
theorem isStrictAt_one (hκ : 0 < κ) : (game c κ).IsStrictAt 1 stateLaw := by
  intro ν ν' hne
  rw [crossGain_one]
  refine mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr fun h => hne ?_))
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun x => ?_)
  cases x
  · rw [weights_false, weights_false, h]
  · exact h

/-- The potential: minus the moving costs at time `0`, and minus half the crowding cost
of the whole population at time `1`. It is not minus the total cost, which has no factor
one half. -/
noncomputable def potential (c κ : ℝ) (t : Fin 2) (ν : StdSimplex ℝ (Bool × Bool)) : ℝ :=
  if t = 0 then ν.iConvexComb fun z => if z.2 then -c else 0
  else -κ / 2 * ((1 - (stateLaw ν).weights true) ^ 2 + (stateLaw ν).weights true ^ 2)

/-- The state laws are affine along a mixture. -/
private theorem stateLaw_mix (ν ν' : StdSimplex ℝ (Bool × Bool)) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : (stateLaw (mix ν ν' s)).weights true =
      (stateLaw ν).weights true + s * ((stateLaw ν').weights true - (stateLaw ν).weights true) := by
  simp only [stateLaw_weights, eventWeight, iConvexComb_mix _ _ hs]
  ring

/-- The two-site game has a potential. -/
theorem isPotential : (game c κ).IsPotential (potential c κ) := by
  intro t ν ν'
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  fin_cases t
  · let f : Bool × Bool → ℝ := fun z => if z.2 then -c else 0
    have hd : HasDerivAt (fun s : ℝ => ν.iConvexComb f + s * (ν'.iConvexComb f - ν.iConvexComb f))
        (ν'.iConvexComb f - ν.iConvexComb f) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
        (ν'.iConvexComb f - ν.iConvexComb f)).const_add (ν.iConvexComb f)
    refine hd.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) h0
    change (mix ν ν' s).iConvexComb f = _
    rw [iConvexComb_mix _ _ hs]
    ring
  · let p := (stateLaw ν).weights true
    let q := (stateLaw ν').weights true
    have hgain : (game c κ).lawGain 1 ν ν' = -κ * ((q - p) * (2 * p - 1)) := by
      have hmap (m : StdSimplex ℝ (Bool × Bool)) (f : Bool → ℝ) :
          (m.iConvexComb fun z => f z.1) = (stateLaw m).iConvexComb f := by
        rw [stateLaw, iConvexComb_map]
      simp only [lawGain, game, one_ne_zero, ite_false]
      rw [hmap ν' fun x => -κ * (stateLaw ν).weights x, hmap ν fun x => -κ * (stateLaw ν).weights x,
        average, average, weights_false]
      ring
    have hu : HasDerivAt (fun s : ℝ => p + s * (q - p)) (q - p) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (q - p)).const_add p
    have hd : HasDerivAt (fun s : ℝ => -κ / 2 * ((1 - (p + s * (q - p))) ^ 2 +
        (p + s * (q - p)) ^ 2)) (-κ * ((q - p) * (2 * p - 1))) 0 := by
      refine ((((hu.const_sub 1).pow 2).add (hu.pow 2)).const_mul (-κ / 2)).congr_deriv ?_
      norm_num
      ring
    change HasDerivWithinAt _ ((game c κ).lawGain 1 ν ν') _ _
    rw [hgain]
    refine hd.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) h0
    change -κ / 2 * _ = _
    rw [stateLaw_mix ν ν' hs]

/-- The potential is concave if players avoid crowds. -/
theorem isConcaveOnSimplex_potential (hκ : 0 ≤ κ) (t : Fin 2) :
    IsConcaveOnSimplex (potential c κ t) := by
  intro ν ν' s hs
  fin_cases t
  · exact (iConvexComb_mix ν ν' hs _).ge
  · change (1 - s) * (-κ / 2 * _) + s * (-κ / 2 * _) ≤ -κ / 2 * _
    rw [stateLaw_mix ν ν' hs]
    have := mul_nonneg (mul_nonneg hκ (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)))
      (sq_nonneg ((stateLaw ν').weights true - (stateLaw ν).weights true))
    linarith

/-- Without monotone payoffs, uniqueness fails. If players like company and moving is free,
it is an equilibrium that everyone stays, and also that everyone moves. -/
theorem isEquilibrium_stay_and_move (hκ : κ < 0) :
    (game 0 κ).IsEquilibrium (fun _ _ => .single false) ∧
      (game 0 κ).IsEquilibrium fun _ _ => .single true := by
  constructor <;> intro π' <;> rw [← sub_nonpos, value_sub_value]
  · have h0 : share (fun _ _ => .single false) = 0 := by simp [share]
    rw [h0]
    linarith [mul_nonpos_of_nonneg_of_nonpos (share_nonneg π') hκ.le]
  · have h1 : share (fun _ _ => .single true) = 1 := by simp [share]
    rw [h1]
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (share_le_one π')) hκ.le]

/-- The payoffs are Lipschitz in the law of the sites. -/
theorem isPayoffLipschitz (hκ : 0 ≤ κ) : (game c κ).IsPayoffLipschitz Prod.fst κ := by
  intro t x a ν ν'
  by_cases ht : t = 0
  · simpa [game, ht] using mul_nonneg hκ (l1Dist_nonneg _ _)
  · simp only [game, ht, ite_false]
    rw [← mul_sub, abs_mul, abs_neg, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun y => |(stateLaw ν).weights y - (stateLaw ν').weights y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x)) hκ

/-- With `N` players who all use `π`, a player who moves with probability `q'` instead of
`q = share π` gains `(q' - q)` times a slope. With weight `1 / N` players meet themselves, and
moving then only costs `c`. Otherwise the slope is the one of the mean field game. If the slope is
not positive, the best deviation is to stay. -/
theorem isApproxNashEquilibrium_iff_of_nonpos {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {π : Policy 1 Bool Bool} {ε : ℝ}
    (hslope : (1 - (Fintype.card ι : ℝ)⁻¹) * (κ * (1 - 2 * share π) - c) -
      (Fintype.card ι : ℝ)⁻¹ * c ≤ 0) :
    ((game c κ).withHistory.finiteGame ι).IsApproxNashEquilibrium ε (fun _ => π.ignoreHistory) ↔
      -share π * ((1 - (Fintype.card ι : ℝ)⁻¹) * (κ * (1 - 2 * share π) - c) -
        (Fintype.card ι : ℝ)⁻¹ * c) ≤ ε := by
  let C (t : Fin 2) (x a : Bool) (w : Bool × Bool) : ℝ :=
    if t = 0 then (if a then -c else 0) else if w.1 = x then -κ else 0
  have hC (t x a ν) : (game c κ).payoff t x a ν = ν.iConvexComb (C t x a) := by
    by_cases ht : t = 0
    · simp only [C, game, ht, ite_true]
      exact (iConvexComb_const ν _).symm
    · have h (w : Bool × Bool) : C t x a w = -κ * (StdSimplex.single w.1).weights x := by
        simp [C, ht, Finsupp.single_apply]
      simp only [game, ht, ite_false, h]
      rw [iConvexComb_const_mul, ← iConvexComb_weights_single, stateLaw, iConvexComb_map]
  -- The payoff against the common policy, for a deviation with the flow of `π'`.
  have hpay (σ : ι → Policy 1 (Bool × List (Bool × Bool)) Bool) (i : ι)
      (hσ : ∀ j ≠ i, σ j = π.ignoreHistory) (π' : Policy 1 Bool Bool)
      (hπ' : (game c κ).occupation π' ((game c κ).flow π) =
        fun t => ((game c κ).withHistory.flow (σ i) t).map current) :
      ((game c κ).withHistory.finiteGame ι).payoff σ i =
        ((game c κ).withHistory.finiteGame ι).payoff (fun _ => π.ignoreHistory) i +
          (share π' - share π) * ((1 - (Fintype.card ι : ℝ)⁻¹) * (κ * (1 - 2 * share π) - c) -
            (Fintype.card ι : ℝ)⁻¹ * c) := by
    have hdiag (π' : Policy 1 Bool Bool) :
        (∑ t, ((game c κ).occupation π' ((game c κ).flow π) t).iConvexComb
          fun w => C t w.1 w.2 w) = -c * share π' - κ := by
      rw [Fin.sum_univ_two, occupation_zero]
      have h1 (m : StdSimplex ℝ (Bool × Bool)) :
          (m.iConvexComb fun w => C 1 w.1 w.2 w) = -κ := by
        simp only [C, one_ne_zero, ite_false, ite_true]
        exact iConvexComb_const m _
      rw [h1, game, iConvexComb_joint, iConvexComb_single, average]
      simp only [C, ite_true, Bool.false_eq_true, ite_false, share]
      ring
    have hself : (game c κ).occupation π ((game c κ).flow π) =
        fun t => ((game c κ).withHistory.flow π.ignoreHistory t).map current := by
      rw [occupation_flow]
      exact funext fun t => (flow_ignoreHistory t).symm
    have hgain := value_sub_value (c := c) (κ := κ) π π'
    rw [sub_eq_iff_eq_add] at hgain
    rw [isDecoupled.payoff_of_affine hC σ i hσ,
      isDecoupled.payoff_of_affine hC (fun _ => π.ignoreHistory) i fun _ _ => rfl]
    simp only [← congrFun hπ', ← congrFun hself]
    rw [hdiag, hdiag]
    simp only [occupation_flow]
    rw [show (fun t => (game c κ).occupation π' ((game c κ).flow π) t) =
      (game c κ).occupation π' ((game c κ).flow π) from rfl, hgain]
    ring
  constructor
  · intro h
    let i : ι := Classical.arbitrary ι
    let stay : Policy 1 Bool Bool := fun _ _ => .single false
    have hdev := h i stay.ignoreHistory
    have hstay : share stay = 0 := by simp [share, stay]
    have := hpay (Function.update (fun _ => π.ignoreHistory) i stay.ignoreHistory) i
      (fun j hj => Function.update_of_ne hj _ _) stay (by
        rw [Function.update_self, isDecoupled.occupation_eq]
        exact funext fun t => (flow_ignoreHistory t).symm)
    rw [hstay, zero_sub] at this
    exact (add_le_add_iff_left _).mp (this.symm.trans_le hdev)
  · intro h i (ρ : Policy 1 (Bool × List (Bool × Bool)) Bool)
    obtain ⟨π', hπ'⟩ := mem_feasibleFlows_iff.mp
      (isDecoupled.map_current_mem_feasibleFlows ρ ((game c κ).flow π))
    have := hpay (Function.update (fun _ => π.ignoreHistory) i ρ) i
      (fun j hj => Function.update_of_ne hj _ _) π' (by rw [Function.update_self]; exact hπ')
    refine this.trans_le ((add_le_add_iff_left _).mpr (le_trans ?_ h))
    exact mul_le_mul_of_nonpos_right (by linarith [share_nonneg π']) hslope

/-- With `N` players, the equilibrium policy of the mean field game is an `ε`-Nash equilibrium
exactly for `ε ≥ c (1 - c / κ) / (2 N)`. For `0 < c < κ` this has order `1 / N`, as in the
general bound for affine payoffs. The best deviation is to stay, because a player who moves
adds to the crowd at the other site. -/
theorem isApproxNashEquilibrium_iff {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hc : 0 ≤ c) (hcκ : c ≤ κ) (hκ : 0 < κ) {π : Policy 1 Bool Bool}
    (hπ : (game c κ).IsEquilibrium π) {ε : ℝ} :
    ((game c κ).withHistory.finiteGame ι).IsApproxNashEquilibrium ε (fun _ => π.ignoreHistory) ↔
      c * ((1 - c / κ) / 2) / Fintype.card ι ≤ ε := by
  have hzero : κ * (1 - 2 * share π) - c = 0 := by
    rw [(isEquilibrium_iff hc hcκ hκ π).mp hπ]
    field_simp
    ring
  have hN : 0 ≤ (Fintype.card ι : ℝ)⁻¹ * c := mul_nonneg (by positivity) hc
  rw [isApproxNashEquilibrium_iff_of_nonpos (by rw [hzero]; linarith), hzero,
    ← (isEquilibrium_iff hc hcκ hκ π).mp hπ]
  refine iff_of_eq (congrArg (· ≤ ε) ?_)
  ring

/-- Averaging mixes the shares. -/
theorem share_succ {γ : ℕ → ℝ} {π β : ℕ → Policy 1 Bool Bool}
    (h : (game c κ).IsBestReplyRun γ π β) {k : ℕ} (hγ : γ k ∈ Set.Icc (0 : ℝ) 1) :
    share (π (k + 1)) = (1 - γ k) * share (π k) + γ k * share (β k) := by
  have hshare (π : Policy 1 Bool Bool) :
      ((game c κ).flow π 0).weights (false, true) = share π := by
    rw [flow_zero, joint_weights]
    simp [game, share]
  have h0 := congrArg (fun p => p.weights (false, true)) (h.average k 0)
  rwa [weights_mix _ _ hγ, isDecoupled.occupation_eq, hshare, hshare, hshare] at h0

/-- Let `c = 1 / 2` and `κ = 1`, let nobody move at the start, and give the best reply of round `k`
the weight `2 / (k + 2)`. In round `0` everyone should move and in round `1` nobody, so in round
`2` a third of the population moves. The equilibrium share is a quarter. -/
theorem share_two_rounds {γ : ℕ → ℝ} {π β : ℕ → Policy 1 Bool Bool}
    (h : (game (1 / 2) 1).IsBestReplyRun γ π β) (hγ : ∀ k, γ k = 2 / (k + 2))
    (h0 : share (π 0) = 0) : share (π 2) = 1 / 3 := by
  have hreply (k : ℕ) (π' : Policy 1 Bool Bool) :
      (share π' - share (β k)) * (1 * (1 - 2 * share (π k)) - 1 / 2) ≤ 0 := by
    have h1 := value_sub_value (c := 1 / 2) (κ := 1) (π k) π'
    have h2 := value_sub_value (c := 1 / 2) (κ := 1) (π k) (β k)
    linarith [h.best_reply k π']
  have hγ0 : γ 0 = 1 := by norm_num [hγ]
  have hγ1 : γ 1 = 2 / 3 := by norm_num [hγ]
  have hβ0 : share (β 0) = 1 := by
    have h1 := hreply 0 fun _ _ => .single true
    have hmove : share (fun _ _ => .single true) = 1 := by simp [share]
    rw [h0, hmove] at h1
    linarith [share_le_one (β 0)]
  have h1 : share (π 1) = 1 := by
    rw [share_succ h (by rw [hγ0]; norm_num), hγ0, hβ0]
    norm_num
  have hβ1 : share (β 1) = 0 := by
    have h2 := hreply 1 fun _ _ => .single false
    have hstay : share (fun _ _ => .single false) = 0 := by simp [share]
    rw [h1, hstay] at h2
    linarith [share_nonneg (β 1)]
  rw [share_succ h (by rw [hγ1]; norm_num), hγ1, h1, hβ1]
  norm_num

/-- After these two rounds, the best deviation with `N` players gains exactly
`1 / 18 + 1 / (9 N)`. The first term is the error of the computation, and the second one comes
from the finite population. -/
theorem isApproxNashEquilibrium_two_rounds_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {γ : ℕ → ℝ} {π β : ℕ → Policy 1 Bool Bool}
    (h : (game (1 / 2) 1).IsBestReplyRun γ π β) (hγ : ∀ k, γ k = 2 / (k + 2))
    (h0 : share (π 0) = 0) {ε : ℝ} :
    ((game (1 / 2) 1).withHistory.finiteGame ι).IsApproxNashEquilibrium ε
      (fun _ => (π 2).ignoreHistory) ↔ 1 / 18 + 1 / (9 * Fintype.card ι) ≤ ε := by
  have hpos : (0 : ℝ) ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  have hshare := share_two_rounds h hγ h0
  rw [isApproxNashEquilibrium_iff_of_nonpos (by rw [hshare]; linarith), hshare]
  refine iff_of_eq (congrArg (· ≤ ε) ?_)
  rw [← div_div, div_eq_mul_inv _ (Fintype.card ι : ℝ)]
  ring

end

end GameTheoryLib.Examples.TwoSites
