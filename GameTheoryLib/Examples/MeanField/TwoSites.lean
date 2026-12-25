module

public import GameTheoryLib.MeanField.Potential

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
potential for all `c` and `κ`.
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

end

end GameTheoryLib.Examples.TwoSites
