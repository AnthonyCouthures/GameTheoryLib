module

public import GameTheoryLib.MeanField.Defs

import Mathlib.Algebra.BigOperators.Fin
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
-/

namespace GameTheoryLib.Examples.TwoSites

@[expose] public section

open Convexity MeanFieldGame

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

private theorem weights_false (p : MixedStrategy Bool) : p.weights false = 1 - p.weights true := by
  have h := p.total_of_fintype
  rw [Fintype.sum_bool] at h
  linarith

private theorem average (p : MixedStrategy Bool) (f : Bool → ℝ) :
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

end

end GameTheoryLib.Examples.TwoSites
