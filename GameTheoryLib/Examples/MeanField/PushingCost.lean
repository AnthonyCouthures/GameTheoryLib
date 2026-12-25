module

public import GameTheoryLib.MeanField.Potential

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A potential maximizer that is not an equilibrium

At time `0` each player can push at cost `2 / 5`. The state at time `1` is good
with probability equal to the share of players who push, and a good state pays
one. The payoffs have a potential, and it is largest when everyone pushes. But a
single player does not change the transition, so stopping saves `2 / 5`. Only
the policies under which nobody pushes are equilibria. Transitions here depend on
the population, which the theorem on potential games excludes.
-/

namespace GameTheoryLib.Examples.PushingCost

@[expose] public section

open Convexity MathlibExtras MeanFieldGame

/-- The states are `false` (bad) and `true` (good). The action `true` pushes. The next
state has the law of the actions in the population. -/
noncomputable def game : MeanFieldGame 1 Bool Bool where
  initial := .single false
  transition _ _ _ ν := ν.map Prod.snd
  payoff t x a _ := if t = 0 then (if a then -(2 / 5) else 0) else if x then 1 else 0

/-- The share of the population that pushes at time `0`. -/
noncomputable def share (π : Policy 1 Bool Bool) : ℝ := (π 0 false).weights true

/-- The payoffs do not depend on the population, so their averages are a potential. -/
noncomputable def potential (t : Fin 2) (ν : StdSimplex ℝ (Bool × Bool)) : ℝ :=
  ν.iConvexComb fun z => game.payoff t z.1 z.2 ν

/-- The game has a potential. -/
theorem isPotential : game.IsPotential potential := by
  intro t ν ν'
  let f : Bool × Bool → ℝ := fun z => game.payoff t z.1 z.2 ν
  have hd : HasDerivAt (fun s : ℝ => ν.iConvexComb f + s * (ν'.iConvexComb f - ν.iConvexComb f))
      (ν'.iConvexComb f - ν.iConvexComb f) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const
      (ν'.iConvexComb f - ν.iConvexComb f)).const_add (ν.iConvexComb f)
  refine hd.hasDerivWithinAt.congr_of_mem (fun s hs => ?_) (Set.left_mem_Icc.mpr zero_le_one)
  change (mix ν ν' s).iConvexComb f = _
  rw [iConvexComb_mix _ _ hs]
  ring

private theorem average (p : StdSimplex ℝ Bool) (f : Bool → ℝ) :
    p.iConvexComb f = (1 - p.weights true) * f false + p.weights true * f true := by
  have h := p.total_of_fintype
  rw [Fintype.sum_bool] at h
  rw [show 1 - p.weights true = p.weights false by linarith]
  simp [iConvexComb_eq_sum, Finsupp.sum_fintype, add_comm]

private theorem snd_joint (π : Policy 1 Bool Bool) :
    (joint (.single false) (π 0)).map Prod.snd = π 0 false := by
  rw [joint, iConvexComb_single, StdSimplex.map_map]
  exact StdSimplex.map_id _

/-- A player who pushes with probability `share π'` pays for it, but only the population
changes the state. -/
theorem value_occupation (π π' : Policy 1 Bool Bool) :
    game.value (game.flow π) (game.occupation π' (game.flow π)) =
      -(2 / 5) * share π' + share π := by
  have hflow : game.flow π 0 = joint (.single false) (π 0) := rfl
  have h1 : game.occupation π' (game.flow π) 1 = joint (π 0 false) (π' 1) := by
    refine (occupation_succ (G := game) 0).trans (congrArg (joint · (π' 1)) ?_)
    change (iConvexComb _ fun _ => (game.flow π 0).map Prod.snd) = _
    rw [iConvexComb_const, hflow, snd_joint]
  rw [value, Fin.sum_univ_two, h1, occupation_zero]
  simp only [game, iConvexComb_joint, iConvexComb_single, ite_true,
    one_ne_zero, ite_false, average, Bool.false_eq_true, share]
  ring

/-- Everyone pushing maximizes the total potential over all population flows. -/
theorem sum_potential_le (π : Policy 1 Bool Bool) :
    ∑ t, potential t (game.flow π t) ≤
      ∑ t, potential t (game.flow (fun _ _ => .single true) t) := by
  have h (π : Policy 1 Bool Bool) : ∑ t, potential t (game.flow π t) = 3 / 5 * share π := by
    have := value_occupation π π
    rw [occupation_flow] at this
    exact this.trans (by ring)
  have hle : share π ≤ 1 := (π 0 false).weights_apply_le_one true
  have hone : share (fun _ _ => .single true) = 1 := by simp [share]
  rw [h, h, hone]
  linarith

/-- The equilibria are the policies under which nobody pushes. -/
theorem isEquilibrium_iff (π : Policy 1 Bool Bool) : game.IsEquilibrium π ↔ share π = 0 := by
  have hflow := value_occupation π π
  rw [occupation_flow] at hflow
  have h0 (π : Policy 1 Bool Bool) : 0 ≤ share π := (π 0 false).weights_nonneg true
  constructor
  · intro h
    have hstop := h fun _ _ => .single false
    have hzero : share (fun _ _ => .single false) = 0 := by simp [share]
    rw [hflow, value_occupation, hzero] at hstop
    linarith [h0 π]
  · intro h π'
    rw [hflow, value_occupation, h]
    linarith [h0 π']

/-- The maximizer of the potential is not an equilibrium. -/
theorem not_isEquilibrium : ¬ game.IsEquilibrium fun _ _ => .single true := by
  rw [isEquilibrium_iff]
  simp [share]

end

end GameTheoryLib.Examples.PushingCost
