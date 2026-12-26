module

public import GameTheoryLib.Examples.NormalForm.Coordination
public import GameTheoryLib.Repeated.Learning.FictitiousPlay
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fictitious play that need not coordinate

Two players each gain one if they choose the same action. They start with different
actions and both switch in every round. This is a fictitious play, because after an even
number of rounds the beliefs are uniform and every action is a best response. The beliefs
converge to the uniform equilibrium, but the players never coordinate. If they break the first
tie toward a common action, they coordinate forever, and the beliefs converge to a pure
equilibrium.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 2. The remark says that this play converges to the uniform
equilibrium, but that depends on how the ties are broken. See `plans/MS96b-errata.md`.
-/

namespace GameTheoryLib.Examples.FictitiousPlay

@[expose] public section

open Convexity Coordination Filter Finset MathlibExtras NoRegret StrategicGame Topology

/-- Player `i` chooses `i` in even rounds and the other action in odd rounds. -/
def play (t : ℕ) (i : Bool) : Bool := if Even t then i else !i

/-- The players never choose the same action, so every round pays zero. -/
theorem payoff_play (t : ℕ) (i : Bool) : game.payoff (play t) i = 0 := by
  by_cases h : Even t <;> simp [play, h]

private theorem sum_even (T : ℕ) :
    (∑ k ∈ range T, if Even k then (1 : ℝ) else 0) = T / 2 + if Even T then 0 else 1 / 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih]
    by_cases h : Even T
    · have h' : ¬ Even (T + 1) := by simpa [Nat.even_add_one] using h
      simp only [h, h', ite_true, ite_false]
      push_cast
      ring
    · have h' : Even (T + 1) := by simpa [Nat.even_add_one] using h
      simp only [h, h', ite_true, ite_false]
      push_cast
      ring

/-- After an odd number of rounds each player has chosen their first action once more than
the other one. After an even number the beliefs are uniform. -/
theorem weights_beliefs (t : ℕ) (i : Bool) :
    (game.beliefs play t i).weights i =
        1 / 2 + (if Even (t + 1) then 0 else 1 / 2) / ((t : ℝ) + 1) ∧
      (game.beliefs play t i).weights (!i) =
        1 / 2 - (if Even (t + 1) then 0 else 1 / 2) / ((t : ℝ) + 1) := by
  have hT : ((t : ℝ) + 1) ≠ 0 := by positivity
  have hsum := sum_even (t + 1)
  have hcompl : (∑ k ∈ range (t + 1), if Even k then (0 : ℝ) else 1) =
      (t + 1) / 2 - if Even (t + 1) then 0 else 1 / 2 := by
    have : (∑ k ∈ range (t + 1), if Even k then (0 : ℝ) else 1) =
        ∑ k ∈ range (t + 1), (1 - if Even k then (1 : ℝ) else 0) :=
      sum_congr rfl fun k _ => by split_ifs <;> norm_num
    rw [this, sum_sub_distrib, hsum]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  push_cast at hsum
  constructor
  · rw [← iConvexComb_weights_single, beliefs, iConvexComb_empirical]
    have (k : ℕ) : (StdSimplex.single (R := ℝ) (play k i)).weights i =
        if Even k then 1 else 0 := by
      by_cases h : Even k <;> simp [play, h]
    simp only [iConvexComb_single, this, hsum]
    push_cast
    field_simp
  · rw [← iConvexComb_weights_single, beliefs, iConvexComb_empirical]
    have (k : ℕ) : (StdSimplex.single (R := ℝ) (play k i)).weights (!i) =
        if Even k then 0 else 1 := by
      by_cases h : Even k <;> simp [play, h]
    simp only [iConvexComb_single, this, hcompl]
    push_cast
    field_simp

/-- Switching every round is a fictitious play. -/
theorem isFictitiousPlay : game.IsFictitiousPlay play := by
  refine isFictitiousPlay_iff.mpr fun t i b => ?_
  simp only [deviate]
  rw [expectedPayoff_update, expectedPayoff_update, iConvexComb_single, iConvexComb_single]
  have hw := weights_beliefs t (!i)
  rw [Bool.not_not] at hw
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  by_cases h : Even (t + 1)
  · simp only [h, ite_true, zero_div, add_zero, sub_zero] at hw
    have hall (c : Bool) : (game.beliefs play t !i).weights c = 1 / 2 := by
      rcases Bool.eq_or_eq_not c i with hc | hc <;> rw [hc]
      exacts [hw.2, hw.1]
    rw [hall, hall]
  · have hpos : (0 : ℝ) ≤ 1 / 2 / ((t : ℝ) + 1) := by positivity
    simp only [h, ite_false] at hw
    have hp : play (t + 1) i = !i := by simp [play, h]
    rw [hp]
    rcases Bool.eq_or_eq_not b i with hb | hb
    · rw [hb, hw.1, hw.2]
      linarith only [hpos]
    · rw [hb]

/-- The beliefs converge to the uniform mixed strategies, although no round coordinates. -/
theorem tendsto_beliefs (i b : Bool) :
    Tendsto (fun t => (game.beliefs play t i).weights b) atTop (𝓝 (1 / 2)) := by
  have hzero : Tendsto (fun t : ℕ => (if Even (t + 1) then 0 else 1 / 2) / ((t : ℝ) + 1))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun t => ?_) (fun t => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · split_ifs <;> positivity
    · gcongr
      split_ifs <;> norm_num
  rcases Bool.eq_or_eq_not b i with rfl | rfl
  · simp only [(weights_beliefs _ _).1]
    have := hzero.const_add (1 / 2 : ℝ)
    rwa [add_zero] at this
  · simp only [(weights_beliefs _ _).2]
    have := hzero.const_sub (1 / 2 : ℝ)
    rwa [sub_zero] at this

/-- This play has the same first two rounds, and then both players always choose `true`. -/
def settle (t : ℕ) (i : Bool) : Bool := if t = 0 then i else if t = 1 then !i else true

/-- From the third round on, the players of `settle` agree and earn one. -/
theorem payoff_settle (t : ℕ) (i : Bool) : game.payoff (settle (t + 2)) i = 1 := by
  simp [settle]

/-- After `t + 2` rounds of `settle`, each player has chosen `false` exactly once. -/
theorem weights_beliefs_settle (t : ℕ) (i : Bool) :
    (game.beliefs settle (t + 1) i).weights true = ((t : ℝ) + 1) / (t + 2) := by
  have hstep (t : ℕ) : (game.beliefs settle (t + 1) i).weights true =
      (1 - 1 / ((t : ℝ) + 2)) * (game.beliefs settle t i).weights true +
        1 / ((t : ℝ) + 2) * (StdSimplex.single (R := ℝ) (settle (t + 1) i)).weights true := by
    rw [← iConvexComb_weights_single, iConvexComb_beliefs_succ, iConvexComb_weights_single]
  induction t with
  | zero =>
    rw [hstep, ← iConvexComb_weights_single (game.beliefs settle 0 i), beliefs,
      iConvexComb_empirical]
    cases i <;> simp [settle]
    norm_num
  | succ t ih =>
    have hs : settle (t + 1 + 1) i = true := by simp [settle]
    rw [hstep, ih, hs, StdSimplex.weights_single, Finsupp.single_eq_same]
    push_cast
    field_simp
    ring

/-- The play `settle` is also a fictitious play. It differs from `play` only in the way the
players break the tie of the third round, when their beliefs are uniform. -/
theorem isFictitiousPlay_settle : game.IsFictitiousPlay settle := by
  refine isFictitiousPlay_iff.mpr fun t i b => ?_
  simp only [deviate]
  rw [expectedPayoff_update, expectedPayoff_update, iConvexComb_single, iConvexComb_single]
  cases t with
  | zero =>
    have h : (game.beliefs settle 0 !i).weights (!i) = 1 := by
      rw [← iConvexComb_weights_single, beliefs, iConvexComb_empirical]
      simp [settle]
    have hs : settle (0 + 1) i = !i := by simp [settle]
    rw [hs, h]
    exact StdSimplex.weights_apply_le_one _ b
  | succ t =>
    have hs : settle (t + 1 + 1) i = true := by simp [settle]
    have h := (game.beliefs settle (t + 1) !i).total_of_fintype
    rw [Fintype.sum_bool, weights_beliefs_settle] at h
    rw [hs]
    cases b with
    | true => exact le_rfl
    | false =>
      rw [weights_beliefs_settle]
      have : 1 / 2 ≤ ((t : ℝ) + 1) / (t + 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith only [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
      linarith only [h, this]

/-- The beliefs of `settle` converge to the equilibrium where both players choose `true`. So the
limit of a fictitious play with these first moves depends on how ties are broken. -/
theorem tendsto_beliefs_settle (i : Bool) :
    Tendsto (fun t => (game.beliefs settle t i).weights true) atTop (𝓝 1) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have := this.const_sub (1 : ℝ)
  rw [sub_zero] at this
  refine this.congr fun t => ?_
  rw [weights_beliefs_settle, Function.comp_apply]
  push_cast
  field_simp
  ring

end

end GameTheoryLib.Examples.FictitiousPlay
