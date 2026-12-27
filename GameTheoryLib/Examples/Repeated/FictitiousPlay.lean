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

/-- Period-4 play starting from `(b₀, !b₀)` under Footnote 6's tie-breaking rule:
`(b₀, !b₀), (!b₀, b₀), (!b₀, b₀), (b₀, !b₀), …`. -/
def stayPlay (b₀ : Bool) (t : ℕ) (i : Bool) : Bool :=
  if ((t + 1) / 2) % 2 = 0 then (if i then b₀ else !b₀) else (if i then !b₀ else b₀)

private theorem sum_stayPlay (b₀ : Bool) (t : ℕ) (i : Bool) :
    (∑ k ∈ range (t + 1), if stayPlay b₀ k i = (if i then b₀ else !b₀) then (1 : ℝ) else 0) =
      ((t : ℝ) + 1) / 2 + (if t % 4 = 0 then 1 / 2 else if t % 4 = 2 then -1 / 2 else 0) := by
  induction t with
  | zero =>
    rw [range_one, sum_singleton]
    simp only [stayPlay, Nat.zero_add, Nat.reduceDiv, Nat.zero_mod, ite_true, Nat.cast_zero]
    norm_num
  | succ t ih =>
    rw [sum_range_succ, ih]
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    have hne : (if i then !b₀ else b₀) ≠ (if i then b₀ else !b₀) := by
      cases i <;> cases b₀ <;> decide
    rcases hmod with h | h | h | h
    · have h1 : (t + 1) % 4 = 1 := by omega
      have h2 : ((t + 1 + 1) / 2) % 2 = 1 := by omega
      simp only [h, h1, stayPlay, h2, Nat.one_ne_zero, ite_false, ite_true, hne]
      push_cast; ring
    · have h1 : (t + 1) % 4 = 2 := by omega
      have h2 : ((t + 1 + 1) / 2) % 2 = 1 := by omega
      simp only [h, h1, stayPlay, h2, Nat.one_ne_zero, ite_false, ite_true, hne,
        show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 0 by decide]
      push_cast; ring
    · have h1 : (t + 1) % 4 = 3 := by omega
      have h2 : ((t + 1 + 1) / 2) % 2 = 0 := by omega
      simp only [h, h1, stayPlay, h2, ite_true, ite_false,
        show (2 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide]
      push_cast; ring
    · have h1 : (t + 1) % 4 = 0 := by omega
      have h2 : ((t + 1 + 1) / 2) % 2 = 0 := by omega
      simp only [h, h1, stayPlay, h2, ite_true, ite_false,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide]
      push_cast; ring

/-- Exact belief weights of `stayPlay`: every even round yields uniform beliefs, and every
odd round differs from `1 / 2` by `± 1 / (2 (t + 1))`. -/
theorem weights_beliefs_stayPlay (b₀ : Bool) (t : ℕ) (i : Bool) :
    (game.beliefs (stayPlay b₀) t i).weights (if i then b₀ else !b₀) =
        1 / 2 + (if t % 4 = 0 then 1 / 2 else if t % 4 = 2 then -1 / 2 else 0) / ((t : ℝ) + 1) ∧
    (game.beliefs (stayPlay b₀) t i).weights (if i then !b₀ else b₀) =
        1 / 2 - (if t % 4 = 0 then 1 / 2 else if t % 4 = 2 then -1 / 2 else 0) / ((t : ℝ) + 1) := by
  have hT : ((t : ℝ) + 1) ≠ 0 := by positivity
  have h1 : (game.beliefs (stayPlay b₀) t i).weights (if i then b₀ else !b₀) =
      1 / 2 + (if t % 4 = 0 then 1 / 2 else if t % 4 = 2 then -1 / 2 else 0) / ((t : ℝ) + 1) := by
    rw [← iConvexComb_weights_single, beliefs, iConvexComb_empirical]
    have hpt (k : ℕ) : (StdSimplex.single (R := ℝ) (stayPlay b₀ k i)).weights
        (if i then b₀ else !b₀) =
        if stayPlay b₀ k i = (if i then b₀ else !b₀) then 1 else 0 := by
      by_cases h : stayPlay b₀ k i = (if i then b₀ else !b₀)
      · simp [h]
      · simp [h, StdSimplex.weights_single]
    simp only [iConvexComb_single, hpt, sum_stayPlay]
    push_cast
    field_simp
  refine ⟨h1, ?_⟩
  have htot := (game.beliefs (stayPlay b₀) t i).total_of_fintype
  have hsum : ∑ c : Bool, (game.beliefs (stayPlay b₀) t i).weights c =
      (game.beliefs (stayPlay b₀) t i).weights (if i then b₀ else !b₀) +
      (game.beliefs (stayPlay b₀) t i).weights (if i then !b₀ else b₀) := by
    cases i <;> cases b₀ <;> simp [add_comm]
  linarith only [htot, hsum, h1]

/-- `stayPlay b₀` is a fictitious play of the coordination game. -/
theorem isFictitiousPlay_stayPlay (b₀ : Bool) : game.IsFictitiousPlay (stayPlay b₀) := by
  refine isFictitiousPlay_iff.mpr fun t i b => ?_
  simp only [deviate]
  rw [Coordination.expectedPayoff_update, Coordination.expectedPayoff_update,
    iConvexComb_single, iConvexComb_single]
  have hw := weights_beliefs_stayPlay b₀ t (!i)
  have hnot1 : (if !i then b₀ else !b₀) = (if i then !b₀ else b₀) := by cases i <;> rfl
  have hnot2 : (if !i then !b₀ else b₀) = (if i then b₀ else !b₀) := by cases i <;> rfl
  rw [hnot1, hnot2] at hw
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  have hsplit : b = (if i then b₀ else !b₀) ∨ b = (if i then !b₀ else b₀) := by
    cases i <;> cases b₀ <;> cases b <;> simp
  rcases hmod with h | h | h | h
  · have hnext : ((t + 1 + 1) / 2) % 2 = 1 := by omega
    simp only [h, ite_true] at hw
    simp only [stayPlay, hnext, Nat.one_ne_zero, ite_false]
    rcases hsplit with rfl | rfl
    · rw [hw.1, hw.2]; linarith [div_pos (by norm_num : (0 : ℝ) < 1 / 2) hT]
    · exact le_rfl
  · have hnext : ((t + 1 + 1) / 2) % 2 = 1 := by omega
    simp only [h, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide, ite_false, zero_div, add_zero,
      sub_zero] at hw
    simp only [stayPlay, hnext, Nat.one_ne_zero, ite_false]
    rcases hsplit with rfl | rfl <;> linarith [hw.1, hw.2]
  · have hnext : ((t + 1 + 1) / 2) % 2 = 0 := by omega
    simp only [h, ite_true, ite_false, show (2 : ℕ) ≠ 0 by decide] at hw
    simp only [stayPlay, hnext, ite_true]
    rcases hsplit with rfl | rfl
    · exact le_rfl
    · rw [hw.1, hw.2]
      have hpos : (0 : ℝ) < (1 / 2) / ((t : ℝ) + 1) := div_pos (by norm_num) hT
      have hneg : (-1 / 2 : ℝ) / ((t : ℝ) + 1) = -((1 / 2) / ((t : ℝ) + 1)) := by ring
      linarith
  · have hnext : ((t + 1 + 1) / 2) % 2 = 0 := by omega
    simp only [h, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false, zero_div,
      add_zero, sub_zero] at hw
    simp only [stayPlay, hnext, ite_true]
    rcases hsplit with rfl | rfl <;> linarith [hw.1, hw.2]

/-- `stayPlay b₀` obeys Footnote 6's tie-breaking rule. -/
theorem staysOnBestResponse_stayPlay (b₀ : Bool) : game.StaysOnBestResponse (stayPlay b₀) := by
  intro t i hbr
  have hw := weights_beliefs_stayPlay b₀ t (!i)
  have hnot1 : (if !i then b₀ else !b₀) = (if i then !b₀ else b₀) := by cases i <;> rfl
  have hnot2 : (if !i then !b₀ else b₀) = (if i then b₀ else !b₀) := by cases i <;> rfl
  rw [hnot1, hnot2] at hw
  have hT : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · exfalso
    have hcur : ((t + 1) / 2) % 2 = 0 := by omega
    have h1 := hbr (.single (if i then !b₀ else b₀))
    simp only [deviate, Coordination.expectedPayoff_update,
      iConvexComb_single, stayPlay, hcur, ite_true] at h1
    simp only [h, ite_true] at hw
    linarith [hw.1, hw.2, div_pos (by norm_num : (0 : ℝ) < 1 / 2) hT]
  · have hcur : ((t + 1) / 2) % 2 = 1 := by omega
    have hnext : ((t + 1 + 1) / 2) % 2 = 1 := by omega
    simp [stayPlay, hcur, hnext]
  · exfalso
    have hcur : ((t + 1) / 2) % 2 = 1 := by omega
    have h1 := hbr (.single (if i then b₀ else !b₀))
    simp only [deviate, Coordination.expectedPayoff_update,
      iConvexComb_single, stayPlay, hcur, Nat.one_ne_zero, ite_false] at h1
    simp only [h, ite_true, ite_false, show (2 : ℕ) ≠ 0 by decide] at hw
    have hpos : (0 : ℝ) < (1 / 2) / ((t : ℝ) + 1) := div_pos (by norm_num) hT
    have hneg : (-1 / 2 : ℝ) / ((t : ℝ) + 1) = -((1 / 2) / ((t : ℝ) + 1)) := by ring
    linarith [hw.1, hw.2]
  · have hcur : ((t + 1) / 2) % 2 = 0 := by omega
    have hnext : ((t + 1 + 1) / 2) % 2 = 0 := by omega
    simp [stayPlay, hcur, hnext]

/-- Under Footnote 6's tie-breaking rule, any fictitious play of the coordination game whose
first moves differ is uniquely forced to equal `stayPlay (s 0 true)`. -/
theorem eq_stayPlay_of_staysOnBestResponse {s : ℕ → game.Profile}
    (hs : game.IsFictitiousPlay s) (hstay : game.StaysOnBestResponse s)
    (hne : s 0 true ≠ s 0 false) :
    ∀ t, s t = stayPlay (s 0 true) t := by
  set b₀ := s 0 true
  have h0f : s 0 false = !b₀ := by cases h1 : s 0 true <;> cases h2 : s 0 false <;> simp_all [b₀]
  have hstrong : ∀ n, ∀ k ≤ n, s k = stayPlay b₀ k := by
    intro n
    induction n with
    | zero =>
      intro k hk
      rw [Nat.le_zero.mp hk]
      funext i
      cases i
      · simp [stayPlay, h0f]
      · simp [stayPlay, b₀]
    | succ n ih =>
      intro k hk
      rcases hk.eq_or_lt with rfl | hlt
      · have hbel : game.beliefs s n = game.beliefs (stayPlay b₀) n :=
          beliefs_congr fun j hj => ih j hj
        have hsn : s n = stayPlay b₀ n := ih n le_rfl
        funext i
        have hw := weights_beliefs_stayPlay b₀ n (!i)
        have hnot1 : (if !i then b₀ else !b₀) = (if i then !b₀ else b₀) := by cases i <;> rfl
        have hnot2 : (if !i then !b₀ else b₀) = (if i then b₀ else !b₀) := by cases i <;> rfl
        rw [hnot1, hnot2] at hw
        have hT : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hmod with h | h | h | h
        · have hnext : ((n + 1 + 1) / 2) % 2 = 1 := by omega
          simp only [h, ite_true] at hw
          simp only [stayPlay, hnext, Nat.one_ne_zero, ite_false]
          have hbr := isFictitiousPlay_iff.mp hs n i (if i then !b₀ else b₀)
          rw [hbel] at hbr
          simp only [deviate, Coordination.expectedPayoff_update, iConvexComb_single] at hbr
          have hsplit : s (n + 1) i = (if i then b₀ else !b₀) ∨
              s (n + 1) i = (if i then !b₀ else b₀) := by
            cases i <;> cases b₀ <;> cases s (n + 1) _ <;> simp
          rcases hsplit with heq | heq
          · exfalso
            rw [heq] at hbr
            linarith [hw.1, hw.2, div_pos (by norm_num : (0 : ℝ) < 1 / 2) hT]
          · exact heq
        · have hcur : ((n + 1) / 2) % 2 = 1 := by omega
          have hnext : ((n + 1 + 1) / 2) % 2 = 1 := by omega
          simp only [h, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide, ite_false, zero_div, add_zero,
            sub_zero] at hw
          have hall (c : Bool) : (game.beliefs (stayPlay b₀) n !i).weights c = 1 / 2 := by
            have hc : c = (if i then b₀ else !b₀) ∨ c = (if i then !b₀ else b₀) := by
              cases i <;> cases b₀ <;> cases c <;> simp
            rcases hc with rfl | rfl <;> linarith [hw.1, hw.2]
          have hbr_prev :
              game.mixedExtension.IsBestResponse (game.beliefs s n) i (.single (s n i)) := by
            intro q
            change game.expectedPayoff (deviate (game.beliefs s n) i q) i ≤
              game.expectedPayoff (deviate (game.beliefs s n) i (.single (s n i))) i
            rw [hbel]
            simp only [deviate, Coordination.expectedPayoff_update, hall,
              iConvexComb_const, le_refl]
          rw [hstay n i hbr_prev, hsn]
          simp [stayPlay, hcur, hnext]
        · have hnext : ((n + 1 + 1) / 2) % 2 = 0 := by omega
          simp only [h, ite_true, ite_false, show (2 : ℕ) ≠ 0 by decide] at hw
          simp only [stayPlay, hnext, ite_true]
          have hbr := isFictitiousPlay_iff.mp hs n i (if i then b₀ else !b₀)
          rw [hbel] at hbr
          simp only [deviate, Coordination.expectedPayoff_update, iConvexComb_single] at hbr
          have hsplit : s (n + 1) i = (if i then b₀ else !b₀) ∨
              s (n + 1) i = (if i then !b₀ else b₀) := by
            cases i <;> cases b₀ <;> cases s (n + 1) _ <;> simp
          rcases hsplit with heq | heq
          · exact heq
          · exfalso
            rw [heq] at hbr
            have hpos : (0 : ℝ) < (1 / 2) / ((n : ℝ) + 1) := div_pos (by norm_num) hT
            have hneg : (-1 / 2 : ℝ) / ((n : ℝ) + 1) = -((1 / 2) / ((n : ℝ) + 1)) := by ring
            linarith [hw.1, hw.2]
        · have hcur : ((n + 1) / 2) % 2 = 0 := by omega
          have hnext : ((n + 1 + 1) / 2) % 2 = 0 := by omega
          simp only [h, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false, zero_div,
            add_zero, sub_zero] at hw
          have hall (c : Bool) : (game.beliefs (stayPlay b₀) n !i).weights c = 1 / 2 := by
            have hc : c = (if i then b₀ else !b₀) ∨ c = (if i then !b₀ else b₀) := by
              cases i <;> cases b₀ <;> cases c <;> simp
            rcases hc with rfl | rfl <;> linarith [hw.1, hw.2]
          have hbr_prev :
              game.mixedExtension.IsBestResponse (game.beliefs s n) i (.single (s n i)) := by
            intro q
            change game.expectedPayoff (deviate (game.beliefs s n) i q) i ≤
              game.expectedPayoff (deviate (game.beliefs s n) i (.single (s n i))) i
            rw [hbel]
            simp only [deviate, Coordination.expectedPayoff_update, hall,
              iConvexComb_const, le_refl]
          rw [hstay n i hbr_prev, hsn]
          simp [stayPlay, hcur, hnext]
      · exact ih k (by omega)
  exact fun t => hstrong t t le_rfl

/-- Under Footnote 6's tie-breaking rule, any fictitious play of the coordination game whose
first moves differ converges in beliefs to the unique purely mixed equilibrium `(1/2, 1/2)`.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 2 and Footnote 6. -/
theorem tendsto_beliefs_of_staysOnBestResponse {s : ℕ → game.Profile}
    (hs : game.IsFictitiousPlay s) (hstay : game.StaysOnBestResponse s)
    (hne : s 0 true ≠ s 0 false) (i b : Bool) :
    Tendsto (fun t => (game.beliefs s t i).weights b) atTop (𝓝 (1 / 2)) := by
  set b₀ := s 0 true
  have heq : s = stayPlay b₀ := funext (eq_stayPlay_of_staysOnBestResponse hs hstay hne)
  rw [heq]
  have hzero : Tendsto (fun t : ℕ =>
      (if t % 4 = 0 then (1 / 2 : ℝ) else if t % 4 = 2 then -1 / 2 else 0) / ((t : ℝ) + 1))
      atTop (𝓝 0) := by
    have hhi : Tendsto (fun t : ℕ => (1 : ℝ) / ((t : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hlo : Tendsto (fun t : ℕ => -((1 : ℝ) / ((t : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using hhi.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun t => ?_) (fun t => ?_)
    · rw [← neg_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      split_ifs <;> norm_num
    · refine div_le_div_of_nonneg_right ?_ (by positivity)
      split_ifs <;> norm_num
  have hsplit : b = (if i then b₀ else !b₀) ∨
      b = (if i then !b₀ else b₀) := by
    cases i <;> cases b₀ <;> cases b <;> simp
  rcases hsplit with rfl | rfl
  · simp only [(weights_beliefs_stayPlay b₀ _ i).1]
    have := hzero.const_add (1 / 2 : ℝ)
    rwa [add_zero] at this
  · simp only [(weights_beliefs_stayPlay b₀ _ i).2]
    have := hzero.const_sub (1 / 2 : ℝ)
    rwa [sub_zero] at this

/-- The 2×2 pure-coordination game does not have the FPPS.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 3. -/
theorem not_hasFPPS : ¬ game.HasFPPS := by
  intro hfpps
  obtain ⟨σ, _, hconst⟩ := hfpps (stayPlay true) (isFictitiousPlay_stayPlay true)
    (staysOnBestResponse_stayPlay true)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hconst
  have h1 := congrFun (hT (4 * T) (by omega)) true
  have h2 := congrFun (hT (4 * T + 1) (by omega)) true
  have hmod1 : ((4 * T + 1) / 2) % 2 = 0 := by omega
  have hmod2 : ((4 * T + 1 + 1) / 2) % 2 = 1 := by omega
  have h1' : true = σ true := by simpa [stayPlay, hmod1] using h1
  have h2' : false = σ true := by simpa [stayPlay, hmod2] using h2
  rw [← h1'] at h2'
  exact Bool.false_ne_true h2'

end

end GameTheoryLib.Examples.FictitiousPlay
