module

public import GameTheoryLib.Examples.NormalForm.MixedMatchingPennies
public import GameTheoryLib.Repeated.NoRegret.Hedge
public import GameTheoryLib.Repeated.NoRegret.ZeroSum

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycling and Hedge in matching pennies

The minimizer wants different signs. Every pure pair has gap one, yet
the empirical strategies after complete cycles are an exact saddle.
Separately, applying the two Hedge guarantees gives a finite-time bound
for simultaneous exponential weights.
-/

namespace GameTheoryLib.Examples.MatchingPennies

@[expose] public section

open Convexity Finset MathlibExtras NoRegret Real

/-- A periodic walk through all four pairs, changing one sign at each step. -/
def cycle (t : ℕ) : Bool × Bool :=
  match t % 4 with
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, true)
  | _ => (true, false)

/-- The row player's pure strategy at each date of the cycle. -/
noncomputable def cycleRow (t : ℕ) : MixedStrategy Bool := .single (cycle t).1

/-- The column player's pure strategy at each date of the cycle. -/
noncomputable def cycleColumn (t : ℕ) : MixedStrategy Bool := .single (cycle t).2

private theorem sum_cycle (k : ℕ) (f : Bool × Bool → ℝ) :
    (∑ t ∈ range (4 * k), f (cycle t)) =
      k * (f (false, false) + f (false, true) + f (true, true) + f (true, false)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step (t : ℕ) : cycle (4 * k + t) = cycle t := by
      unfold cycle
      rw [Nat.add_comm, Nat.add_mul_mod_self_left]
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [step]
    norm_num [Finset.sum_range_succ, cycle]
    ring

/-- The last iterate is always a full unit away from a saddle in gap,
since the column can match and the row can mismatch. -/
theorem cycle_gap (t : ℕ) : (game ℝ).mixedSaddleGap (cycleRow t) (cycleColumn t) = 1 := by
  have high : IsGreatest (Set.range fun y => (game ℝ).expectedCost (cycleRow t) y) 1 := by
    refine ⟨⟨cycleRow t, by simp [cycleRow, game]⟩, Set.forall_mem_range.mpr fun y => ?_⟩
    rw [expectedCost_eq_sum_mul]
    simp [cycleRow, Finsupp.single_apply]
  have low : IsLeast (Set.range fun x => (game ℝ).expectedCost x (cycleColumn t)) 0 := by
    refine ⟨⟨.single (!(cycle t).2), by simp [cycleColumn, game]⟩,
      Set.forall_mem_range.mpr fun x => ?_⟩
    rw [expectedCost_eq_sum_mul]
    exact Finset.sum_nonneg fun b _ => mul_nonneg (x.weights_nonneg b)
      ((cycleColumn t).weights_nonneg b)
  rw [ZeroSumGame.mixedSaddleGap, iSup, iInf, high.csSup_eq, low.csInf_eq, sub_zero]

/-- Every fixed sign ties the actual play over any number of full cycles. -/
theorem cycle_regrets (k : ℕ) :
    externalRegret cycleRow ((game ℝ).rowLoss cycleColumn) (4 * k) = 0 ∧
    externalRegret cycleColumn ((game ℝ).columnLoss cycleRow) (4 * k) = 0 := by
  have row (b : Bool) :
      (∑ t ∈ range (4 * k), (game ℝ).rowLoss cycleColumn t b) = k * (2 : ℝ) := by
    simp only [ZeroSumGame.rowLoss, cycleColumn, iConvexComb_single]
    rw [sum_cycle k (fun z => (game ℝ).cost b z.2)]
    cases b <;> norm_num [game]
  have col (b : Bool) :
      (∑ t ∈ range (4 * k), (game ℝ).columnLoss cycleRow t b) = k * (2 : ℝ) := by
    simp only [ZeroSumGame.columnLoss, cycleRow, iConvexComb_single]
    rw [sum_cycle k (fun z => 1 - (game ℝ).cost z.1 b)]
    cases b <;> norm_num [game]
  constructor
  · simp_rw [externalRegret, row, ciInf_const]
    simp only [ZeroSumGame.rowLoss, cycleRow, cycleColumn, iConvexComb_single]
    rw [sum_cycle k (fun z => (game ℝ).cost z.1 z.2)]
    norm_num [game]
  · simp_rw [externalRegret, col, ciInf_const]
    simp only [ZeroSumGame.columnLoss, cycleRow, cycleColumn, iConvexComb_single]
    rw [sum_cycle k (fun z => 1 - (game ℝ).cost z.1 z.2)]
    norm_num [game]

/-- Each marginal is exactly fair after a positive number of periods. -/
theorem cycle_marginals {k : ℕ} (h : 0 < 4 * k) :
    empirical h cycleRow = .barycenter ∧ empirical h cycleColumn = .barycenter := by
  have hk : 0 < k := by omega
  constructor
  · ext b
    rw [← iConvexComb_weights_single, iConvexComb_empirical, StdSimplex.weights_barycenter_apply]
    simp only [cycleRow, iConvexComb_single]
    rw [sum_cycle k (fun z => (StdSimplex.single (R := ℝ) z.1).weights b)]
    cases b <;> norm_num [Finsupp.single_apply] <;> field_simp <;> norm_num
  · ext b
    rw [← iConvexComb_weights_single, iConvexComb_empirical, StdSimplex.weights_barycenter_apply]
    simp only [cycleColumn, iConvexComb_single]
    rw [sum_cycle k (fun z => (StdSimplex.single (R := ℝ) z.2).weights b)]
    cases b <;> norm_num [Finsupp.single_apply] <;> field_simp <;> norm_num

/-- Each completed period ends with an exact saddle of the averaged strategies. -/
theorem cycle_saddle {k : ℕ} (h : 0 < 4 * k) :
    (game ℝ).mixedExtension.IsSaddlePoint (empirical h cycleRow) (empirical h cycleColumn) := by
  rw [(cycle_marginals h).1, (cycle_marginals h).2]
  exact uniform_saddle

/-- The empirical saddle gap vanishes even though the last pair keeps cycling. -/
theorem cycle_empirical_gap {k : ℕ} (h : 0 < 4 * k) :
    (game ℝ).mixedSaddleGap (empirical h cycleRow) (empirical h cycleColumn) = 0 := by
  rw [ZeroSumGame.mixedSaddleGap_empirical_eq, (cycle_regrets k).1, (cycle_regrets k).2]
  simp

private theorem hedge_regret {T : ℕ} (hT : 0 < T) (p : ℕ → MixedStrategy Bool)
    (loss : ℕ → Bool → ℝ) (hl : ∀ t < T, ∀ b, loss t b ∈ Set.Icc (0 : ℝ) 1)
    (hp : ∀ t < T, p t = hedge (√(8 * log 2 / T)) loss t) :
    externalRegret p loss T / T ≤ √(T * log 2 / 2) / T := by
  have h := externalRegret_hedge_tuned_le hT (by decide) hl
  norm_num only [Fintype.card_bool, Nat.cast_ofNat] at h
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (le_of_eq ?_) h
  unfold externalRegret
  congr 1
  exact sum_congr rfl fun t ht => by rw [hp t (mem_range.mp ht)]

/-- If both learners use Hedge against the opponent mixtures up to `T`,
the two sharp regret bounds give the stated inverse square-root gap. -/
theorem hedge_gap_le {T : ℕ} (hT : 0 < T) (p q : ℕ → MixedStrategy Bool)
    (hp : ∀ t < T, p t = hedge (√(8 * log 2 / T)) ((game ℝ).rowLoss q) t)
    (hq : ∀ t < T, q t = hedge (√(8 * log 2 / T)) ((game ℝ).columnLoss p) t) :
    (game ℝ).mixedSaddleGap (empirical hT p) (empirical hT q) ≤ √(2 * log 2 / T) := by
  have hr (t : ℕ) (b : Bool) : (game ℝ).rowLoss q t b = (q t).weights b := by
    simp [ZeroSumGame.rowLoss, game, Finsupp.sum_fintype]
  have hc (t : ℕ) (b : Bool) : (game ℝ).columnLoss p t b = 1 - (p t).weights b := by
    simp [ZeroSumGame.columnLoss, game, Finsupp.sum_fintype]
  have row := hedge_regret hT p _ (fun t _ b => by
    rw [hr]; exact ⟨(q t).weights_nonneg b, (q t).weights_apply_le_one b⟩) hp
  have col := hedge_regret hT q _ (fun t _ b => by
    rw [hc]; exact ⟨sub_nonneg.mpr ((p t).weights_apply_le_one b),
      sub_le_self _ ((p t).weights_nonneg b)⟩) hq
  refine ((game ℝ).mixedSaddleGap_empirical_le p q hT row col).trans_eq ?_
  have hlog : 0 < log 2 := log_pos (by norm_num)
  symm
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [← add_div, div_pow, ← two_mul, mul_pow, sq_sqrt (by positivity)]
  field_simp

end

end GameTheoryLib.Examples.MatchingPennies
