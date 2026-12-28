module

public import GameTheoryLib.Examples.NormalForm.MixedMatchingPennies
public import GameTheoryLib.Repeated.Stochastic.Optimality

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy play versus exit in a two-state stochastic game

At the active state `false`, the minimizer can play a sign in matching
pennies or exit for cost one. The state `true` is absorbing and free.
Above discount one half, even a history-dependent optimal strategy must
exit with probability one on its very first move.
-/

namespace GameTheoryLib.Examples.TwoState

@[expose] public section

open Convexity MathlibExtras ZeroSumStochasticGame

variable (b : Set.Ico (0 : ℝ) 1)

/-- Playing `some u` keeps the game active. Playing `none` exits. -/
noncomputable def game : ZeroSumStochasticGame Bool (Option Bool) Bool where
  cost s a w := if s then 0 else
    match a with
    | none => 1
    | some u => (MatchingPennies.game ℝ).cost u w
  transition s a _ := .single (s || a.isNone)
  discount := b.val
  discount_nonneg := b.property.1
  discount_lt_one := b.property.2

/-- Mix equally on the two signs and never exit. -/
noncomputable def greedy : MixedStrategy (Option Bool) :=
  (StdSimplex.barycenter : MixedStrategy Bool).map some

/-- Cost of indefinite fair play from the active state. -/
noncomputable def playCost : ℝ := 1 / (2 * (1 - b.val))

private def vector (r : ℝ) (s : Bool) : ℝ := if s then 0 else r

private theorem absorbing (r : ℝ) (p : MixedStrategy (Option Bool)) (q : MixedStrategy Bool) :
    ((game b).auxiliary (vector r) true).expectedCost p q = 0 := by
  simp only [ZeroSumGame.expectedCost, auxiliary, game, iConvexComb_single, Bool.true_or,
    vector, ite_true, mul_zero, add_zero, iConvexComb_const]

private theorem exiting (r : ℝ) (q : MixedStrategy Bool) :
    ((game b).auxiliary (vector r) false).expectedCost (.single none) q = 1 := by
  simp only [ZeroSumGame.expectedCost, auxiliary, game, iConvexComb_single, Bool.false_or,
    Option.isNone_none, vector, Bool.false_eq_true, ite_false, ite_true, mul_zero, add_zero,
    iConvexComb_const]

private theorem fair_row (r : ℝ) (q : MixedStrategy Bool) :
    ((game b).auxiliary (vector r) false).expectedCost greedy q = 1 / 2 + b.val * r := by
  rw [← MatchingPennies.expectedCost_uniform_left q]
  simp only [ZeroSumGame.expectedCost, greedy, iConvexComb_map, auxiliary, game,
    iConvexComb_single, Bool.false_or, Option.isNone_some, vector, Bool.false_eq_true, ite_false,
    iConvexComb_add_const]

private theorem fair_col (r : ℝ) (u : Bool) :
    ((game b).auxiliary (vector r) false).expectedCost (.single (some u)) .barycenter =
      1 / 2 + b.val * r := by
  rw [← MatchingPennies.expectedCost_uniform_right (.single u)]
  simp only [ZeroSumGame.expectedCost, auxiliary, game, iConvexComb_single, Bool.false_or,
    Option.isNone_some, vector, Bool.false_eq_true, ite_false, iConvexComb_add_const]

private theorem fair_col_le (r : ℝ) (p : MixedStrategy (Option Bool)) :
    min (1 / 2 + b.val * r) 1 ≤
      ((game b).auxiliary (vector r) false).expectedCost p .barycenter := by
  let M := (game b).auxiliary (vector r) false
  let m := min (1 / 2 + b.val * r) 1
  have h (u : Option Bool) : m ≤ M.expectedCost (.single u) .barycenter := by
    cases u with
    | none => exact (min_le_right _ _).trans_eq (exiting b r _).symm
    | some u => exact (min_le_left _ _).trans_eq (fair_col b r u).symm
  have hl := iConvexComb_le_add p (f := fun _ => m)
    (g := fun u => M.expectedCost (.single u) .barycenter) (c := 0)
    (fun u _ => by rw [add_zero]; exact h u)
  simpa only [add_zero, iConvexComb_const, ZeroSumGame.expectedCost, iConvexComb_single] using hl

/-- Bellman update of an active cost `r` with zero continuation after absorption. -/
theorem shapley_active (r : ℝ) :
    (game b).shapley (fun s => if s then 0 else r) false = min (1 / 2 + b.val * r) 1 := by
  let M := (game b).auxiliary (vector r) false
  obtain ⟨p, hp⟩ : ∃ p, ∀ q, M.expectedCost p q = min (1 / 2 + b.val * r) 1 := by
    rcases le_total (1 / 2 + b.val * r) 1 with h | h
    · exact ⟨greedy, fun q => (fair_row b r q).trans (min_eq_left h).symm⟩
    · exact ⟨.single none, fun q => (exiting b r q).trans (min_eq_right h).symm⟩
  have hs : M.mixedExtension.IsSaddlePoint p .barycenter :=
    fun p' q => (hp q).le.trans (fair_col_le b r p')
  exact ((game b).shapley_eq_of_saddle hs).trans (hp _)

private theorem playCost_eq : 1 / 2 + b.val * playCost b = playCost b := by
  have h : 0 < 1 - b.val := sub_pos.mpr b.property.2
  unfold playCost
  field_simp
  ring

/-- Continuing costs strictly more than exiting exactly above discount one half. -/
theorem one_lt_playCost_iff : 1 < playCost b ↔ 1 / 2 < b.val := by
  rw [playCost, lt_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr b.property.2))]
  constructor <;> intro h <;> linarith

/-- The value at the active state is the cheaper of fair play and immediate exit.
The absorbing state has value zero. -/
theorem value_eq :
    (game b).value = fun s => if s then 0 else min (playCost b) 1 := by
  apply (game b).value_eq_of_fixedPoint
  funext s
  cases s with
  | false =>
    rw [shapley_active]
    change min _ _ = min (playCost b) 1
    rcases le_or_gt (playCost b) 1 with h | h
    · rw [min_eq_left h, playCost_eq, min_eq_left h]
    · rw [min_eq_right h.le, min_eq_right]
      linarith [(one_lt_playCost_iff b).mp h]
  | true =>
    have hs : ((game b).auxiliary (vector (min (playCost b) 1)) true).mixedExtension.IsSaddlePoint
        greedy .barycenter := fun p q => (absorbing b _ greedy q).le.trans (absorbing b _ p _).ge
    exact ((game b).shapley_eq_of_saddle hs).trans (absorbing b _ _ _)

/-- With no continuation, fair play and a fair column form a mixed saddle of cost one half. -/
theorem greedy_stage_saddle :
    ((game b).auxiliary 0 false).mixedExtension.IsSaddlePoint greedy .barycenter ∧
      ((game b).auxiliary 0 false).expectedCost greedy .barycenter = 1 / 2 := by
  have hz : (0 : Bool → ℝ) = vector 0 := by funext s; simp [vector]
  rw [hz]
  constructor
  · intro p q
    rw [ZeroSumGame.mixedExtension_cost, fair_row]
    simpa only [ZeroSumGame.mixedExtension_cost, mul_zero, add_zero,
      min_eq_left (by norm_num : (1 : ℝ) / 2 ≤ 1)] using fair_col_le b 0 p
  · rw [fair_row, mul_zero, add_zero]

variable (τ : Strategy Bool (Option Bool) Bool Bool)

/-- Against any column strategy, always playing a fair sign costs the geometric sum. -/
theorem greedy_cost :
    (game b).discountedCost false (stationary fun _ => greedy) τ = playCost b := by
  apply (game b).discountedCost_eq_of_auxiliary_eq _ _ _ (vector (playCost b))
  intro n a
  cases h : current a with
  | false => exact (fair_row b _ _).trans (playCost_eq b)
  | true => exact absorbing b _ _ _

/-- Exit forces cost one against every column strategy. -/
theorem exit_cost :
    (game b).discountedCost false (stationary fun _ => .single none) τ = 1 := by
  apply (game b).discountedCost_eq_of_auxiliary_eq _ _ _ (vector 1)
  intro n a
  cases h : current a with
  | false => exact exiting b _ _
  | true => exact absorbing b _ _ _

/-- Above the threshold, exit attains the value and strictly beats the greedy policy. -/
theorem exit_beats_greedy (hb : 1 / 2 < b.val) :
    (game b).discountedCost false (stationary fun _ => .single none) τ = (game b).value false ∧
      (game b).value false < (game b).discountedCost false (stationary fun _ => greedy) τ := by
  have h := (one_lt_playCost_iff b).mpr hb
  rw [exit_cost, greedy_cost, value_eq, min_eq_right h.le]
  exact ⟨rfl, h⟩

/-- Any strategy securing the value above the threshold must exit with probability
one at the initial active state. Off-path behavior is unrestricted. -/
theorem optimal_first_move (hb : 1 / 2 < b.val) (σ : Strategy Bool (Option Bool) Bool (Option Bool))
    (hσ : ∀ τ, (game b).discountedCost false σ τ ≤ (game b).value false) :
    σ 0 (false, Fin.elim0) = .single none := by
  let q : Strategy Bool (Option Bool) Bool Bool := stationary fun _ => .barycenter
  let M := (game b).auxiliary (vector 1) false
  let p := σ 0 (false, Fin.elim0)
  have hlo (p' : MixedStrategy (Option Bool)) : 1 ≤ M.expectedCost p' .barycenter := by
    have h := fair_col_le b 1 p'
    rwa [min_eq_right (by linarith : 1 ≤ 1 / 2 + b.val * 1)] at h
  have ht := (game b).estimate_le_discountedCost false σ q (vector 1) (by
    intro n a
    cases h : current a with
    | false => exact hlo _
    | true => exact (absorbing b _ _ _).ge) 1
  rw [estimate_one] at ht
  have hu : M.expectedCost p .barycenter ≤ 1 := by
    have h := ht.trans (hσ q)
    rw [value_eq, min_eq_right ((one_lt_playCost_iff b).mpr hb).le] at h
    exact h
  have hmin := (M.minimizes_expectedCost_iff p .barycenter).mp fun p' => hu.trans (hlo p')
  have only_exit (u : Option Bool) (hu : u ∈ p.weights.support) : u = none := by
    cases u with
    | none => rfl
    | some u =>
      have h := hmin _ hu none
      dsimp only [M] at h
      rw [fair_col, exiting] at h
      linarith
  obtain ⟨u, hu⟩ := p.support_weights_nonempty
  apply StdSimplex.support_weights_eq_singleton.mp
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨only_exit u hu ▸ hu, only_exit⟩

end

end GameTheoryLib.Examples.TwoState
