module

public import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Switching

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FPPS is not invariant under increasing utility transformations

Consider the symmetric 2×2 game with payoffs `(3, 3)` at `(true, true)`, `(0, 1)` at
`(true, false)`, `(1, 0)` at `(false, true)`, and `(2, 2)` at `(false, false)`. Under
Footnote 6's tie-breaking rule (stay on the previous action if it is still a best response),
starting from `(true, false)` produces the period-4 cycle `(true, false)`, `(false, true)`,
`(false, true)`, `(true, false)`, … so the game does not have the fictitious play property in
strategies (FPPS).

Applying the single strictly increasing transformation `T x = x + 7 * max (x - 2) 0` to both
players' payoffs yields `(10, 10)` at `(true, true)` while leaving the other payoffs
unchanged. Every fictitious play of the transformed game settles at a pure Nash equilibrium
by round 2, so the transformed game has the FPPS. This disproves the claim in Remark 3 of
Monderer & Shapley (1996) that FPPS is invariant under all increasing utility
transformations. See `plans/MS96b-errata.md`.
-/

namespace GameTheoryLib.Examples.FictitiousPlayTransform

@[expose] public section

open Convexity Filter Finset MathlibExtras NoRegret StrategicGame TwoPlayer TwoPlayerGame

/-- A symmetric 2×2 coordination game whose mixed indifference point is `(1/2, 1/2)`. -/
def game : TwoPlayerGame Bool Bool ℝ where
  payoff₁
    | true, true => 3
    | true, false => 0
    | false, true => 1
    | false, false => 2
  payoff₂
    | true, true => 3
    | true, false => 1
    | false, true => 0
    | false, false => 2

/-- A strictly increasing utility transformation sending `0, 1, 2, 3` to `0, 1, 2, 10`. -/
def transform (x : ℝ) : ℝ := x + 7 * max (x - 2) 0

/-- `transform` is strictly increasing on `ℝ`. -/
theorem strictMono_transform : StrictMono transform := by
  intro x y hxy
  dsimp only [transform]
  have hmax : max (x - 2) 0 ≤ max (y - 2) 0 := max_le_max_right 0 (by linarith)
  linarith

/-- The game obtained by applying `transform` to both players' payoffs. -/
def transformed : TwoPlayerGame Bool Bool ℝ where
  payoff₁ a b := transform (game.payoff₁ a b)
  payoff₂ a b := transform (game.payoff₂ a b)

/-- Period-4 play `(true, false), (false, true), (false, true), (true, false), …`. -/
def cyclePlay (t : ℕ) : game.toStrategicGame.Profile :=
  if ((t + 1) / 2) % 2 = 0 then game.profile true false else game.profile false true

private def rAct {G : TwoPlayerGame Bool Bool ℝ} (s : ℕ → G.toStrategicGame.Profile) (t : ℕ) :
    Bool :=
  s t .row

private def cAct {G : TwoPlayerGame Bool Bool ℝ} (s : ℕ → G.toStrategicGame.Profile) (t : ℕ) :
    Bool :=
  s t .col

private def cnt (a : ℕ → Bool) (b : Bool) (t : ℕ) : ℝ :=
  ∑ k ∈ range (t + 1), if a k = b then (1 : ℝ) else 0

private theorem count_cyclePlay (t : ℕ) :
    cnt (rAct cyclePlay) true t = cnt (rAct cyclePlay) false t +
        (if t % 4 = 0 then 1 else if t % 4 = 2 then -1 else 0) ∧
    cnt (cAct cyclePlay) true t = cnt (cAct cyclePlay) false t +
        (if t % 4 = 0 then -1 else if t % 4 = 2 then 1 else 0) := by
  induction t with
  | zero =>
    simp [cnt, rAct, cAct, cyclePlay]
  | succ t ih =>
    simp only [cnt, sum_range_succ] at ih ⊢
    obtain ⟨ih1, ih2⟩ := ih
    have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
    rcases hmod with h | h | h | h
    · have h1 : (t + 1) % 4 = 1 := by omega
      have h2 : ((t + 1 + 1) / 2) % 2 = 1 := by omega
      simp only [h, h1, rAct, cAct, cyclePlay, h2, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide,
        ite_false, profile_row, profile_col, Bool.false_eq_true, Bool.true_eq_false,
        ite_true] at ih1 ih2 ⊢
      constructor <;> linarith
    · have h1 : (t + 1) % 4 = 2 := by omega
      have h2 : ((t + 1 + 1) / 2) % 2 = 1 := by omega
      simp only [h, h1, rAct, cAct, cyclePlay, h2, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide,
        show (2 : ℕ) ≠ 0 by decide, ite_false, profile_row, profile_col,
        Bool.false_eq_true, Bool.true_eq_false, ite_true] at ih1 ih2 ⊢
      constructor <;> linarith
    · have h1 : (t + 1) % 4 = 3 := by omega
      have h2 : ((t + 1 + 1) / 2) % 2 = 0 := by omega
      simp only [h, h1, rAct, cAct, cyclePlay, h2, show (2 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide, ite_true, profile_row,
        profile_col, Bool.false_eq_true, Bool.true_eq_false, ite_false] at ih1 ih2 ⊢
      constructor <;> linarith
    · have h1 : (t + 1) % 4 = 0 := by omega
      have h2 : ((t + 1 + 1) / 2) % 2 = 0 := by omega
      simp only [h, h1, rAct, cAct, cyclePlay, h2, show (3 : ℕ) ≠ 0 by decide,
        show (3 : ℕ) ≠ 2 by decide, ite_true, profile_row, profile_col,
        Bool.false_eq_true, Bool.true_eq_false, ite_false] at ih1 ih2 ⊢
      constructor <;> linarith

private theorem game_sum_row (s : ℕ → game.toStrategicGame.Profile) (t : ℕ) :
    (∑ k ∈ range (t + 1), game.payoff₁ true (s k .col)) -
      (∑ k ∈ range (t + 1), game.payoff₁ false (s k .col)) =
    2 * (cnt (cAct s) true t - cnt (cAct s) false t) := by
  simp only [cnt]
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change game.payoff₁ true (cAct s k) - game.payoff₁ false (cAct s k) = _
  cases cAct s k
  · simp [game]
  · simp [game]; norm_num

private theorem game_sum_col (s : ℕ → game.toStrategicGame.Profile) (t : ℕ) :
    (∑ k ∈ range (t + 1), game.payoff₂ (s k .row) true) -
      (∑ k ∈ range (t + 1), game.payoff₂ (s k .row) false) =
    2 * (cnt (rAct s) true t - cnt (rAct s) false t) := by
  simp only [cnt]
  rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  change game.payoff₂ (rAct s k) true - game.payoff₂ (rAct s k) false = _
  cases rAct s k
  · simp [game]
  · simp [game]; norm_num

/-- `cyclePlay` is a fictitious play of `game`. -/
theorem isFictitiousPlay_cyclePlay : game.toStrategicGame.IsFictitiousPlay cyclePlay := by
  refine isFictitiousPlay_iff.mpr fun t i b => ?_
  obtain ⟨hc1, hc2⟩ := count_cyclePlay t
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  cases i with
  | row =>
    let b' : Bool := b
    change game.toStrategicGame.expectedPayoff
        (deviate (game.toStrategicGame.beliefs cyclePlay t) .row (.single b')) .row ≤
      game.toStrategicGame.expectedPayoff
        (deviate (game.toStrategicGame.beliefs cyclePlay t) .row
          (.single (rAct cyclePlay (t + 1)))) .row
    rw [game.expectedPayoff_beliefs_row cyclePlay t b',
      game.expectedPayoff_beliefs_row cyclePlay t (rAct cyclePlay (t + 1)),
      div_le_div_iff_of_pos_right (by positivity)]
    have hdiff := game_sum_row cyclePlay t
    rcases hmod with h | h | h | h
    · have hnext : ((t + 1 + 1) / 2) % 2 = 1 := by omega
      have hact : rAct cyclePlay (t + 1) = false := by
        simp only [rAct, cyclePlay, hnext, Nat.one_ne_zero, ite_false, profile_row]
      simp only [h, ite_true] at hc2
      rw [hact]; cases b' <;> linarith
    · have hnext : ((t + 1 + 1) / 2) % 2 = 1 := by omega
      have hact : rAct cyclePlay (t + 1) = false := by
        simp only [rAct, cyclePlay, hnext, Nat.one_ne_zero, ite_false, profile_row]
      simp only [h, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide, ite_false] at hc2
      rw [hact]; cases b' <;> linarith
    · have hnext : ((t + 1 + 1) / 2) % 2 = 0 := by omega
      have hact : rAct cyclePlay (t + 1) = true := by
        simp only [rAct, cyclePlay, hnext, ite_true, profile_row]
      simp only [h, ite_true, ite_false, show (2 : ℕ) ≠ 0 by decide] at hc2
      rw [hact]; cases b' <;> linarith
    · have hnext : ((t + 1 + 1) / 2) % 2 = 0 := by omega
      have hact : rAct cyclePlay (t + 1) = true := by
        simp only [rAct, cyclePlay, hnext, ite_true, profile_row]
      simp only [h, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false] at hc2
      rw [hact]; cases b' <;> linarith
  | col =>
    let b' : Bool := b
    change game.toStrategicGame.expectedPayoff
        (deviate (game.toStrategicGame.beliefs cyclePlay t) .col (.single b')) .col ≤
      game.toStrategicGame.expectedPayoff
        (deviate (game.toStrategicGame.beliefs cyclePlay t) .col
          (.single (cAct cyclePlay (t + 1)))) .col
    rw [game.expectedPayoff_beliefs_col cyclePlay t b',
      game.expectedPayoff_beliefs_col cyclePlay t (cAct cyclePlay (t + 1)),
      div_le_div_iff_of_pos_right (by positivity)]
    have hdiff := game_sum_col cyclePlay t
    rcases hmod with h | h | h | h
    · have hnext : ((t + 1 + 1) / 2) % 2 = 1 := by omega
      have hact : cAct cyclePlay (t + 1) = true := by
        simp only [cAct, cyclePlay, hnext, Nat.one_ne_zero, ite_false, profile_col]
      simp only [h, ite_true] at hc1
      rw [hact]; cases b' <;> linarith
    · have hnext : ((t + 1 + 1) / 2) % 2 = 1 := by omega
      have hact : cAct cyclePlay (t + 1) = true := by
        simp only [cAct, cyclePlay, hnext, Nat.one_ne_zero, ite_false, profile_col]
      simp only [h, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide, ite_false] at hc1
      rw [hact]; cases b' <;> linarith
    · have hnext : ((t + 1 + 1) / 2) % 2 = 0 := by omega
      have hact : cAct cyclePlay (t + 1) = false := by
        simp only [cAct, cyclePlay, hnext, ite_true, profile_col]
      simp only [h, ite_true, ite_false, show (2 : ℕ) ≠ 0 by decide] at hc1
      rw [hact]; cases b' <;> linarith
    · have hnext : ((t + 1 + 1) / 2) % 2 = 0 := by omega
      have hact : cAct cyclePlay (t + 1) = false := by
        simp only [cAct, cyclePlay, hnext, ite_true, profile_col]
      simp only [h, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false] at hc1
      rw [hact]; cases b' <;> linarith

/-- `cyclePlay` obeys Footnote 6's tie-breaking rule in `game`. -/
theorem staysOnBestResponse_cyclePlay : game.toStrategicGame.StaysOnBestResponse cyclePlay := by
  intro t i hbr
  obtain ⟨hc1, hc2⟩ := count_cyclePlay t
  have hmod : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3 := by omega
  cases i with
  | row =>
    have hdiff := game_sum_row cyclePlay t
    rcases hmod with h | h | h | h
    · exfalso
      have hcur : ((t + 1) / 2) % 2 = 0 := by omega
      have h1 := hbr (.single (false : Bool))
      change game.toStrategicGame.expectedPayoff
          (deviate (game.toStrategicGame.beliefs cyclePlay t) .row (.single false)) .row ≤
        game.toStrategicGame.expectedPayoff
          (deviate (game.toStrategicGame.beliefs cyclePlay t) .row
            (.single (rAct cyclePlay t))) .row at h1
      simp only [h, ite_true] at hc2
      simp only [rAct, cyclePlay, hcur, ite_true, profile_row] at h1
      rw [game.expectedPayoff_beliefs_row cyclePlay t false,
        game.expectedPayoff_beliefs_row cyclePlay t true,
        div_le_div_iff_of_pos_right (by positivity)] at h1
      linarith
    · have hcur : ((t + 1) / 2) % 2 = 1 := by omega
      have hnext : ((t + 1 + 1) / 2) % 2 = 1 := by omega
      simp only [cyclePlay, hcur, hnext]
    · exfalso
      have hcur : ((t + 1) / 2) % 2 = 1 := by omega
      have h1 := hbr (.single (true : Bool))
      change game.toStrategicGame.expectedPayoff
          (deviate (game.toStrategicGame.beliefs cyclePlay t) .row (.single true)) .row ≤
        game.toStrategicGame.expectedPayoff
          (deviate (game.toStrategicGame.beliefs cyclePlay t) .row
            (.single (rAct cyclePlay t))) .row at h1
      simp only [h, ite_true, ite_false, show (2 : ℕ) ≠ 0 by decide] at hc2
      simp only [rAct, cyclePlay, hcur, Nat.one_ne_zero, ite_false, profile_row] at h1
      rw [game.expectedPayoff_beliefs_row cyclePlay t true,
        game.expectedPayoff_beliefs_row cyclePlay t false,
        div_le_div_iff_of_pos_right (by positivity)] at h1
      linarith
    · have hcur : ((t + 1) / 2) % 2 = 0 := by omega
      have hnext : ((t + 1 + 1) / 2) % 2 = 0 := by omega
      simp only [cyclePlay, hcur, hnext]
  | col =>
    have hdiff := game_sum_col cyclePlay t
    rcases hmod with h | h | h | h
    · exfalso
      have hcur : ((t + 1) / 2) % 2 = 0 := by omega
      have h1 := hbr (.single (true : Bool))
      change game.toStrategicGame.expectedPayoff
          (deviate (game.toStrategicGame.beliefs cyclePlay t) .col (.single true)) .col ≤
        game.toStrategicGame.expectedPayoff
          (deviate (game.toStrategicGame.beliefs cyclePlay t) .col
            (.single (cAct cyclePlay t))) .col at h1
      simp only [h, ite_true] at hc1
      simp only [cAct, cyclePlay, hcur, ite_true, profile_col] at h1
      rw [game.expectedPayoff_beliefs_col cyclePlay t true,
        game.expectedPayoff_beliefs_col cyclePlay t false,
        div_le_div_iff_of_pos_right (by positivity)] at h1
      linarith
    · have hcur : ((t + 1) / 2) % 2 = 1 := by omega
      have hnext : ((t + 1 + 1) / 2) % 2 = 1 := by omega
      simp only [cyclePlay, hcur, hnext]
    · exfalso
      have hcur : ((t + 1) / 2) % 2 = 1 := by omega
      have h1 := hbr (.single (false : Bool))
      change game.toStrategicGame.expectedPayoff
          (deviate (game.toStrategicGame.beliefs cyclePlay t) .col (.single false)) .col ≤
        game.toStrategicGame.expectedPayoff
          (deviate (game.toStrategicGame.beliefs cyclePlay t) .col
            (.single (cAct cyclePlay t))) .col at h1
      simp only [h, ite_true, ite_false, show (2 : ℕ) ≠ 0 by decide] at hc1
      simp only [cAct, cyclePlay, hcur, Nat.one_ne_zero, ite_false, profile_col] at h1
      rw [game.expectedPayoff_beliefs_col cyclePlay t false,
        game.expectedPayoff_beliefs_col cyclePlay t true,
        div_le_div_iff_of_pos_right (by positivity)] at h1
      linarith
    · have hcur : ((t + 1) / 2) % 2 = 0 := by omega
      have hnext : ((t + 1 + 1) / 2) % 2 = 0 := by omega
      simp only [cyclePlay, hcur, hnext]

/-- `game` does not have the FPPS. -/
theorem not_hasFPPS_game : ¬ game.toStrategicGame.HasFPPS := by
  intro hfpps
  obtain ⟨σ, _, hconst⟩ := hfpps cyclePlay isFictitiousPlay_cyclePlay staysOnBestResponse_cyclePlay
  obtain ⟨T, hT⟩ := eventually_atTop.mp hconst
  have h1 : rAct cyclePlay (4 * T) = σ .row := congrFun (hT (4 * T) (by omega)) .row
  have h2 : rAct cyclePlay (4 * T + 1) = σ .row := congrFun (hT (4 * T + 1) (by omega)) .row
  have hmod1 : ((4 * T + 1) / 2) % 2 = 0 := by omega
  have hmod2 : ((4 * T + 1 + 1) / 2) % 2 = 1 := by omega
  have h1' : rAct cyclePlay (4 * T) = true := by
    simp only [rAct, cyclePlay, hmod1, ite_true, profile_row]
  have h2' : rAct cyclePlay (4 * T + 1) = false := by
    simp only [rAct, cyclePlay, hmod2, Nat.one_ne_zero, ite_false, profile_row]
  have heq : (false : Bool) = true := by
    rw [← h2', h2, ← h1, h1']
  exact Bool.false_ne_true heq

private theorem transformed_row_diff (s : ℕ → transformed.toStrategicGame.Profile) (t : ℕ) :
    (∑ k ∈ range (t + 1), transformed.payoff₁ true (s k .col)) -
      (∑ k ∈ range (t + 1), transformed.payoff₁ false (s k .col)) =
    9 * cnt (cAct s) true t - 2 * cnt (cAct s) false t := by
  simp only [cnt]
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  change transformed.payoff₁ true (cAct s k) - transformed.payoff₁ false (cAct s k) = _
  cases cAct s k
  · simp [transformed, game, transform]
  · simp [transformed, game, transform]; norm_num

private theorem transformed_col_diff (s : ℕ → transformed.toStrategicGame.Profile) (t : ℕ) :
    (∑ k ∈ range (t + 1), transformed.payoff₂ (s k .row) true) -
      (∑ k ∈ range (t + 1), transformed.payoff₂ (s k .row) false) =
    9 * cnt (rAct s) true t - 2 * cnt (rAct s) false t := by
  simp only [cnt]
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  change transformed.payoff₂ (rAct s k) true - transformed.payoff₂ (rAct s k) false = _
  cases rAct s k
  · simp [transformed, game, transform]
  · simp [transformed, game, transform]; norm_num

private theorem transformed_isNash_tt :
    transformed.toStrategicGame.IsNashEquilibrium (transformed.profile true true) := by
  rw [transformed.isNashEquilibrium_iff]
  constructor
  · intro x; cases x
    · simp [transformed, game, transform]; norm_num
    · simp [transformed, game, transform]
  · intro x; cases x
    · simp [transformed, game, transform]; norm_num
    · simp [transformed, game, transform]

private theorem transformed_isNash_ff :
    transformed.toStrategicGame.IsNashEquilibrium (transformed.profile false false) := by
  rw [transformed.isNashEquilibrium_iff]
  constructor <;> intro x <;> cases x <;> simp [transformed, game, transform]

private theorem cnt_const_eq {a : ℕ → Bool} {b : Bool} {t : ℕ}
    (h : ∀ k ≤ t, a k = b) : cnt a b t = (t : ℝ) + 1 ∧ cnt a (!b) t = 0 := by
  constructor
  · simp only [cnt]
    have h1 : ∀ k ∈ range (t + 1), (if a k = b then (1 : ℝ) else 0) = 1 := fun k hk => by
      simp [h k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
    rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul, mul_one]
    push_cast; rfl
  · simp only [cnt]
    exact sum_eq_zero fun k hk => by
      have hk' := h k (Nat.lt_succ_iff.mp (mem_range.mp hk))
      cases b <;> simp [hk']

private theorem cnt_one_false {a : ℕ → Bool} {m : ℕ} (hm : 2 ≤ m)
    (h01 : (a 0 = true ∧ a 1 = false) ∨ (a 0 = false ∧ a 1 = true))
    (hprev : ∀ k, 2 ≤ k → k ≤ m → a k = true) :
    cnt a true m = (m : ℝ) ∧ cnt a false m = 1 := by
  have hsplit : range (m + 1) = {0, 1} ∪ Ico 2 (m + 1) := by
    ext k; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Ico 2 (m + 1)) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 => by
      simp only [mem_insert, mem_singleton] at hk1; rw [mem_Ico] at hk2; omega
  have hIco_t : (∑ k ∈ Ico 2 (m + 1), if a k = true then (1 : ℝ) else 0) = (m : ℝ) - 1 := by
    have h1 : ∀ k ∈ Ico 2 (m + 1), (if a k = true then (1 : ℝ) else 0) = 1 := fun k hk => by
      have hk1 := (mem_Ico.mp hk).1
      have hk2 := (mem_Ico.mp hk).2
      simp [hprev k hk1 (by omega)]
    rw [sum_congr rfl h1, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have hnat : m + 1 - 2 = m - 1 := by omega
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hIco_f : (∑ k ∈ Ico 2 (m + 1), if a k = false then (1 : ℝ) else 0) = 0 :=
    sum_eq_zero fun k hk => by
      have hk1 := (mem_Ico.mp hk).1
      have hk2 := (mem_Ico.mp hk).2
      simp [hprev k hk1 (by omega)]
  constructor
  · simp only [cnt]
    rw [hsplit, sum_union hdisj, sum_pair (by decide), hIco_t]
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]
  · simp only [cnt]
    rw [hsplit, sum_union hdisj, sum_pair (by decide), hIco_f]
    rcases h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> simp [h0, h1]

/-- Every fictitious play of `transformed` settles at a pure Nash equilibrium by round 2, so
`transformed` has the FPPS.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 3 (counterexample to FPPS invariance under increasing
transformations). -/
theorem hasFPPS_transformed : transformed.toStrategicGame.HasFPPS := by
  intro s hs _
  have hrow_br (t : ℕ) (hpos : 0 < 9 * cnt (cAct s) true t - 2 * cnt (cAct s) false t) :
      rAct s (t + 1) = true := by
    have hbr := isFictitiousPlay_iff.mp hs t .row (true : Bool)
    change transformed.toStrategicGame.expectedPayoff
        (deviate (transformed.toStrategicGame.beliefs s t) .row (.single true)) .row ≤
      transformed.toStrategicGame.expectedPayoff
        (deviate (transformed.toStrategicGame.beliefs s t) .row
          (.single (rAct s (t + 1)))) .row at hbr
    rw [transformed.expectedPayoff_beliefs_row s t true,
      transformed.expectedPayoff_beliefs_row s t (rAct s (t + 1)),
      div_le_div_iff_of_pos_right (by positivity)] at hbr
    have hd := transformed_row_diff s t
    cases h : rAct s (t + 1)
    · rw [h] at hbr; linarith
    · rfl
  have hrow_br_f (t : ℕ) (hneg : 9 * cnt (cAct s) true t - 2 * cnt (cAct s) false t < 0) :
      rAct s (t + 1) = false := by
    have hbr := isFictitiousPlay_iff.mp hs t .row (false : Bool)
    change transformed.toStrategicGame.expectedPayoff
        (deviate (transformed.toStrategicGame.beliefs s t) .row (.single false)) .row ≤
      transformed.toStrategicGame.expectedPayoff
        (deviate (transformed.toStrategicGame.beliefs s t) .row
          (.single (rAct s (t + 1)))) .row at hbr
    rw [transformed.expectedPayoff_beliefs_row s t false,
      transformed.expectedPayoff_beliefs_row s t (rAct s (t + 1)),
      div_le_div_iff_of_pos_right (by positivity)] at hbr
    have hd := transformed_row_diff s t
    cases h : rAct s (t + 1)
    · rfl
    · rw [h] at hbr; linarith
  have hcol_br (t : ℕ) (hpos : 0 < 9 * cnt (rAct s) true t - 2 * cnt (rAct s) false t) :
      cAct s (t + 1) = true := by
    have hbr := isFictitiousPlay_iff.mp hs t .col (true : Bool)
    change transformed.toStrategicGame.expectedPayoff
        (deviate (transformed.toStrategicGame.beliefs s t) .col (.single true)) .col ≤
      transformed.toStrategicGame.expectedPayoff
        (deviate (transformed.toStrategicGame.beliefs s t) .col
          (.single (cAct s (t + 1)))) .col at hbr
    rw [transformed.expectedPayoff_beliefs_col s t true,
      transformed.expectedPayoff_beliefs_col s t (cAct s (t + 1)),
      div_le_div_iff_of_pos_right (by positivity)] at hbr
    have hd := transformed_col_diff s t
    cases h : cAct s (t + 1)
    · rw [h] at hbr; linarith
    · rfl
  have hcol_br_f (t : ℕ) (hneg : 9 * cnt (rAct s) true t - 2 * cnt (rAct s) false t < 0) :
      cAct s (t + 1) = false := by
    have hbr := isFictitiousPlay_iff.mp hs t .col (false : Bool)
    change transformed.toStrategicGame.expectedPayoff
        (deviate (transformed.toStrategicGame.beliefs s t) .col (.single false)) .col ≤
      transformed.toStrategicGame.expectedPayoff
        (deviate (transformed.toStrategicGame.beliefs s t) .col
          (.single (cAct s (t + 1)))) .col at hbr
    rw [transformed.expectedPayoff_beliefs_col s t false,
      transformed.expectedPayoff_beliefs_col s t (cAct s (t + 1)),
      div_le_div_iff_of_pos_right (by positivity)] at hbr
    have hd := transformed_col_diff s t
    cases h : cAct s (t + 1)
    · rfl
    · rw [h] at hbr; linarith
  have hprof (t : ℕ) (a b : Bool) (hr : rAct s t = a) (hc : cAct s t = b) :
      s t = transformed.profile a b := by
    funext i; cases i
    · exact hr
    · exact hc
  cases h0r : rAct s 0 <;> cases h0c : cAct s 0
  · -- Starts at `(false, false)`: stays at `(false, false)` forever.
    have hstrong : ∀ n, ∀ k ≤ n, s k = transformed.profile false false := by
      intro n
      induction n with
      | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact hprof 0 false false h0r h0c
      | succ n ih =>
        intro k hk
        rcases hk.eq_or_lt with rfl | hlt
        · have hc_cnt := cnt_const_eq (a := cAct s) (b := false) (t := n) fun j hj => by
            dsimp only [cAct]; rw [ih j hj]; rfl
          have hr_cnt := cnt_const_eq (a := rAct s) (b := false) (t := n) fun j hj => by
            dsimp only [rAct]; rw [ih j hj]; rfl
          simp only [Bool.not_false] at hc_cnt hr_cnt
          have hsr : rAct s (n + 1) = false := hrow_br_f n (by
            rw [hc_cnt.1, hc_cnt.2]; linarith [Nat.cast_nonneg (α := ℝ) n])
          have hsc : cAct s (n + 1) = false := hcol_br_f n (by
            rw [hr_cnt.1, hr_cnt.2]; linarith [Nat.cast_nonneg (α := ℝ) n])
          exact hprof (n + 1) false false hsr hsc
        · exact ih k (by omega)
    exact ⟨transformed.profile false false, transformed_isNash_ff,
      Eventually.of_forall fun t => hstrong t t le_rfl⟩
  · -- Starts at `(false, true)`: round 1 is `(true, false)`, then `(true, true)` from round 2 on.
    have h1r : rAct s 1 = true := hrow_br 0 (by
      simp only [cnt, Nat.zero_add, range_one, sum_singleton, h0c]; norm_num)
    have h1c : cAct s 1 = false := hcol_br_f 0 (by
      simp only [cnt, Nat.zero_add, range_one, sum_singleton, h0r]; norm_num)
    have h2 : s 2 = transformed.profile true true := by
      have h2r : rAct s 2 = true := hrow_br 1 (by
        simp only [cnt, sum_range_succ, range_one, sum_singleton, h0c, h1c]; norm_num)
      have h2c : cAct s 2 = true := hcol_br 1 (by
        simp only [cnt, sum_range_succ, range_one, sum_singleton, h0r, h1r]; norm_num)
      exact hprof 2 true true h2r h2c
    have hstrong : ∀ n, ∀ k, 2 ≤ k → k ≤ n → s k = transformed.profile true true := by
      intro n
      induction n with
      | zero => intro k hk1 hk2; omega
      | succ n ih =>
        intro k hk1 hk2
        rcases hk2.eq_or_lt with rfl | hlt
        · rcases (show 2 = n + 1 ∨ 2 ≤ n by omega) with h2n | hn2
          · rw [← h2n]; exact h2
          · have hc_cnt := cnt_one_false hn2 (Or.inl ⟨h0c, h1c⟩) fun j hj1 hj2 => by
              dsimp only [cAct]; rw [ih j hj1 hj2]; rfl
            have hr_cnt := cnt_one_false hn2 (Or.inr ⟨h0r, h1r⟩) fun j hj1 hj2 => by
              dsimp only [rAct]; rw [ih j hj1 hj2]; rfl
            have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            have hsr : rAct s (n + 1) = true := hrow_br n (by rw [hc_cnt.1, hc_cnt.2]; linarith)
            have hsc : cAct s (n + 1) = true := hcol_br n (by rw [hr_cnt.1, hr_cnt.2]; linarith)
            exact hprof (n + 1) true true hsr hsc
        · exact ih k hk1 (by omega)
    exact ⟨transformed.profile true true, transformed_isNash_tt,
      eventually_atTop.mpr ⟨2, fun t ht => hstrong t t ht le_rfl⟩⟩
  · -- Starts at `(true, false)`: round 1 is `(false, true)`, then `(true, true)` from round 2 on.
    have h1r : rAct s 1 = false := hrow_br_f 0 (by
      simp only [cnt, Nat.zero_add, range_one, sum_singleton, h0c]; norm_num)
    have h1c : cAct s 1 = true := hcol_br 0 (by
      simp only [cnt, Nat.zero_add, range_one, sum_singleton, h0r]; norm_num)
    have h2 : s 2 = transformed.profile true true := by
      have h2r : rAct s 2 = true := hrow_br 1 (by
        simp only [cnt, sum_range_succ, range_one, sum_singleton, h0c, h1c]; norm_num)
      have h2c : cAct s 2 = true := hcol_br 1 (by
        simp only [cnt, sum_range_succ, range_one, sum_singleton, h0r, h1r]; norm_num)
      exact hprof 2 true true h2r h2c
    have hstrong : ∀ n, ∀ k, 2 ≤ k → k ≤ n → s k = transformed.profile true true := by
      intro n
      induction n with
      | zero => intro k hk1 hk2; omega
      | succ n ih =>
        intro k hk1 hk2
        rcases hk2.eq_or_lt with rfl | hlt
        · rcases (show 2 = n + 1 ∨ 2 ≤ n by omega) with h2n | hn2
          · rw [← h2n]; exact h2
          · have hc_cnt := cnt_one_false hn2 (Or.inr ⟨h0c, h1c⟩) fun j hj1 hj2 => by
              dsimp only [cAct]; rw [ih j hj1 hj2]; rfl
            have hr_cnt := cnt_one_false hn2 (Or.inl ⟨h0r, h1r⟩) fun j hj1 hj2 => by
              dsimp only [rAct]; rw [ih j hj1 hj2]; rfl
            have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
            have hsr : rAct s (n + 1) = true := hrow_br n (by rw [hc_cnt.1, hc_cnt.2]; linarith)
            have hsc : cAct s (n + 1) = true := hcol_br n (by rw [hr_cnt.1, hr_cnt.2]; linarith)
            exact hprof (n + 1) true true hsr hsc
        · exact ih k hk1 (by omega)
    exact ⟨transformed.profile true true, transformed_isNash_tt,
      eventually_atTop.mpr ⟨2, fun t ht => hstrong t t ht le_rfl⟩⟩
  · -- Starts at `(true, true)`: stays at `(true, true)` forever.
    have hstrong : ∀ n, ∀ k ≤ n, s k = transformed.profile true true := by
      intro n
      induction n with
      | zero => intro k hk; rw [Nat.le_zero.mp hk]; exact hprof 0 true true h0r h0c
      | succ n ih =>
        intro k hk
        rcases hk.eq_or_lt with rfl | hlt
        · have hc_cnt := cnt_const_eq (a := cAct s) (b := true) (t := n) fun j hj => by
            dsimp only [cAct]; rw [ih j hj]; rfl
          have hr_cnt := cnt_const_eq (a := rAct s) (b := true) (t := n) fun j hj => by
            dsimp only [rAct]; rw [ih j hj]; rfl
          simp only [Bool.not_true] at hc_cnt hr_cnt
          have hsr : rAct s (n + 1) = true := hrow_br n (by
            rw [hc_cnt.1, hc_cnt.2]; linarith [Nat.cast_nonneg (α := ℝ) n])
          have hsc : cAct s (n + 1) = true := hcol_br n (by
            rw [hr_cnt.1, hr_cnt.2]; linarith [Nat.cast_nonneg (α := ℝ) n])
          exact hprof (n + 1) true true hsr hsc
        · exact ih k (by omega)
    exact ⟨transformed.profile true true, transformed_isNash_tt,
      Eventually.of_forall fun t => hstrong t t le_rfl⟩

end

end GameTheoryLib.Examples.FictitiousPlayTransform
