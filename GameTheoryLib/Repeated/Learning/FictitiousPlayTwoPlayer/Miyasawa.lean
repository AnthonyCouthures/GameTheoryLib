module

public import GameTheoryLib.Repeated.Learning.FictitiousPlay.Basic
public import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Classification

import GameTheoryLib.Repeated.Learning.FictitiousPlay.Potential
import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Gaps
import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer.Switching
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Miyasawa's theorem for nondegenerate 2×2 games

The zero-sum case follows from the limiting deviation gains. Best-response
equivalence transfers the zero-sum and identical-interest cases to all
nondegenerate games.
-/

namespace GameTheoryLib.TwoPlayerGame

public section

open Convexity Filter Finset Function MathlibExtras NoRegret StrategicGame Topology TwoPlayer

/-- Every nondegenerate 2×2 zero-sum game has the fictitious play property.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1 (2×2 case of Robinson's theorem). -/
theorem hasFictitiousPlayProperty_zeroSum (Z : ZeroSumGame (Fin 2) (Fin 2) ℝ)
    (h : Z.toTwoPlayerGame.IsNondegenerate) :
    Z.toStrategicGame.HasFictitiousPlayProperty := by
  let G := Z.toTwoPlayerGame
  change G.toStrategicGame.HasFictitiousPlayProperty
  set α := G.rowDiag
  have hα : α ≠ 0 := h.1
  intro s hs ε hε
  -- Work with row/col action indicator `0` (or swapped if `α < 0`).
  let flip : Bool := decide (α < 0)
  let rowAct : Fin 2 := if flip then 1 else 0
  let rowOther : Fin 2 := if flip then 0 else 1
  let α' : ℝ := |α|
  have hα' : 0 < α' := abs_pos.mpr hα
  let a00 := G.payoff₁ rowAct 0
  let a10 := G.payoff₁ rowOther 0
  let a01 := G.payoff₁ rowAct 1
  let a11 := G.payoff₁ rowOther 1
  have hα'_eq : a00 - a10 - a01 + a11 = α' := by
    by_cases hneg : α < 0
    · have hf : flip = true := by simp [flip, hneg]
      have habs : α' = -α := abs_of_neg hneg
      simp only [a00, a10, a01, a11, rowAct, rowOther, hf, ite_true, habs, α, rowDiag]
      ring
    · have hf : flip = false := by simp [flip, hneg]
      have habs : α' = α := abs_of_nonneg (not_lt.mp hneg)
      simp only [a00, a10, a01, a11, rowAct, rowOther, hf, Bool.false_eq_true, ite_false,
        habs, α, rowDiag]
  let pStar : ℝ := (a11 - a10) / α'
  let qStar : ℝ := (a11 - a01) / α'
  let rAct : ℕ → Fin 2 := fun t => s t .row
  let cAct : ℕ → Fin 2 := fun t => s t .col
  let pBel : ℕ → StdSimplex ℝ (Fin 2) := fun t => G.toStrategicGame.beliefs s t .row
  let qBel : ℕ → StdSimplex ℝ (Fin 2) := fun t => G.toStrategicGame.beliefs s t .col
  let u : ℕ → ℝ := fun t => if rAct t = rowAct then 1 else 0
  let w : ℕ → ℝ := fun t => if cAct t = 0 then 1 else 0
  have hu01 (t : ℕ) : u t = 0 ∨ u t = 1 := by dsimp only [u]; split_ifs <;> simp
  have hw01 (t : ℕ) : w t = 0 ∨ w t = 1 := by dsimp only [w]; split_ifs <;> simp
  have hrow_ne : rowAct ≠ rowOther := by dsimp only [rowAct, rowOther]; split_ifs <;> decide
  have hrow_eq_or (a : Fin 2) : a = rowAct ∨ a = rowOther := by
    dsimp only [rowAct, rowOther]; split_ifs <;> fin_cases a <;> simp
  -- Express belief probabilities as Cesàro averages of `u` and `w`.
  have hp_eq (t : ℕ) : (pBel t).weights rowAct =
      (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1) := by
    have hbel : pBel t =
        empirical (Nat.succ_pos t) fun k => StdSimplex.single (rAct k) := rfl
    rw [← iConvexComb_weights_single, hbel, iConvexComb_empirical]
    have h1 (k : ℕ) : (StdSimplex.single (R := ℝ) (rAct k)).weights rowAct = u k := by
      dsimp only [u]
      by_cases hk : rAct k = rowAct
      · simp [hk]
      · simp [hk, StdSimplex.weights_single]
    simp only [iConvexComb_single, h1]
    push_cast; rfl
  have hp_other (t : ℕ) : (pBel t).weights rowOther = 1 - (pBel t).weights rowAct := by
    have htot := (pBel t).total_of_fintype
    have h2 : ∑ a : Fin 2, (pBel t).weights a =
        (pBel t).weights rowAct + (pBel t).weights rowOther := by
      dsimp only [rowAct, rowOther]
      split_ifs
      · rw [Fin.sum_univ_two]; ring
      · rw [Fin.sum_univ_two]
    linarith only [htot, h2]
  have hq_eq (t : ℕ) : (qBel t).weights (0 : Fin 2) =
      (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1) := by
    have hbel : qBel t =
        empirical (Nat.succ_pos t) fun k => StdSimplex.single (cAct k) := rfl
    rw [← iConvexComb_weights_single, hbel, iConvexComb_empirical]
    have h1 (k : ℕ) : (StdSimplex.single (R := ℝ) (cAct k)).weights (0 : Fin 2) = w k := by
      dsimp only [w]
      by_cases hk : cAct k = 0
      · simp [hk]
      · simp [hk, StdSimplex.weights_single]
    simp only [iConvexComb_single, h1]
    push_cast; rfl
  have hq_other (t : ℕ) : (qBel t).weights (1 : Fin 2) = 1 - (qBel t).weights (0 : Fin 2) := by
    have htot := (qBel t).total_of_fintype
    rw [Fin.sum_univ_two] at htot
    linarith only [htot]
  -- Row and column pure payoff differences in terms of `p - pStar` and `q - qStar`.
  have hrow_diff (t : ℕ) :
      G.toStrategicGame.expectedPayoff
          (deviate (G.toStrategicGame.beliefs s t) .row (.single rowAct)) .row -
        G.toStrategicGame.expectedPayoff
          (deviate (G.toStrategicGame.beliefs s t) .row (.single rowOther)) .row =
      α' * ((qBel t).weights (0 : Fin 2) - qStar) := by
    rw [G.expectedPayoff_deviate_row _ rowAct, G.expectedPayoff_deviate_row _ rowOther]
    change (qBel t).iConvexComb (G.payoff₁ rowAct) -
        (qBel t).iConvexComb (G.payoff₁ rowOther) = _
    rw [iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hq_other]
    change _ * a00 + _ * a01 - (_ * a10 + _ * a11) = _
    dsimp only [qStar]
    field_simp
    rw [← hα'_eq]; ring
  have hcol_diff (t : ℕ) :
      G.toStrategicGame.expectedPayoff
          (deviate (G.toStrategicGame.beliefs s t) .col (.single (0 : Fin 2))) .col -
        G.toStrategicGame.expectedPayoff
          (deviate (G.toStrategicGame.beliefs s t) .col (.single (1 : Fin 2))) .col =
      -α' * ((pBel t).weights rowAct - pStar) := by
    rw [G.expectedPayoff_deviate_col _ (0 : Fin 2), G.expectedPayoff_deviate_col _ (1 : Fin 2)]
    change (pBel t).iConvexComb (fun a => G.payoff₂ a 0) -
        (pBel t).iConvexComb (fun a => G.payoff₂ a 1) = _
    rw [iConvexComb_eq_univ_sum, iConvexComb_eq_univ_sum]
    have hsum (j : Fin 2) : ∑ a : Fin 2, (pBel t).weights a * G.payoff₂ a j =
        (pBel t).weights rowAct * (-G.payoff₁ rowAct j) +
        (pBel t).weights rowOther * (-G.payoff₁ rowOther j) := by
      have hzs (a : Fin 2) : G.payoff₂ a j = -G.payoff₁ a j := by
        simp [G, ZeroSumGame.toTwoPlayerGame]
      simp only [hzs]
      dsimp only [rowAct, rowOther]
      split_ifs
      · rw [Fin.sum_univ_two]; ring
      · rw [Fin.sum_univ_two]
    rw [hsum 0, hsum 1, hp_other]
    change _ * (-a00) + _ * (-a10) - (_ * (-a01) + _ * (-a11)) = _
    dsimp only [pStar]
    field_simp
    rw [← hα'_eq]; ring
  -- Best-response implications on `u (t + 1)` and `w (t + 1)`.
  have hbrU_pos (t : ℕ) (hq : qStar < (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1)) :
      u (t + 1) = 1 := by
    rw [← hq_eq t] at hq
    have hlt : 0 < α' * ((qBel t).weights (0 : Fin 2) - qStar) :=
      mul_pos hα' (sub_pos.mpr hq)
    rw [← hrow_diff t] at hlt
    have hbr := isFictitiousPlay_iff.mp hs t .row rowAct
    have heq : rAct (t + 1) = rowAct := by
      rcases hrow_eq_or (rAct (t + 1)) with h | h
      · exact h
      · change G.toStrategicGame.expectedPayoff
            (deviate (G.toStrategicGame.beliefs s t) .row (.single rowAct)) .row ≤
          G.toStrategicGame.expectedPayoff
            (deviate (G.toStrategicGame.beliefs s t) .row (.single (rAct (t + 1)))) .row at hbr
        rw [h] at hbr; linarith only [hlt, hbr]
    simp [u, heq]
  have hbrU_neg (t : ℕ) (hq : (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1) < qStar) :
      u (t + 1) = 0 := by
    rw [← hq_eq t] at hq
    have hlt : α' * ((qBel t).weights (0 : Fin 2) - qStar) < 0 :=
      mul_neg_of_pos_of_neg hα' (sub_neg.mpr hq)
    rw [← hrow_diff t] at hlt
    have hbr := isFictitiousPlay_iff.mp hs t .row rowOther
    have heq : rAct (t + 1) = rowOther := by
      rcases hrow_eq_or (rAct (t + 1)) with h | h
      · change G.toStrategicGame.expectedPayoff
            (deviate (G.toStrategicGame.beliefs s t) .row (.single rowOther)) .row ≤
          G.toStrategicGame.expectedPayoff
            (deviate (G.toStrategicGame.beliefs s t) .row (.single (rAct (t + 1)))) .row at hbr
        rw [h] at hbr; linarith only [hlt, hbr]
      · exact h
    simp [u, heq, hrow_ne.symm]
  have hbrW_pos (t : ℕ) (hp : pStar < (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1)) :
      w (t + 1) = 0 := by
    rw [← hp_eq t] at hp
    have hlt : -α' * ((pBel t).weights rowAct - pStar) < 0 := by
      nlinarith only [hα', hp]
    rw [← hcol_diff t] at hlt
    have hbr := isFictitiousPlay_iff.mp hs t .col (1 : Fin 2)
    have hsplit : cAct (t + 1) = 0 ∨ cAct (t + 1) = 1 := by
      generalize cAct (t + 1) = c; fin_cases c <;> simp
    have heq : cAct (t + 1) = 1 := by
      rcases hsplit with hc | hc
      · change G.toStrategicGame.expectedPayoff
            (deviate (G.toStrategicGame.beliefs s t) .col (.single (1 : Fin 2))) .col ≤
          G.toStrategicGame.expectedPayoff
            (deviate (G.toStrategicGame.beliefs s t) .col (.single (cAct (t + 1)))) .col at hbr
        rw [hc] at hbr; linarith only [hlt, hbr]
      · exact hc
    simp [w, heq]
  have hbrW_neg (t : ℕ) (hp : (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1) < pStar) :
      w (t + 1) = 1 := by
    rw [← hp_eq t] at hp
    have hlt : 0 < -α' * ((pBel t).weights rowAct - pStar) := by
      nlinarith only [hα', hp]
    rw [← hcol_diff t] at hlt
    have hbr := isFictitiousPlay_iff.mp hs t .col (0 : Fin 2)
    have hsplit : cAct (t + 1) = 0 ∨ cAct (t + 1) = 1 := by
      generalize cAct (t + 1) = c; fin_cases c <;> simp
    have heq : cAct (t + 1) = 0 := by
      rcases hsplit with hc | hc
      · exact hc
      · change G.toStrategicGame.expectedPayoff
            (deviate (G.toStrategicGame.beliefs s t) .col (.single (0 : Fin 2))) .col ≤
          G.toStrategicGame.expectedPayoff
            (deviate (G.toStrategicGame.beliefs s t) .col (.single (cAct (t + 1)))) .col at hbr
        rw [hc] at hbr; linarith only [hlt, hbr]
    simp [w, heq]
  obtain ⟨hrow_lim, hcol_lim⟩ :=
    tendsto_gaps_zero_twoByTwo_pos hu01 hw01 hbrU_pos hbrU_neg hbrW_pos hbrW_neg
  filter_upwards [hrow_lim.eventually (gt_mem_nhds (div_pos hε hα')),
    hcol_lim.eventually (gt_mem_nhds (div_pos hε hα'))] with t hrt hct
  rw [lt_div_iff₀ hα'] at hrt hct
  rw [← hp_eq t, ← hq_eq t] at hrt hct
  intro i q
  change G.toStrategicGame.expectedPayoff (deviate (G.toStrategicGame.beliefs s t) i q) i ≤
    G.toStrategicGame.expectedPayoff (G.toStrategicGame.beliefs s t) i + ε
  cases i with
  | row =>
    have hpure (a : Fin 2) :
        G.toStrategicGame.expectedPayoff
            (deviate (G.toStrategicGame.beliefs s t) .row (.single a)) .row ≤
          G.toStrategicGame.expectedPayoff (G.toStrategicGame.beliefs s t) .row + ε := by
      have hcur : G.toStrategicGame.expectedPayoff (G.toStrategicGame.beliefs s t) .row =
          (pBel t).weights rowAct *
            G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .row (.single rowAct)) .row +
          (1 - (pBel t).weights rowAct) *
            G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .row (.single rowOther)) .row := by
        have hself := G.toStrategicGame.expectedPayoff_update (G.toStrategicGame.beliefs s t) .row
          (G.toStrategicGame.beliefs s t .row)
        simp only [deviate, update_eq_self] at hself
        rw [hself]
        change (pBel t).iConvexComb (fun x : Fin 2 =>
            G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .row (.single x)) .row) = _
        rw [iConvexComb_eq_univ_sum]
        have hsum : ∑ x : Fin 2, (pBel t).weights x *
            G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .row (.single x)) .row =
            (pBel t).weights rowAct *
              G.toStrategicGame.expectedPayoff
                (deviate (G.toStrategicGame.beliefs s t) .row (.single rowAct)) .row +
            (pBel t).weights rowOther *
              G.toStrategicGame.expectedPayoff
                (deviate (G.toStrategicGame.beliefs s t) .row (.single rowOther)) .row := by
          dsimp only [rowAct, rowOther]
          split_ifs
          · rw [Fin.sum_univ_two]; ring
          · rw [Fin.sum_univ_two]
        rw [hsum, hp_other]
      rw [hcur]
      rcases hrow_eq_or a with rfl | rfl
      · have hdiff : G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .row (.single rowAct)) .row -
            ((pBel t).weights rowAct *
              G.toStrategicGame.expectedPayoff
                (deviate (G.toStrategicGame.beliefs s t) .row (.single rowAct)) .row +
            (1 - (pBel t).weights rowAct) *
              G.toStrategicGame.expectedPayoff
                (deviate (G.toStrategicGame.beliefs s t) .row (.single rowOther)) .row) =
            (1 - (pBel t).weights rowAct) * (α' * ((qBel t).weights (0 : Fin 2) - qStar)) := by
          rw [← hrow_diff t]; ring
        have hle := le_max_left
          ((1 - (pBel t).weights rowAct) * ((qBel t).weights (0 : Fin 2) - qStar))
          (-(pBel t).weights rowAct * ((qBel t).weights (0 : Fin 2) - qStar))
        nlinarith only [hdiff, hle, hrt, hα']
      · have hdiff : G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .row (.single rowOther)) .row -
            ((pBel t).weights rowAct *
              G.toStrategicGame.expectedPayoff
                (deviate (G.toStrategicGame.beliefs s t) .row (.single rowAct)) .row +
            (1 - (pBel t).weights rowAct) *
              G.toStrategicGame.expectedPayoff
                (deviate (G.toStrategicGame.beliefs s t) .row (.single rowOther)) .row) =
            -(pBel t).weights rowAct * (α' * ((qBel t).weights (0 : Fin 2) - qStar)) := by
          rw [← hrow_diff t]; ring
        have hle := le_max_right
          ((1 - (pBel t).weights rowAct) * ((qBel t).weights (0 : Fin 2) - qStar))
          (-(pBel t).weights rowAct * ((qBel t).weights (0 : Fin 2) - qStar))
        nlinarith only [hdiff, hle, hrt, hα']
    rw [G.toStrategicGame.expectedPayoff_update]
    have := iConvexComb_le_add q (g := fun _ => G.toStrategicGame.expectedPayoff
      (G.toStrategicGame.beliefs s t) .row) (c := ε) fun a _ => hpure a
    rwa [iConvexComb_const] at this
  | col =>
    have hpure (b : Fin 2) :
        G.toStrategicGame.expectedPayoff
            (deviate (G.toStrategicGame.beliefs s t) .col (.single b)) .col ≤
          G.toStrategicGame.expectedPayoff (G.toStrategicGame.beliefs s t) .col + ε := by
      have hcur : G.toStrategicGame.expectedPayoff (G.toStrategicGame.beliefs s t) .col =
          (qBel t).weights (0 : Fin 2) *
            G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .col (.single (0 : Fin 2))) .col +
          (1 - (qBel t).weights (0 : Fin 2)) *
            G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .col (.single (1 : Fin 2))) .col := by
        have hself := G.toStrategicGame.expectedPayoff_update (G.toStrategicGame.beliefs s t) .col
          (G.toStrategicGame.beliefs s t .col)
        simp only [deviate, update_eq_self] at hself
        rw [hself]
        change (qBel t).iConvexComb (fun x : Fin 2 =>
            G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .col (.single x)) .col) = _
        rw [iConvexComb_eq_univ_sum, Fin.sum_univ_two]
        simp only [hq_other]
      rw [hcur]
      have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
      rcases hb with rfl | rfl
      · have hdiff : G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .col (.single (0 : Fin 2))) .col -
            ((qBel t).weights (0 : Fin 2) *
              G.toStrategicGame.expectedPayoff
                (deviate (G.toStrategicGame.beliefs s t) .col (.single (0 : Fin 2))) .col +
            (1 - (qBel t).weights (0 : Fin 2)) *
              G.toStrategicGame.expectedPayoff
                (deviate (G.toStrategicGame.beliefs s t) .col (.single (1 : Fin 2))) .col) =
            -(1 - (qBel t).weights (0 : Fin 2)) *
              (α' * ((pBel t).weights rowAct - pStar)) := by
          have hcd := hcol_diff t
          have h1 : -(1 - (qBel t).weights (0 : Fin 2)) *
              (α' * ((pBel t).weights rowAct - pStar)) =
              (1 - (qBel t).weights (0 : Fin 2)) *
                (-α' * ((pBel t).weights rowAct - pStar)) := by ring
          rw [h1, ← hcd]; ring
        have hle := le_max_right
          ((qBel t).weights (0 : Fin 2) * ((pBel t).weights rowAct - pStar))
          (-(1 - (qBel t).weights (0 : Fin 2)) * ((pBel t).weights rowAct - pStar))
        nlinarith only [hdiff, hle, hct, hα']
      · have hdiff : G.toStrategicGame.expectedPayoff
              (deviate (G.toStrategicGame.beliefs s t) .col (.single (1 : Fin 2))) .col -
            ((qBel t).weights (0 : Fin 2) *
              G.toStrategicGame.expectedPayoff
                (deviate (G.toStrategicGame.beliefs s t) .col (.single (0 : Fin 2))) .col +
            (1 - (qBel t).weights (0 : Fin 2)) *
              G.toStrategicGame.expectedPayoff
                (deviate (G.toStrategicGame.beliefs s t) .col (.single (1 : Fin 2))) .col) =
            (qBel t).weights (0 : Fin 2) *
              (α' * ((pBel t).weights rowAct - pStar)) := by
          have hcd := hcol_diff t
          have h1 : (qBel t).weights (0 : Fin 2) *
              (α' * ((pBel t).weights rowAct - pStar)) =
              -(qBel t).weights (0 : Fin 2) *
                (-α' * ((pBel t).weights rowAct - pStar)) := by ring
          rw [h1, ← hcd]; ring
        have hle := le_max_left
          ((qBel t).weights (0 : Fin 2) * ((pBel t).weights rowAct - pStar))
          (-(1 - (qBel t).weights (0 : Fin 2)) * ((pBel t).weights rowAct - pStar))
        nlinarith only [hdiff, hle, hct, hα']
    rw [G.toStrategicGame.expectedPayoff_update]
    have := iConvexComb_le_add q (g := fun _ => G.toStrategicGame.expectedPayoff
      (G.toStrategicGame.beliefs s t) .col) (c := ε) fun b _ => hpure b
    rwa [iConvexComb_const] at this

variable (G : TwoPlayerGame (Fin 2) (Fin 2) ℝ)

/-- Miyasawa's theorem for nondegenerate 2×2 games: every nondegenerate 2×2 game has the
fictitious play property.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
theorem IsNondegenerate.hasFictitiousPlayProperty (h : G.IsNondegenerate) :
    G.toStrategicGame.HasFictitiousPlayProperty := by
  let _ : ∀ i, Finite (G.toStrategicGame.strategy i) := fun i => by
    cases i <;> exact inferInstanceAs (Finite (Fin 2))
  rcases h.identicalInterests_or_zeroSum with hid | ⟨Z, hZ, hequiv⟩
  · exact hid.hasFictitiousPlayProperty
  · exact hequiv.hasFictitiousPlayProperty_iff.mpr (hasFictitiousPlayProperty_zeroSum Z hZ)

end

end GameTheoryLib.TwoPlayerGame
