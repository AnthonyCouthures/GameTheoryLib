module

public import GameTheoryLib.Repeated.Learning.FictitiousPlay.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Switching actions in two-player fictitious play

Under the stay-on-best-response rule, a switch improves the payoff against the
opponent's last action. In an identical-payoff game, play settles at a pure Nash
equilibrium if the players never switch simultaneously.
-/

namespace GameTheoryLib.TwoPlayerGame

public section

open Convexity Filter Finset Function MathlibExtras NoRegret StrategicGame TwoPlayer

universe u

variable {A B : Type u} [Finite A] [Finite B] (G : TwoPlayerGame A B ℝ)

/-- Row's expected payoff from pure action `a` against the empirical beliefs after round `t`. -/
theorem expectedPayoff_beliefs_row (s : ℕ → G.toStrategicGame.Profile) (t : ℕ) (a : A) :
    G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .row (.single a)) .row =
      (∑ k ∈ range (t + 1), G.payoff₁ a (s k .col)) / ((t : ℝ) + 1) := by
  rw [G.expectedPayoff_deviate_row]
  let c : ℕ → B := fun k => s k .col
  change (empirical (Nat.succ_pos t) fun k => StdSimplex.single (R := ℝ) (c k)).iConvexComb
      (G.payoff₁ a) = _
  rw [iConvexComb_empirical]
  simp_rw [iConvexComb_single]
  push_cast
  rfl

/-- Column's expected payoff from pure action `b` against the empirical beliefs after round `t`. -/
theorem expectedPayoff_beliefs_col (s : ℕ → G.toStrategicGame.Profile) (t : ℕ) (b : B) :
    G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .col (.single b)) .col =
      (∑ k ∈ range (t + 1), G.payoff₂ (s k .row) b) / ((t : ℝ) + 1) := by
  rw [G.expectedPayoff_deviate_col]
  let r : ℕ → A := fun k => s k .row
  change (empirical (Nat.succ_pos t) fun k => StdSimplex.single (R := ℝ) (r k)).iConvexComb
      (fun a => G.payoff₂ a b) = _
  rw [iConvexComb_empirical]
  simp_rw [iConvexComb_single]
  push_cast
  rfl

/-- Two-player improvement principle (row player): under Footnote 6's tie-breaking rule,
whenever the row player switches to a new pure action, it strictly improves their payoff
against the column player's last action.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 3. -/
theorem payoff₁_lt_of_switch {s : ℕ → G.toStrategicGame.Profile}
    (hs : G.toStrategicGame.IsFictitiousPlay s)
    (hstay : G.toStrategicGame.StaysOnBestResponse s) {t : ℕ}
    (hsw : s (t + 1) .row ≠ s t .row) :
    G.payoff₁ (s t .row) (s t .col) < G.payoff₁ (s (t + 1) .row) (s t .col) := by
  have hnotbr : ¬ G.toStrategicGame.mixedExtension.IsBestResponse
      (G.toStrategicGame.beliefs s t) .row (.single (s t .row)) :=
    fun hbr => hsw (hstay t .row hbr)
  have hbr : G.toStrategicGame.mixedExtension.IsBestResponse
      (G.toStrategicGame.beliefs s t) .row (.single (s (t + 1) .row)) := hs t .row
  have hlt : G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .row (.single (s t .row))) .row <
      G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .row (.single (s (t + 1) .row))) .row := by
    by_contra hge
    refine hnotbr fun q => (hbr q).trans (not_lt.mp hge)
  rw [G.expectedPayoff_beliefs_row s t (s t .row),
    G.expectedPayoff_beliefs_row s t (s (t + 1) .row),
    div_lt_div_iff_of_pos_right (by positivity)] at hlt
  cases t with
  | zero => simpa using hlt
  | succ k =>
    have hprev := isFictitiousPlay_iff.mp hs k .row (s (k + 2) .row)
    rw [G.expectedPayoff_beliefs_row s k (s (k + 2) .row),
      G.expectedPayoff_beliefs_row s k (s (k + 1) .row),
      div_le_div_iff_of_pos_right (by positivity)] at hprev
    rw [sum_range_succ (n := k + 1), sum_range_succ (n := k + 1)] at hlt
    linarith only [hlt, hprev]

/-- Two-player improvement principle (column player): under Footnote 6's tie-breaking rule,
whenever the column player switches to a new pure action, it strictly improves their payoff
against the row player's last action.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 3. -/
theorem payoff₂_lt_of_switch {s : ℕ → G.toStrategicGame.Profile}
    (hs : G.toStrategicGame.IsFictitiousPlay s)
    (hstay : G.toStrategicGame.StaysOnBestResponse s) {t : ℕ}
    (hsw : s (t + 1) .col ≠ s t .col) :
    G.payoff₂ (s t .row) (s t .col) < G.payoff₂ (s t .row) (s (t + 1) .col) := by
  have hnotbr : ¬ G.toStrategicGame.mixedExtension.IsBestResponse
      (G.toStrategicGame.beliefs s t) .col (.single (s t .col)) :=
    fun hbr => hsw (hstay t .col hbr)
  have hbr : G.toStrategicGame.mixedExtension.IsBestResponse
      (G.toStrategicGame.beliefs s t) .col (.single (s (t + 1) .col)) := hs t .col
  have hlt : G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .col (.single (s t .col))) .col <
      G.toStrategicGame.expectedPayoff
        (deviate (G.toStrategicGame.beliefs s t) .col (.single (s (t + 1) .col))) .col := by
    by_contra hge
    refine hnotbr fun q => (hbr q).trans (not_lt.mp hge)
  rw [G.expectedPayoff_beliefs_col s t (s t .col),
    G.expectedPayoff_beliefs_col s t (s (t + 1) .col),
    div_lt_div_iff_of_pos_right (by positivity)] at hlt
  cases t with
  | zero => simpa using hlt
  | succ k =>
    have hprev := isFictitiousPlay_iff.mp hs k .col (s (k + 2) .col)
    rw [G.expectedPayoff_beliefs_col s k (s (k + 2) .col),
      G.expectedPayoff_beliefs_col s k (s (k + 1) .col),
      div_le_div_iff_of_pos_right (by positivity)] at hprev
    rw [sum_range_succ (n := k + 1), sum_range_succ (n := k + 1)] at hlt
    linarith only [hlt, hprev]

/-- In a finite two-player identical-payoff game under Footnote 6's tie-breaking rule, if the
two players never switch simultaneously, then the play is eventually constant at a pure Nash
equilibrium.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 3. -/
theorem eventually_const_of_no_simultaneous_switch {s : ℕ → G.toStrategicGame.Profile}
    (hid : G.payoff₁ = G.payoff₂)
    (hs : G.toStrategicGame.IsFictitiousPlay s)
    (hstay : G.toStrategicGame.StaysOnBestResponse s)
    (hnosim : ∀ t, s (t + 1) .row = s t .row ∨ s (t + 1) .col = s t .col) :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ ∧ ∀ᶠ t in atTop, s t = σ := by
  let u : ℕ → ℝ := fun t => G.payoff₁ (s t .row) (s t .col)
  have hstep (t : ℕ) : (s (t + 1) = s t ∧ u (t + 1) = u t) ∨ u t < u (t + 1) := by
    rcases hnosim t with hrow | hcol
    · by_cases hcol' : s (t + 1) .col = s t .col
      · left
        have heq : s (t + 1) = s t := funext fun i => by cases i <;> assumption
        exact ⟨heq, by simp [u, heq]⟩
      · right
        have hlt := G.payoff₂_lt_of_switch hs hstay hcol'
        rw [← hid] at hlt
        simpa only [u, hrow] using hlt
    · by_cases hrow' : s (t + 1) .row = s t .row
      · left
        have heq : s (t + 1) = s t := funext fun i => by cases i <;> assumption
        exact ⟨heq, by simp [u, heq]⟩
      · right
        have hlt := G.payoff₁_lt_of_switch hs hstay hrow'
        simpa only [u, hcol] using hlt
  have hmono : Monotone u := monotone_nat_of_le_succ fun t => by
    rcases hstep t with ⟨_, heq⟩ | hlt
    · exact heq.ge
    · exact hlt.le
  have hfin : (Set.range u).Finite :=
    ((Set.finite_univ.image fun p : A × B => G.payoff₁ p.1 p.2)).subset fun _ ⟨t, ht⟩ =>
      ⟨(s t .row, s t .col), Set.mem_univ _, ht⟩
  obtain ⟨M, ⟨T, hTM⟩, hMmax⟩ := hfin.exists_maximal ⟨u 0, 0, rfl⟩
  have hconst_u (t : ℕ) (ht : T ≤ t) : u t = u T := by
    have hle : u T ≤ u t := hmono ht
    have hnotlt : ¬ u T < u t := fun hlt => by
      have hge := hMmax (show u t ∈ Set.range u from ⟨t, rfl⟩) (hTM.symm ▸ hle)
      linarith only [hlt, hTM, hge]
    linarith only [hle, hnotlt]
  have hconst_s (t : ℕ) (ht : T ≤ t) : s t = s T := by
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rcases hstep k with ⟨heq, _⟩ | hlt
      · exact heq.trans ih
      · exfalso
        have h1 := hconst_u k hk
        have h2 := hconst_u (k + 1) (Nat.le_succ_of_le hk)
        linarith only [hlt, h1, h2]
  refine ⟨s T, ?_, eventually_atTop.mpr ⟨T, hconst_s⟩⟩
  let a₀ : A := s T .row
  let b₀ : B := s T .col
  have heq_prof : s T = G.profile a₀ b₀ := funext fun i => by cases i <;> rfl
  rw [heq_prof, G.isNashEquilibrium_iff]
  constructor
  · intro a'
    by_contra hlt
    push Not at hlt
    -- For large `t`, `s k = s T` on `[T, t]` dominates the prefix sum.
    let δ : ℝ := G.payoff₁ a' b₀ - G.payoff₁ a₀ b₀
    have hδ : 0 < δ := sub_pos.mpr hlt
    let P : ℝ := ∑ k ∈ range T, (G.payoff₁ a₀ (s k .col) - G.payoff₁ a' (s k .col))
    obtain ⟨m, hm⟩ := exists_nat_gt (P / δ)
    let t : ℕ := T + m
    have hbr := isFictitiousPlay_iff.mp hs t .row a'
    rw [hconst_s (t + 1) (by omega)] at hbr
    rw [G.expectedPayoff_beliefs_row s t a', G.expectedPayoff_beliefs_row s t a₀,
      div_le_div_iff_of_pos_right (by positivity)] at hbr
    have hsplit (x : A) : ∑ k ∈ range (t + 1), G.payoff₁ x (s k .col) =
        (∑ k ∈ range T, G.payoff₁ x (s k .col)) +
          ((m + 1 : ℕ) : ℝ) * G.payoff₁ x b₀ := by
      have h1 : range (t + 1) = range T ∪ Ico T (t + 1) := by
        ext k; simp only [mem_range, mem_union, mem_Ico]; omega
      rw [h1, sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
        rw [mem_range] at hk1; rw [mem_Ico] at hk2; omega)]
      congr 1
      have h2 : ∑ k ∈ Ico T (t + 1), G.payoff₁ x (s k .col) =
          ∑ _k ∈ Ico T (t + 1), G.payoff₁ x b₀ :=
        sum_congr rfl fun k hk => by rw [hconst_s k (mem_Ico.mp hk).1]
      rw [h2, sum_const, Nat.card_Ico]
      have hcard : t + 1 - T = m + 1 := by omega
      rw [hcard, nsmul_eq_mul]
    rw [hsplit a', hsplit a₀] at hbr
    have hm' : P < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    have hsum_sub : P = (∑ k ∈ range T, G.payoff₁ a₀ (s k .col)) -
        ∑ k ∈ range T, G.payoff₁ a' (s k .col) := by
      simp only [P, sum_sub_distrib]
    push_cast at hbr
    nlinarith only [hbr, hm', hsum_sub, hδ]
  · intro b'
    by_contra hlt
    push Not at hlt
    let δ : ℝ := G.payoff₂ a₀ b' - G.payoff₂ a₀ b₀
    have hδ : 0 < δ := sub_pos.mpr hlt
    let P : ℝ := ∑ k ∈ range T, (G.payoff₂ (s k .row) b₀ - G.payoff₂ (s k .row) b')
    obtain ⟨m, hm⟩ := exists_nat_gt (P / δ)
    let t : ℕ := T + m
    have hbr := isFictitiousPlay_iff.mp hs t .col b'
    rw [hconst_s (t + 1) (by omega)] at hbr
    rw [G.expectedPayoff_beliefs_col s t b', G.expectedPayoff_beliefs_col s t b₀,
      div_le_div_iff_of_pos_right (by positivity)] at hbr
    have hsplit (y : B) : ∑ k ∈ range (t + 1), G.payoff₂ (s k .row) y =
        (∑ k ∈ range T, G.payoff₂ (s k .row) y) +
          ((m + 1 : ℕ) : ℝ) * G.payoff₂ a₀ y := by
      have h1 : range (t + 1) = range T ∪ Ico T (t + 1) := by
        ext k; simp only [mem_range, mem_union, mem_Ico]; omega
      rw [h1, sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
        rw [mem_range] at hk1; rw [mem_Ico] at hk2; omega)]
      congr 1
      have h2 : ∑ k ∈ Ico T (t + 1), G.payoff₂ (s k .row) y =
          ∑ _k ∈ Ico T (t + 1), G.payoff₂ a₀ y :=
        sum_congr rfl fun k hk => by rw [hconst_s k (mem_Ico.mp hk).1]
      rw [h2, sum_const, Nat.card_Ico]
      have hcard : t + 1 - T = m + 1 := by omega
      rw [hcard, nsmul_eq_mul]
    rw [hsplit b', hsplit b₀] at hbr
    have hm' : P < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
    have hsum_sub : P = (∑ k ∈ range T, G.payoff₂ (s k .row) b₀) -
        ∑ k ∈ range T, G.payoff₂ (s k .row) b' := by
      simp only [P, sum_sub_distrib]
    push_cast at hbr
    nlinarith only [hbr, hm', hsum_sub, hδ]

end

end GameTheoryLib.TwoPlayerGame
