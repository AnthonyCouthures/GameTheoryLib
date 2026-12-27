module

public import GameTheoryLib.NormalForm.Decomposition.Bimatrix
public import GameTheoryLib.Repeated.Learning.FictitiousPlay

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fictitious play in two-player and 2×2 games

Two-player fictitious play satisfies the improvement principle of Monderer & Sela under the
stay-on-best-response tie-breaking rule: whenever a player switches action, the new action
strictly improves their payoff against the opponent's last action. In an identical-payoff
two-player game, avoiding simultaneous switches therefore forces the play to settle at a pure
Nash equilibrium.

For 2×2 games, every nondegenerate game (with nonzero diagonal payoff differences for both
players) is best-response equivalent in mixed strategies either to an identical-payoff game
or to a zero-sum game. Proving the fictitious play property for nondegenerate 2×2 zero-sum
games then yields Miyasawa's theorem for all nondegenerate 2×2 games.
-/

namespace GameTheoryLib.TwoPlayerGame

public section

open Convexity Filter Finset Function MathlibExtras NoRegret StrategicGame Topology TwoPlayer

section General

variable {A B : Type u} [Fintype A] [Fintype B] (G : TwoPlayerGame A B ℝ)

/-- Expected payoff of the row player in a two-player game. -/
theorem expectedPayoff_row (μ : G.toStrategicGame.mixedExtension.Profile) :
    G.toStrategicGame.expectedPayoff μ .row =
      ∑ a : A, ∑ b : B, (μ .row).weights a * (μ .col).weights b * G.payoff₁ a b := by
  let _ : ∀ j, Fintype (G.toStrategicGame.strategy j) := fun j => by cases j <;> assumption
  have he : Function.Bijective fun p : A × B => G.profile p.1 p.2 :=
    ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => Prod.ext (congrFun h .row) (congrFun h .col),
      fun σ => ⟨(σ .row, σ .col), funext fun i => by cases i <;> rfl⟩⟩
  rw [G.toStrategicGame.expectedPayoff_eq_sum]
  refine (Fintype.sum_bijective _ he _ _ fun _ => rfl).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hprod : (∏ j : TwoPlayer, (μ j).weights (G.profile a b j)) =
      (μ .row).weights a * (μ .col).weights b := by
    change ∏ j ∈ ({row, col} : Finset TwoPlayer), _ = _
    simp
  rw [hprod]
  rfl

/-- Expected payoff of the column player in a two-player game. -/
theorem expectedPayoff_col (μ : G.toStrategicGame.mixedExtension.Profile) :
    G.toStrategicGame.expectedPayoff μ .col =
      ∑ a : A, ∑ b : B, (μ .row).weights a * (μ .col).weights b * G.payoff₂ a b := by
  let _ : ∀ j, Fintype (G.toStrategicGame.strategy j) := fun j => by cases j <;> assumption
  have he : Function.Bijective fun p : A × B => G.profile p.1 p.2 :=
    ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h => Prod.ext (congrFun h .row) (congrFun h .col),
      fun σ => ⟨(σ .row, σ .col), funext fun i => by cases i <;> rfl⟩⟩
  rw [G.toStrategicGame.expectedPayoff_eq_sum]
  refine (Fintype.sum_bijective _ he _ _ fun _ => rfl).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have hprod : (∏ j : TwoPlayer, (μ j).weights (G.profile a b j)) =
      (μ .row).weights a * (μ .col).weights b := by
    change ∏ j ∈ ({row, col} : Finset TwoPlayer), _ = _
    simp
  rw [hprod]
  rfl

private theorem iConvexComb_eq_sum_univ {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι) (f : ι → ℝ) :
    p.iConvexComb f = ∑ x : ι, p.weights x * f x := by
  rw [iConvexComb_eq_sum]
  change p.weights.sum (fun i r => r • f i) = _
  rw [Finsupp.sum_fintype _ _ (fun x => zero_smul ℝ (f x))]
  simp [smul_eq_mul]

end General

section GeneralFinite

variable {A B : Type u} [Finite A] [Finite B] (G : TwoPlayerGame A B ℝ)

/-- Row's expected payoff from playing pure action `a` against mixed beliefs `μ`. -/
theorem expectedPayoff_deviate_row (μ : G.toStrategicGame.mixedExtension.Profile) (a : A) :
    G.toStrategicGame.expectedPayoff (deviate μ .row (.single a)) .row =
      (μ .col : StdSimplex ℝ B).iConvexComb (G.payoff₁ a) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  classical
  let μcol : StdSimplex ℝ B := μ .col
  rw [G.expectedPayoff_row]
  change _ = μcol.iConvexComb (G.payoff₁ a)
  rw [iConvexComb_eq_sum_univ]
  have hrow (a' : A) :
      (deviate μ .row (.single a) .row).weights a' = if a' = a then 1 else 0 := by
    change (StdSimplex.single (R := ℝ) a).weights a' = _
    by_cases h : a' = a
    · simp [h]
    · simp [h, StdSimplex.weights_single]
  have hcol (b : B) :
      (deviate μ .row (.single a) .col).weights b = μcol.weights b := rfl
  simp_rw [hrow, hcol]
  rw [sum_eq_single a]
  · simp
  · intro a' _ hne
    simp [hne]
  · intro h
    exact absurd (mem_univ a) h

/-- Column's expected payoff from playing pure action `b` against mixed beliefs `μ`. -/
theorem expectedPayoff_deviate_col (μ : G.toStrategicGame.mixedExtension.Profile) (b : B) :
    G.toStrategicGame.expectedPayoff (deviate μ .col (.single b)) .col =
      (μ .row : StdSimplex ℝ A).iConvexComb fun a => G.payoff₂ a b := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  classical
  let μrow : StdSimplex ℝ A := μ .row
  rw [G.expectedPayoff_col]
  change _ = μrow.iConvexComb fun a => G.payoff₂ a b
  rw [iConvexComb_eq_sum_univ]
  have hrow (a : A) :
      (deviate μ .col (.single b) .row).weights a = μrow.weights a := rfl
  have hcol (b' : B) :
      (deviate μ .col (.single b) .col).weights b' = if b' = b then 1 else 0 := by
    change (StdSimplex.single (R := ℝ) b).weights b' = _
    by_cases h : b' = b
    · simp [h]
    · simp [h, StdSimplex.weights_single]
  simp_rw [hrow, hcol]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single b]
  · simp
  · intro b' _ hne
    simp [hne]
  · intro h
    exact absurd (mem_univ b) h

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

end GeneralFinite

section TwoByTwo

variable (G : TwoPlayerGame (Fin 2) (Fin 2) ℝ)

/-- Diagonal payoff difference `α = a(0,0) - a(1,0) - a(0,1) + a(1,1)` of the row player
in a 2×2 game.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
@[expose] def rowDiag : ℝ :=
  G.payoff₁ 0 0 - G.payoff₁ 1 0 - G.payoff₁ 0 1 + G.payoff₁ 1 1

/-- Diagonal payoff difference `β = b(0,0) - b(1,0) - b(0,1) + b(1,1)` of the column player
in a 2×2 game.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
@[expose] def colDiag : ℝ :=
  G.payoff₂ 0 0 - G.payoff₂ 1 0 - G.payoff₂ 0 1 + G.payoff₂ 1 1

/-- A 2×2 game is nondegenerate (has the diagonal property) when both players have nonzero
diagonal payoff differences `α ≠ 0` and `β ≠ 0`.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
@[expose] def IsNondegenerate : Prop :=
  G.rowDiag ≠ 0 ∧ G.colDiag ≠ 0

/-- Positive affine transformations per opponent action preserve mixed best responses in a
two-player game. -/
theorem isMixedBestResponseEquiv_of_affine {A B : Type u} [Finite A] [Finite B]
    (G H : TwoPlayerGame A B ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (g₁ : B → ℝ) (g₂ : A → ℝ)
    (h₁ : ∀ a b, G.payoff₁ a b = c₁ * H.payoff₁ a b + g₁ b)
    (h₂ : ∀ a b, G.payoff₂ a b = c₂ * H.payoff₂ a b + g₂ a) :
    G.toStrategicGame.IsMixedBestResponseEquiv H.toStrategicGame.payoff := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  intro μ i q
  let μH : H.toStrategicGame.mixedExtension.Profile := μ
  cases i with
  | row =>
    let μcol : StdSimplex ℝ B := μ .col
    have hfun (a : A) :
        G.toStrategicGame.expectedPayoff (deviate μ .row (.single a)) .row =
          c₁ * H.toStrategicGame.expectedPayoff (deviate μH .row (.single a)) .row +
            μcol.iConvexComb g₁ := by
      rw [G.expectedPayoff_deviate_row μ a, H.expectedPayoff_deviate_row μH a]
      change μcol.iConvexComb (G.payoff₁ a) =
        c₁ * μcol.iConvexComb (H.payoff₁ a) + μcol.iConvexComb g₁
      simp only [iConvexComb_eq_sum_univ, h₁, mul_add, sum_add_distrib,
        mul_left_comm _ c₁, ← mul_sum]
    have hqG (r : StdSimplex ℝ A) :
        G.toStrategicGame.expectedPayoff (deviate μ .row r) .row =
          c₁ * H.toStrategicGame.expectedPayoff (deviate μH .row r) .row +
            μcol.iConvexComb g₁ := by
      rw [G.toStrategicGame.expectedPayoff_update μ .row r,
        H.toStrategicGame.expectedPayoff_update μH .row r]
      change r.iConvexComb (fun a : A =>
          G.toStrategicGame.expectedPayoff (deviate μ .row (.single a)) .row) =
        c₁ * r.iConvexComb (fun a : A =>
          H.toStrategicGame.expectedPayoff (deviate μH .row (.single a)) .row) +
          μcol.iConvexComb g₁
      simp only [hfun, iConvexComb_eq_sum_univ, mul_add, sum_add_distrib,
        mul_left_comm _ c₁, ← mul_sum, ← sum_mul, StdSimplex.total_of_fintype,
        one_mul]
    refine forall_congr' fun q' => ?_
    change G.toStrategicGame.expectedPayoff (deviate μ .row (q' : StdSimplex ℝ A)) .row ≤
        G.toStrategicGame.expectedPayoff (deviate μ .row (q : StdSimplex ℝ A)) .row ↔
      H.toStrategicGame.expectedPayoff (deviate μH .row (q' : StdSimplex ℝ A)) .row ≤
        H.toStrategicGame.expectedPayoff (deviate μH .row (q : StdSimplex ℝ A)) .row
    rw [hqG q', hqG q, add_le_add_iff_right, mul_le_mul_iff_right₀ hc₁]
  | col =>
    let μrow : StdSimplex ℝ A := μ .row
    have hfun (b : B) :
        G.toStrategicGame.expectedPayoff (deviate μ .col (.single b)) .col =
          c₂ * H.toStrategicGame.expectedPayoff (deviate μH .col (.single b)) .col +
            μrow.iConvexComb g₂ := by
      rw [G.expectedPayoff_deviate_col μ b, H.expectedPayoff_deviate_col μH b]
      change μrow.iConvexComb (fun a => G.payoff₂ a b) =
        c₂ * μrow.iConvexComb (fun a => H.payoff₂ a b) + μrow.iConvexComb g₂
      simp only [iConvexComb_eq_sum_univ, h₂, mul_add, sum_add_distrib,
        mul_left_comm _ c₂, ← mul_sum]
    have hqG (r : StdSimplex ℝ B) :
        G.toStrategicGame.expectedPayoff (deviate μ .col r) .col =
          c₂ * H.toStrategicGame.expectedPayoff (deviate μH .col r) .col +
            μrow.iConvexComb g₂ := by
      rw [G.toStrategicGame.expectedPayoff_update μ .col r,
        H.toStrategicGame.expectedPayoff_update μH .col r]
      change r.iConvexComb (fun b : B =>
          G.toStrategicGame.expectedPayoff (deviate μ .col (.single b)) .col) =
        c₂ * r.iConvexComb (fun b : B =>
          H.toStrategicGame.expectedPayoff (deviate μH .col (.single b)) .col) +
          μrow.iConvexComb g₂
      simp only [hfun, iConvexComb_eq_sum_univ, mul_add, sum_add_distrib,
        mul_left_comm _ c₂, ← mul_sum, ← sum_mul, StdSimplex.total_of_fintype,
        one_mul]
    refine forall_congr' fun q' => ?_
    change G.toStrategicGame.expectedPayoff (deviate μ .col (q' : StdSimplex ℝ B)) .col ≤
        G.toStrategicGame.expectedPayoff (deviate μ .col (q : StdSimplex ℝ B)) .col ↔
      H.toStrategicGame.expectedPayoff (deviate μH .col (q' : StdSimplex ℝ B)) .col ≤
        H.toStrategicGame.expectedPayoff (deviate μH .col (q : StdSimplex ℝ B)) .col
    rw [hqG q', hqG q, add_le_add_iff_right, mul_le_mul_iff_right₀ hc₂]

/-- Every nondegenerate 2×2 game is best-response equivalent in mixed strategies either to an
identical-payoff game or to a nondegenerate zero-sum game.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 1. -/
theorem IsNondegenerate.identicalInterests_or_zeroSum (h : G.IsNondegenerate) :
    G.toStrategicGame.HasIdenticalInterests ∨
      ∃ Z : ZeroSumGame (Fin 2) (Fin 2) ℝ,
        Z.toTwoPlayerGame.IsNondegenerate ∧
        G.toStrategicGame.IsMixedBestResponseEquiv Z.toStrategicGame.payoff := by
  obtain ⟨hα, hβ⟩ := h
  set α := G.rowDiag
  set β := G.colDiag
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  let a' : Fin 2 → Fin 2 → ℝ := fun i j => G.payoff₁ i j / |α|
  let b' : Fin 2 → Fin 2 → ℝ := fun i j => G.payoff₂ i j / |β|
  -- Build `φ` matching the scaled row differences and signed column differences.
  let sgn : ℝ := if 0 < α * β then 1 else -1
  have hdiag : a' 0 0 - a' 1 0 - a' 0 1 + a' 1 1 =
      sgn * (b' 0 0 - b' 1 0 - b' 0 1 + b' 1 1) := by
    have h1 : a' 0 0 - a' 1 0 - a' 0 1 + a' 1 1 = α / |α| := by
      simp only [a', α, rowDiag]; ring
    have h2 : b' 0 0 - b' 1 0 - b' 0 1 + b' 1 1 = β / |β| := by
      simp only [b', β, colDiag]; ring
    rw [h1, h2]
    rcases lt_or_gt_of_ne hα with hα' | hα' <;> rcases lt_or_gt_of_ne hβ with hβ' | hβ'
    · have hmul : 0 < α * β := mul_pos_of_neg_of_neg hα' hβ'
      simp only [sgn, hmul, ite_true, abs_of_neg hα', abs_of_neg hβ']
      field_simp
    · have hmul : ¬ 0 < α * β := not_lt.mpr (mul_nonpos_of_nonpos_of_nonneg hα'.le hβ'.le)
      simp only [sgn, hmul, ite_false, abs_of_neg hα', abs_of_pos hβ']
      field_simp
    · have hmul : ¬ 0 < α * β := not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hα'.le hβ'.le)
      simp only [sgn, hmul, ite_false, abs_of_pos hα', abs_of_neg hβ']
      field_simp
    · have hmul : 0 < α * β := mul_pos hα' hβ'
      simp only [sgn, hmul, ite_true, abs_of_pos hα', abs_of_pos hβ']
      field_simp
  let φ : Fin 2 → Fin 2 → ℝ := fun i j =>
    match i, j with
    | 1, 1 => 0
    | 0, 1 => a' 0 1 - a' 1 1
    | 1, 0 => sgn * (b' 1 0 - b' 1 1)
    | 0, 0 => a' 0 0 - a' 1 0 + sgn * (b' 1 0 - b' 1 1)
  let g₁ : Fin 2 → ℝ := fun j => G.payoff₁ 1 j - |α| * φ 1 j
  let g₂ : Fin 2 → ℝ := fun i => G.payoff₂ i 1 - |β| * (sgn * φ i 1)
  have hrow_eq (i j : Fin 2) : G.payoff₁ i j = |α| * φ i j + g₁ j := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, φ, g₁, a'] <;> field_simp <;> ring
  have hcol_eq (i j : Fin 2) : G.payoff₂ i j = |β| * (sgn * φ i j) + g₂ i := by
    have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp only [sgn]; split_ifs <;> simp
    have h00 : G.payoff₂ 0 0 = |β| * b' 0 0 := by simp [b']; field_simp
    have h01 : G.payoff₂ 0 1 = |β| * b' 0 1 := by simp [b']; field_simp
    have h10 : G.payoff₂ 1 0 = |β| * b' 1 0 := by simp [b']; field_simp
    have h11 : G.payoff₂ 1 1 = |β| * b' 1 1 := by simp [b']; field_simp
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, φ, g₂]
    · rcases hsgn with hs | hs <;> simp only [hs] at hdiag ⊢
      · have hdiag' := congrArg (|β| * ·) hdiag
        linarith only [hdiag', h00, h01, h10, h11]
      · have hdiag' := congrArg (|β| * ·) hdiag
        linarith only [hdiag', h00, h01, h10, h11]
    · ring
    · rcases hsgn with hs | hs <;> simp only [hs] <;> linarith only [h10, h11]
    · ring
  by_cases hmul : 0 < α * β
  · left
    have hsgn1 : sgn = 1 := by simp [sgn, hmul]
    refine ⟨fun σ => φ (σ .row) (σ .col), ?_⟩
    have hpay : (fun (σ : G.toStrategicGame.Profile) (_ : TwoPlayer) => φ (σ .row) (σ .col)) =
        (TwoPlayerGame.mk φ φ).toStrategicGame.payoff := by
      funext σ i; cases i <;> rfl
    change G.toStrategicGame.IsMixedBestResponseEquiv
      (fun (σ : G.toStrategicGame.Profile) (_ : TwoPlayer) => φ (σ .row) (σ .col))
    rw [hpay]
    exact isMixedBestResponseEquiv_of_affine G ⟨φ, φ⟩ hα_pos hβ_pos g₁ g₂ hrow_eq
      (fun i j => by simpa [hsgn1] using hcol_eq i j)
  · right
    have hsgn1 : sgn = -1 := by simp [sgn, hmul]
    let Z : ZeroSumGame (Fin 2) (Fin 2) ℝ := ⟨fun i j => -φ i j⟩
    refine ⟨Z, ?_, ?_⟩
    · have hφdiag : φ 0 0 - φ 1 0 - φ 0 1 + φ 1 1 = α / |α| := by
        simp only [φ, a', α, rowDiag]; ring
      have hne : α / |α| ≠ 0 := div_ne_zero hα hα_pos.ne'
      refine ⟨?_, ?_⟩
      · change (-(-φ 0 0)) - (-(-φ 1 0)) - (-(-φ 0 1)) + (-(-φ 1 1)) ≠ 0
        simpa [hφdiag] using hne
      · change (-φ 0 0) - (-φ 1 0) - (-φ 0 1) + (-φ 1 1) ≠ 0
        have : (-φ 0 0) - (-φ 1 0) - (-φ 0 1) + (-φ 1 1) = -(α / |α|) := by linarith only [hφdiag]
        rw [this]
        exact neg_ne_zero.mpr hne
    · refine isMixedBestResponseEquiv_of_affine G Z.toTwoPlayerGame hα_pos hβ_pos g₁ g₂ ?_ ?_
      · intro i j
        simpa [Z, ZeroSumGame.toTwoPlayerGame] using hrow_eq i j
      · intro i j
        simpa [Z, ZeroSumGame.toTwoPlayerGame, hsgn1] using hcol_eq i j

/-- Auxiliary convergence lemma for a normalized 2×2 zero-sum fictitious play with
`X (t + 1) = X t + (u (t + 1) - p*)` and `Y (t + 1) = Y t + (w (t + 1) - q*)` when
`0 < p* < 1` and `0 < q* < 1`. -/
private theorem tendsto_zero_interior_twoByTwo {pStar qStar : ℝ}
    (hp0 : 0 < pStar) (hp1 : pStar < 1) (hq0 : 0 < qStar) (hq1 : qStar < 1)
    {u w : ℕ → ℝ} (hu01 : ∀ t, u t = 0 ∨ u t = 1) (hw01 : ∀ t, w t = 0 ∨ w t = 1)
    {X Y : ℕ → ℝ}
    (hXstep : ∀ t, X (t + 1) = X t + (u (t + 1) - pStar))
    (hYstep : ∀ t, Y (t + 1) = Y t + (w (t + 1) - qStar))
    (hbrU_pos : ∀ t, 0 < Y t → u (t + 1) = 1)
    (hbrU_neg : ∀ t, Y t < 0 → u (t + 1) = 0)
    (hbrW_pos : ∀ t, 0 < X t → w (t + 1) = 0)
    (hbrW_neg : ∀ t, X t < 0 → w (t + 1) = 1) :
    Tendsto (fun t : ℕ => X t / ((t : ℝ) + 1)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℕ => Y t / ((t : ℝ) + 1)) atTop (𝓝 0) := by
  let f1 : ℝ → ℝ := fun x => max (qStar * x) (-(1 - qStar) * x)
  let f2 : ℝ → ℝ := fun y => max ((1 - pStar) * y) (-pStar * y)
  let W : ℝ → ℝ → ℝ := fun x y => f1 x + f2 y
  -- Quadrant progress along the level diamond of `W`.
  let θ : ℝ → ℝ → ℝ := fun x y =>
    if 0 < x ∧ 0 ≤ y then qStar * x
    else if 0 ≤ x ∧ y < 0 then -pStar * y
    else if x < 0 ∧ y ≤ 0 then -(1 - qStar) * x
    else if x ≤ 0 ∧ 0 < y then (1 - pStar) * y
    else 0
  let H : ℝ → ℝ → ℝ := fun x y => W x y ^ 2 + 2 * θ x y
  have hf1_nonneg (x : ℝ) : 0 ≤ f1 x := by
    by_cases hx : 0 ≤ x
    · exact (mul_nonneg hq0.le hx).trans (le_max_left _ _)
    · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)).trans (le_max_right _ _)
  have hf2_nonneg (y : ℝ) : 0 ≤ f2 y := by
    by_cases hy : 0 ≤ y
    · exact (mul_nonneg (by linarith) hy).trans (le_max_left _ _)
    · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)).trans (le_max_right _ _)
  have hW_nonneg (x y : ℝ) : 0 ≤ W x y := add_nonneg (hf1_nonneg x) (hf2_nonneg y)
  have hθ_nonneg (x y : ℝ) : 0 ≤ θ x y := by
    dsimp only [θ]
    split_ifs with h1 h2 h3 h4
    · exact mul_nonneg hq0.le h1.1.le
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h2.2.le
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) h3.1.le
    · exact mul_nonneg (by linarith) h4.2.le
    · exact le_rfl
  have hθ_le_W (x y : ℝ) : θ x y ≤ W x y := by
    dsimp only [θ, W, f1, f2]
    split_ifs with h1 h2 h3 h4
    · linarith only [le_max_left (qStar * x) (-(1 - qStar) * x), hf2_nonneg y]
    · linarith only [le_max_right ((1 - pStar) * y) (-pStar * y), hf1_nonneg x]
    · linarith only [le_max_right (qStar * x) (-(1 - qStar) * x), hf2_nonneg y]
    · linarith only [le_max_left ((1 - pStar) * y) (-pStar * y), hf1_nonneg x]
    · exact add_nonneg (hf1_nonneg x) (hf2_nonneg y)
  have hW_step_coarse (t : ℕ) : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 2 := by
    have hu_abs : |u (t + 1) - pStar| ≤ 1 := by
      rcases hu01 (t + 1) with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
    have hw_abs : |w (t + 1) - qStar| ≤ 1 := by
      rcases hw01 (t + 1) with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
    have hf1_le : f1 (X (t + 1)) ≤ f1 (X t) + 1 := by
      rw [hXstep t]
      refine max_le ?_ ?_
      · have := le_max_left (qStar * X t) (-(1 - qStar) * X t)
        have := (abs_le.mp hu_abs).2
        nlinarith only [this, hq0, hq1, le_max_left (qStar * X t) (-(1 - qStar) * X t)]
      · have := (abs_le.mp hu_abs).1
        nlinarith only [this, hq0, hq1, le_max_right (qStar * X t) (-(1 - qStar) * X t)]
    have hf2_le : f2 (Y (t + 1)) ≤ f2 (Y t) + 1 := by
      rw [hYstep t]
      refine max_le ?_ ?_
      · have := (abs_le.mp hw_abs).2
        nlinarith only [this, hp0, hp1, le_max_left ((1 - pStar) * Y t) (-pStar * Y t)]
      · have := (abs_le.mp hw_abs).1
        nlinarith only [this, hp0, hp1, le_max_right ((1 - pStar) * Y t) (-pStar * Y t)]
    dsimp only [W]
    linarith only [hf1_le, hf2_le]
  -- Helper formulas for `f1` and `f2` by sign.
  have hf1_nonneg_eq {x : ℝ} (hx : 0 ≤ x) : f1 x = qStar * x :=
    max_eq_left (by nlinarith only [hq0, hq1, hx])
  have hf1_nonpos_eq {x : ℝ} (hx : x ≤ 0) : f1 x = -(1 - qStar) * x :=
    max_eq_right (by nlinarith only [hq0, hq1, hx])
  have hf2_nonneg_eq {y : ℝ} (hy : 0 ≤ y) : f2 y = (1 - pStar) * y :=
    max_eq_left (by nlinarith only [hp0, hp1, hy])
  have hf2_nonpos_eq {y : ℝ} (hy : y ≤ 0) : f2 y = -pStar * y :=
    max_eq_right (by nlinarith only [hp0, hp1, hy])
  -- Key Lyapunov increment bound: `H` increases by at most 48 at every step.
  have hH_step (t : ℕ) : H (X (t + 1)) (Y (t + 1)) ≤ H (X t) (Y t) + 48 := by
    by_cases hsmall : W (X t) (Y t) ≤ 2
    · have hW1 : W (X (t + 1)) (Y (t + 1)) ≤ 4 := by linarith only [hsmall, hW_step_coarse t]
      have hW0 : 0 ≤ W (X (t + 1)) (Y (t + 1)) := hW_nonneg _ _
      have hθ1 : θ (X (t + 1)) (Y (t + 1)) ≤ 4 := (hθ_le_W _ _).trans hW1
      have hH0 : 0 ≤ H (X t) (Y t) := by
        dsimp only [H]; linarith only [sq_nonneg (W (X t) (Y t)), hθ_nonneg (X t) (Y t)]
      dsimp only [H]
      nlinarith only [hW1, hW0, hθ1, hH0]
    push Not at hsmall
    -- Split into the 4 quadrants (the origin has `W = 0 ≤ 2`).
    by_cases hQ1 : 0 < X t ∧ 0 ≤ Y t
    · have hWt : W (X t) (Y t) = qStar * X t + (1 - pStar) * Y t := by
        dsimp only [W]; rw [hf1_nonneg_eq hQ1.1.le, hf2_nonneg_eq hQ1.2]
      have hθt : θ (X t) (Y t) = qStar * X t := by simp [θ, hQ1]
      have hw0 : w (t + 1) = 0 := hbrW_pos t hQ1.1
      have hY1 : Y (t + 1) = Y t - qStar := by rw [hYstep t, hw0]; ring
      rcases hQ1.2.eq_or_lt with hY0 | hYpos
      · -- Boundary ray `X t > 0, Y t = 0`: enters Q2.
        have hXgt2 : 2 < X t := by
          have hW0 : W (X t) (Y t) = qStar * X t := by rw [hWt, ← hY0]; ring
          nlinarith only [hsmall, hW0, hq0, hq1, hQ1.1]
        have hu_ge : 0 ≤ u (t + 1) ∧ u (t + 1) ≤ 1 := by
          rcases hu01 (t + 1) with h | h <;> rw [h] <;> norm_num
        have hX1pos : 0 < X (t + 1) := by rw [hXstep t]; linarith only [hXgt2, hu_ge.1, hp1]
        have hY1neg : Y (t + 1) < 0 := by linarith only [hY1, hY0, hq0]
        have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) + qStar * u (t + 1) := by
          rw [hWt]; dsimp only [W]
          rw [hf1_nonneg_eq hX1pos.le, hf2_nonpos_eq hY1neg.le, hXstep t, hY1, ← hY0]
          ring
        have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -pStar * Y (t + 1) := by
          have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hY1neg.not_ge h.2
          simp [θ, hnot1, hX1pos.le, hY1neg]
        have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
          nlinarith only [hW1, hq0, hq1, hu_ge.1, hu_ge.2]
        have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
          nlinarith only [hθ1, hY1, hY0, hp0, hp1, hq0, hq1]
        have hθteq : θ (X t) (Y t) = W (X t) (Y t) := by
          rw [hθt, hWt, ← hY0]; ring
        dsimp only [H]
        nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
          hθ1le, hθteq]
      · -- Strict Q1 `X t > 0, Y t > 0`.
        have hu1 : u (t + 1) = 1 := hbrU_pos t hYpos
        have hX1 : X (t + 1) = X t + (1 - pStar) := by rw [hXstep t, hu1]
        have hX1pos : 0 < X (t + 1) := by linarith only [hX1, hQ1.1, hp1]
        by_cases hY1ge : 0 ≤ Y (t + 1)
        · -- Stays in Q1: `W` is invariant.
          have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) := by
            rw [hWt]; dsimp only [W]
            rw [hf1_nonneg_eq hX1pos.le, hf2_nonneg_eq hY1ge, hX1, hY1]; ring
          have hθ1 : θ (X (t + 1)) (Y (t + 1)) = qStar * X (t + 1) := by
            simp [θ, hX1pos, hY1ge]
          dsimp only [H]
          rw [hW1, hθt, hθ1, hX1]
          nlinarith only [hp0, hp1, hq0, hq1]
        · -- Crosses into Q2.
          push Not at hY1ge
          have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) - Y (t + 1) := by
            rw [hWt]; dsimp only [W]
            rw [hf1_nonneg_eq hX1pos.le, hf2_nonpos_eq hY1ge.le, hX1, hY1]; ring
          have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -pStar * Y (t + 1) := by
            have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hY1ge.not_ge h.2
            simp [θ, hnot1, hX1pos.le, hY1ge]
          have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
            nlinarith only [hW1, hY1, hYpos, hq1]
          have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
            nlinarith only [hθ1, hY1, hYpos, hY1ge, hp0, hp1, hq1]
          have hθtge : W (X t) (Y t) - 1 ≤ θ (X t) (Y t) := by
            nlinarith only [hWt, hθt, hY1, hYpos, hY1ge, hp0, hp1, hq1]
          dsimp only [H]
          nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
            hθ1le, hθtge]
    · by_cases hQ2 : 0 ≤ X t ∧ Y t < 0
      · have hWt : W (X t) (Y t) = qStar * X t - pStar * Y t := by
          dsimp only [W]; rw [hf1_nonneg_eq hQ2.1, hf2_nonpos_eq hQ2.2.le]; ring
        have hθt : θ (X t) (Y t) = -pStar * Y t := by simp [θ, hQ1, hQ2]
        have hu0 : u (t + 1) = 0 := hbrU_neg t hQ2.2
        have hX1 : X (t + 1) = X t - pStar := by rw [hXstep t, hu0]; ring
        rcases hQ2.1.eq_or_lt with hX0 | hXpos
        · -- Boundary ray `X t = 0, Y t < 0`: enters Q3.
          have hYlt : Y t < -2 := by
            have hW0 : W (X t) (Y t) = -pStar * Y t := by rw [hWt, ← hX0]; ring
            nlinarith only [hsmall, hW0, hp0, hp1, hQ2.2]
          have hw_ge : 0 ≤ w (t + 1) ∧ w (t + 1) ≤ 1 := by
            rcases hw01 (t + 1) with h | h <;> rw [h] <;> norm_num
          have hY1neg : Y (t + 1) < 0 := by rw [hYstep t]; linarith only [hYlt, hw_ge.2, hq0]
          have hX1neg : X (t + 1) < 0 := by linarith only [hX1, hX0, hp0]
          have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) + pStar * (1 - w (t + 1)) := by
            rw [hWt]; dsimp only [W]
            rw [hf1_nonpos_eq hX1neg.le, hf2_nonpos_eq hY1neg.le, hX1, hYstep t, ← hX0]
            ring
          have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -(1 - qStar) * X (t + 1) := by
            have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1neg.not_gt h.1
            have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hX1neg.not_ge h.1
            simp [θ, hnot1, hnot2, hX1neg, hY1neg.le]
          have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
            nlinarith only [hW1, hp0, hp1, hw_ge.1, hw_ge.2]
          have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
            nlinarith only [hθ1, hX1, hX0, hp0, hp1, hq0, hq1]
          have hθteq : θ (X t) (Y t) = W (X t) (Y t) := by
            rw [hθt, hWt, ← hX0]; ring
          dsimp only [H]
          nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
            hθ1le, hθteq]
        · -- Strict Q2 `X t > 0, Y t < 0`.
          have hw0 : w (t + 1) = 0 := hbrW_pos t hXpos
          have hY1 : Y (t + 1) = Y t - qStar := by rw [hYstep t, hw0]; ring
          have hY1neg : Y (t + 1) < 0 := by linarith only [hY1, hQ2.2, hq0]
          by_cases hX1ge : 0 ≤ X (t + 1)
          · -- Stays in Q2.
            have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) := by
              rw [hWt]; dsimp only [W]
              rw [hf1_nonneg_eq hX1ge, hf2_nonpos_eq hY1neg.le, hX1, hY1]; ring
            have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -pStar * Y (t + 1) := by
              have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hY1neg.not_ge h.2
              simp [θ, hnot1, hX1ge, hY1neg]
            dsimp only [H]
            rw [hW1, hθt, hθ1, hY1]
            nlinarith only [hp0, hp1, hq0, hq1]
          · -- Crosses into Q3.
            push Not at hX1ge
            have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) - X (t + 1) := by
              rw [hWt]; dsimp only [W]
              rw [hf1_nonpos_eq hX1ge.le, hf2_nonpos_eq hY1neg.le, hX1, hY1]; ring
            have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -(1 - qStar) * X (t + 1) := by
              have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1ge.not_gt h.1
              have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hX1ge.not_ge h.1
              simp [θ, hnot1, hnot2, hX1ge, hY1neg.le]
            have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
              nlinarith only [hW1, hX1, hXpos, hp1]
            have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
              nlinarith only [hθ1, hX1, hXpos, hX1ge, hp1, hq0, hq1]
            have hθtge : W (X t) (Y t) - 1 ≤ θ (X t) (Y t) := by
              nlinarith only [hWt, hθt, hX1, hXpos, hX1ge, hp1, hq0, hq1]
            dsimp only [H]
            nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
              hθ1le, hθtge]
      · by_cases hQ3 : X t < 0 ∧ Y t ≤ 0
        · have hWt : W (X t) (Y t) = -(1 - qStar) * X t - pStar * Y t := by
            dsimp only [W]; rw [hf1_nonpos_eq hQ3.1.le, hf2_nonpos_eq hQ3.2]; ring
          have hθt : θ (X t) (Y t) = -(1 - qStar) * X t := by simp [θ, hQ1, hQ2, hQ3]
          have hw1 : w (t + 1) = 1 := hbrW_neg t hQ3.1
          have hY1 : Y (t + 1) = Y t + (1 - qStar) := by rw [hYstep t, hw1]
          rcases hQ3.2.eq_or_lt with hY0 | hYneg
          · -- Boundary ray `X t < 0, Y t = 0`: enters Q4.
            have hXlt : X t < -2 := by
              have hW0 : W (X t) (Y t) = -(1 - qStar) * X t := by rw [hWt, hY0]; ring
              nlinarith only [hsmall, hW0, hq0, hq1, hQ3.1]
            have hu_ge : 0 ≤ u (t + 1) ∧ u (t + 1) ≤ 1 := by
              rcases hu01 (t + 1) with h | h <;> rw [h] <;> norm_num
            have hX1neg : X (t + 1) < 0 := by rw [hXstep t]; linarith only [hXlt, hu_ge.2, hp0]
            have hY1pos : 0 < Y (t + 1) := by linarith only [hY1, hY0, hq1]
            have hW1 : W (X (t + 1)) (Y (t + 1)) =
                W (X t) (Y t) + (1 - qStar) * (1 - u (t + 1)) := by
              rw [hWt]; dsimp only [W]
              rw [hf1_nonpos_eq hX1neg.le, hf2_nonneg_eq hY1pos.le, hXstep t, hY1, hY0]
              ring
            have hθ1 : θ (X (t + 1)) (Y (t + 1)) = (1 - pStar) * Y (t + 1) := by
              have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1neg.not_gt h.1
              have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hX1neg.not_ge h.1
              have hnot3 : ¬ (X (t + 1) < 0 ∧ Y (t + 1) ≤ 0) := fun h => hY1pos.not_ge h.2
              simp [θ, hnot1, hnot2, hnot3, hX1neg.le, hY1pos]
            have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
              nlinarith only [hW1, hq0, hq1, hu_ge.1, hu_ge.2]
            have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
              nlinarith only [hθ1, hY1, hY0, hp0, hp1, hq0, hq1]
            have hθteq : θ (X t) (Y t) = W (X t) (Y t) := by
              rw [hθt, hWt, hY0]; ring
            dsimp only [H]
            nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
              hθ1le, hθteq]
          · -- Strict Q3 `X t < 0, Y t < 0`.
            have hu0 : u (t + 1) = 0 := hbrU_neg t hYneg
            have hX1 : X (t + 1) = X t - pStar := by rw [hXstep t, hu0]; ring
            have hX1neg : X (t + 1) < 0 := by linarith only [hX1, hQ3.1, hp0]
            by_cases hY1le : Y (t + 1) ≤ 0
            · -- Stays in Q3.
              have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) := by
                rw [hWt]; dsimp only [W]
                rw [hf1_nonpos_eq hX1neg.le, hf2_nonpos_eq hY1le, hX1, hY1]; ring
              have hθ1 : θ (X (t + 1)) (Y (t + 1)) = -(1 - qStar) * X (t + 1) := by
                have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1neg.not_gt h.1
                have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hX1neg.not_ge h.1
                simp [θ, hnot1, hnot2, hX1neg, hY1le]
              dsimp only [H]
              rw [hW1, hθt, hθ1, hX1]
              nlinarith only [hp0, hp1, hq0, hq1]
            · -- Crosses into Q4.
              push Not at hY1le
              have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) + Y (t + 1) := by
                rw [hWt]; dsimp only [W]
                rw [hf1_nonpos_eq hX1neg.le, hf2_nonneg_eq hY1le.le, hX1, hY1]; ring
              have hθ1 : θ (X (t + 1)) (Y (t + 1)) = (1 - pStar) * Y (t + 1) := by
                have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1neg.not_gt h.1
                have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hX1neg.not_ge h.1
                have hnot3 : ¬ (X (t + 1) < 0 ∧ Y (t + 1) ≤ 0) := fun h => hY1le.not_ge h.2
                simp [θ, hnot1, hnot2, hnot3, hX1neg.le, hY1le]
              have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
                nlinarith only [hW1, hY1, hYneg, hq0]
              have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
                nlinarith only [hθ1, hY1, hYneg, hY1le, hp0, hp1, hq0]
              have hθtge : W (X t) (Y t) - 1 ≤ θ (X t) (Y t) := by
                nlinarith only [hWt, hθt, hY1, hYneg, hY1le, hp0, hp1, hq0]
              dsimp only [H]
              nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
                hθ1le, hθtge]
        · -- Must be Q4 (`X t ≤ 0 ∧ 0 < Y t`), since `(0, 0)` has `W = 0 ≤ 2`.
          have hQ4 : X t ≤ 0 ∧ 0 < Y t := by
            by_contra hnot4
            have hX0 : X t = 0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have : 0 < Y t := not_le.mp fun hle => hQ3 ⟨hlt, hle⟩
                exact hnot4 ⟨hlt.le, this⟩
              · have : Y t < 0 := not_le.mp fun hle => hQ1 ⟨hgt, hle⟩
                exact hQ2 ⟨hgt.le, this⟩
            have hY0 : Y t = 0 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hQ2 ⟨hX0.ge, hlt⟩
              · exact hnot4 ⟨hX0.le, hgt⟩
            have : W (X t) (Y t) = 0 := by simp [W, f1, f2, hX0, hY0]
            linarith only [this, hsmall]
          have hWt : W (X t) (Y t) = -(1 - qStar) * X t + (1 - pStar) * Y t := by
            dsimp only [W]; rw [hf1_nonpos_eq hQ4.1, hf2_nonneg_eq hQ4.2.le]
          have hθt : θ (X t) (Y t) = (1 - pStar) * Y t := by simp [θ, hQ1, hQ2, hQ3, hQ4]
          have hu1 : u (t + 1) = 1 := hbrU_pos t hQ4.2
          have hX1 : X (t + 1) = X t + (1 - pStar) := by rw [hXstep t, hu1]
          rcases hQ4.1.eq_or_lt with hX0 | hXneg
          · -- Boundary ray `X t = 0, Y t > 0`: enters Q1.
            have hYgt : 2 < Y t := by
              have hW0 : W (X t) (Y t) = (1 - pStar) * Y t := by rw [hWt, hX0]; ring
              nlinarith only [hsmall, hW0, hp0, hp1, hQ4.2]
            have hw_ge : 0 ≤ w (t + 1) ∧ w (t + 1) ≤ 1 := by
              rcases hw01 (t + 1) with h | h <;> rw [h] <;> norm_num
            have hY1pos : 0 < Y (t + 1) := by rw [hYstep t]; linarith only [hYgt, hw_ge.1, hq1]
            have hX1pos : 0 < X (t + 1) := by linarith only [hX1, hX0, hp1]
            have hW1 : W (X (t + 1)) (Y (t + 1)) =
                W (X t) (Y t) + (1 - pStar) * w (t + 1) := by
              rw [hWt]; dsimp only [W]
              rw [hf1_nonneg_eq hX1pos.le, hf2_nonneg_eq hY1pos.le, hX1, hYstep t, hX0]
              ring
            have hθ1 : θ (X (t + 1)) (Y (t + 1)) = qStar * X (t + 1) := by
              simp [θ, hX1pos, hY1pos.le]
            have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
              nlinarith only [hW1, hp0, hp1, hw_ge.1, hw_ge.2]
            have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
              nlinarith only [hθ1, hX1, hX0, hp0, hp1, hq0, hq1]
            have hθteq : θ (X t) (Y t) = W (X t) (Y t) := by
              rw [hθt, hWt, hX0]; ring
            dsimp only [H]
            nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
              hθ1le, hθteq]
          · -- Strict Q4 `X t < 0, Y t > 0`.
            have hw1 : w (t + 1) = 1 := hbrW_neg t hXneg
            have hY1 : Y (t + 1) = Y t + (1 - qStar) := by rw [hYstep t, hw1]
            have hY1pos : 0 < Y (t + 1) := by linarith only [hY1, hQ4.2, hq1]
            by_cases hX1le : X (t + 1) ≤ 0
            · -- Stays in Q4.
              have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) := by
                rw [hWt]; dsimp only [W]
                rw [hf1_nonpos_eq hX1le, hf2_nonneg_eq hY1pos.le, hX1, hY1]; ring
              have hθ1 : θ (X (t + 1)) (Y (t + 1)) = (1 - pStar) * Y (t + 1) := by
                have hnot1 : ¬ (0 < X (t + 1) ∧ 0 ≤ Y (t + 1)) := fun h => hX1le.not_gt h.1
                have hnot2 : ¬ (0 ≤ X (t + 1) ∧ Y (t + 1) < 0) := fun h => hY1pos.not_gt h.2
                have hnot3 : ¬ (X (t + 1) < 0 ∧ Y (t + 1) ≤ 0) := fun h => hY1pos.not_ge h.2
                simp [θ, hnot1, hnot2, hnot3, hX1le, hY1pos]
              dsimp only [H]
              rw [hW1, hθt, hθ1, hY1]
              nlinarith only [hp0, hp1, hq0, hq1]
            · -- Crosses into Q1.
              push Not at hX1le
              have hW1 : W (X (t + 1)) (Y (t + 1)) = W (X t) (Y t) + X (t + 1) := by
                rw [hWt]; dsimp only [W]
                rw [hf1_nonneg_eq hX1le.le, hf2_nonneg_eq hY1pos.le, hX1, hY1]; ring
              have hθ1 : θ (X (t + 1)) (Y (t + 1)) = qStar * X (t + 1) := by
                simp [θ, hX1le, hY1pos.le]
              have hWle : W (X (t + 1)) (Y (t + 1)) ≤ W (X t) (Y t) + 1 := by
                nlinarith only [hW1, hX1, hXneg, hp0]
              have hθ1le : θ (X (t + 1)) (Y (t + 1)) ≤ 1 := by
                nlinarith only [hθ1, hX1, hXneg, hX1le, hp0, hq0, hq1]
              have hθtge : W (X t) (Y t) - 1 ≤ θ (X t) (Y t) := by
                nlinarith only [hWt, hθt, hX1, hXneg, hX1le, hp0, hq0, hq1]
              dsimp only [H]
              nlinarith only [hWle, hW_nonneg (X t) (Y t), hW_nonneg (X (t + 1)) (Y (t + 1)),
                hθ1le, hθtge]
  -- Linear growth of `H` gives `W t = O(√t)`, hence `W t / (t + 1) → 0`.
  have hH_le (t : ℕ) : H (X t) (Y t) ≤ H (X 0) (Y 0) + 48 * (t : ℝ) := by
    induction t with
    | zero => simp
    | succ t ih =>
      push_cast
      linarith only [ih, hH_step t]
  have hW_tendsto : Tendsto (fun t : ℕ => W (X t) (Y t) / ((t : ℝ) + 1)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun t : ℕ => (W (X t) (Y t) / ((t : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      let C : ℝ := max (H (X 0) (Y 0)) 0 + 48
      have hC : 0 ≤ C := by positivity
      have hupper : Tendsto (fun t : ℕ => C / ((t : ℝ) + 1)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
      refine squeeze_zero (fun t => sq_nonneg _) (fun t => ?_) hupper
      rw [div_pow]
      have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hWsq : W (X t) (Y t) ^ 2 ≤ C * ((t : ℝ) + 1) := by
        have h1 : W (X t) (Y t) ^ 2 ≤ H (X t) (Y t) := by
          dsimp only [H]; linarith only [hθ_nonneg (X t) (Y t)]
        have h2 := hH_le t
        have h3 : H (X 0) (Y 0) ≤ max (H (X 0) (Y 0)) 0 := le_max_left _ _
        have h3' : 0 ≤ max (H (X 0) (Y 0)) 0 := le_max_right _ _
        have h4 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
        dsimp only [C]
        nlinarith only [h1, h2, h3, h3', h4]
      rw [div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
      nlinarith only [hWsq, hpos]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun t => ?_
    exact Real.sqrt_sq (div_nonneg (hW_nonneg _ _) (by positivity))
  -- Since `m * |X t| ≤ W` and `m * |Y t| ≤ W`, both `X t / (t + 1)` and `Y t / (t + 1)` → `0`.
  let m : ℝ := min (min pStar (1 - pStar)) (min qStar (1 - qStar))
  have hm : 0 < m := lt_min (lt_min hp0 (sub_pos.mpr hp1)) (lt_min hq0 (sub_pos.mpr hq1))
  have hm_le_p : m ≤ pStar := (min_le_left _ _).trans (min_le_left _ _)
  have hm_le_1p : m ≤ 1 - pStar := (min_le_left _ _).trans (min_le_right _ _)
  have hm_le_q : m ≤ qStar := (min_le_right _ _).trans (min_le_left _ _)
  have hm_le_1q : m ≤ 1 - qStar := (min_le_right _ _).trans (min_le_right _ _)
  have hX_abs (t : ℕ) : |X t / ((t : ℝ) + 1)| ≤ W (X t) (Y t) / ((t : ℝ) + 1) / m := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1), div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : m * |X t| ≤ f1 (X t) := by
      rcases le_or_gt 0 (X t) with hx | hx
      · rw [abs_of_nonneg hx, hf1_nonneg_eq hx]; exact mul_le_mul_of_nonneg_right hm_le_q hx
      · rw [abs_of_neg hx, hf1_nonpos_eq hx.le]; nlinarith only [hm_le_1q, hx]
    have h2 : f1 (X t) ≤ W (X t) (Y t) := by dsimp only [W]; linarith only [hf2_nonneg (Y t)]
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    nlinarith only [h1, h2, hpos]
  have hY_abs (t : ℕ) : |Y t / ((t : ℝ) + 1)| ≤ W (X t) (Y t) / ((t : ℝ) + 1) / m := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (t : ℝ) + 1), div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : m * |Y t| ≤ f2 (Y t) := by
      rcases le_or_gt 0 (Y t) with hy | hy
      · rw [abs_of_nonneg hy, hf2_nonneg_eq hy]; exact mul_le_mul_of_nonneg_right hm_le_1p hy
      · rw [abs_of_neg hy, hf2_nonpos_eq hy.le]; nlinarith only [hm_le_p, hy]
    have h2 : f2 (Y t) ≤ W (X t) (Y t) := by dsimp only [W]; linarith only [hf1_nonneg (X t)]
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    nlinarith only [h1, h2, hpos]
  have hdiv : Tendsto (fun t : ℕ => W (X t) (Y t) / ((t : ℝ) + 1) / m) atTop (𝓝 0) := by
    simpa [zero_div] using hW_tendsto.div_const m
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun t => by rw [Real.norm_eq_abs]; exact hX_abs t) hdiv),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun t => by rw [Real.norm_eq_abs]; exact hY_abs t) hdiv)⟩

/-- Helper: if a `{0, 1}` sequence is eventually constant at `c`, its Cesàro mean tends to `c`. -/
private theorem tendsto_average_of_eventually_eq {a : ℕ → ℝ} {c : ℝ}
    (ha : ∀ t, 0 ≤ a t ∧ a t ≤ 1) (heq : ∀ᶠ t in atTop, a t = c) :
    Tendsto (fun t : ℕ => (∑ k ∈ range (t + 1), a k) / ((t : ℝ) + 1)) atTop (𝓝 c) := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp heq
  have hbound (t : ℕ) (ht : T ≤ t) :
      |(∑ k ∈ range (t + 1), a k) / ((t : ℝ) + 1) - c| ≤
        (∑ k ∈ range T, |a k - c|) / ((t : ℝ) + 1) := by
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hdiff : (∑ k ∈ range (t + 1), a k) / ((t : ℝ) + 1) - c =
        (∑ k ∈ range (t + 1), (a k - c)) / ((t : ℝ) + 1) := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sub_div]
      push_cast
      rw [mul_div_cancel_left₀ _ hpos.ne']
    rw [hdiff, abs_div, abs_of_pos hpos]
    refine div_le_div_of_nonneg_right ?_ hpos.le
    have hsplit : range (t + 1) = range T ∪ Ico T (t + 1) := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    rw [hsplit, sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 => by
      rw [mem_range] at hk1; rw [mem_Ico] at hk2; omega)]
    have hzero : ∑ k ∈ Ico T (t + 1), (a k - c) = 0 :=
      sum_eq_zero fun k hk => by rw [hT k (mem_Ico.mp hk).1, sub_self]
    rw [hzero, add_zero]
    exact abs_sum_le_sum_abs (f := fun k => a k - c) _
  have hupper : Tendsto (fun t : ℕ => (∑ k ∈ range T, |a k - c|) / ((t : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (∑ k ∈ range T, |a k - c|)
  have _ := ha
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨T, fun t ht => by simpa [Real.norm_eq_abs] using hbound t ht⟩) hupper

/-- Auxiliary convergence lemma for a normalized 2×2 zero-sum fictitious play in all cases
(both interior and boundary saddle points), assuming `α > 0`. -/
private theorem tendsto_gaps_zero_twoByTwo_pos {pStar qStar : ℝ}
    {u w : ℕ → ℝ} (hu01 : ∀ t, u t = 0 ∨ u t = 1) (hw01 : ∀ t, w t = 0 ∨ w t = 1)
    (hbrU_pos : ∀ t, qStar < (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1) → u (t + 1) = 1)
    (hbrU_neg : ∀ t, (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1) < qStar → u (t + 1) = 0)
    (hbrW_pos : ∀ t, pStar < (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1) → w (t + 1) = 0)
    (hbrW_neg : ∀ t, (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1) < pStar → w (t + 1) = 1) :
    let p := fun t : ℕ => (∑ k ∈ range (t + 1), u k) / ((t : ℝ) + 1)
    let q := fun t : ℕ => (∑ k ∈ range (t + 1), w k) / ((t : ℝ) + 1)
    Tendsto (fun t => max ((1 - p t) * (q t - qStar)) (-p t * (q t - qStar))) atTop (𝓝 0) ∧
    Tendsto (fun t => max (q t * (p t - pStar)) (-(1 - q t) * (p t - pStar))) atTop (𝓝 0) := by
  intro p q
  have hu_bounds (t : ℕ) : 0 ≤ u t ∧ u t ≤ 1 := by rcases hu01 t with h | h <;> rw [h] <;> norm_num
  have hw_bounds (t : ℕ) : 0 ≤ w t ∧ w t ≤ 1 := by rcases hw01 t with h | h <;> rw [h] <;> norm_num
  have hp_bounds (t : ℕ) : 0 ≤ p t ∧ p t ≤ 1 := by
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    constructor
    · exact div_nonneg (sum_nonneg fun k _ => (hu_bounds k).1) hpos.le
    · rw [div_le_one hpos]
      calc ∑ k ∈ range (t + 1), u k ≤ ∑ _k ∈ range (t + 1), (1 : ℝ) :=
            sum_le_sum fun k _ => (hu_bounds k).2
        _ = (t : ℝ) + 1 := by simp [sum_const]
  have hq_bounds (t : ℕ) : 0 ≤ q t ∧ q t ≤ 1 := by
    have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    constructor
    · exact div_nonneg (sum_nonneg fun k _ => (hw_bounds k).1) hpos.le
    · rw [div_le_one hpos]
      calc ∑ k ∈ range (t + 1), w k ≤ ∑ _k ∈ range (t + 1), (1 : ℝ) :=
            sum_le_sum fun k _ => (hw_bounds k).2
        _ = (t : ℝ) + 1 := by simp [sum_const]
  -- Helper: once `p → 1`, `q` responds cleanly and Col's gap tends to `0`.
  have hcol_of_p_to_one (hp1 : Tendsto p atTop (𝓝 1)) :
      Tendsto (fun t => max (q t * (p t - pStar)) (-(1 - q t) * (p t - pStar))) atTop (𝓝 0) := by
    rcases lt_trichotomy pStar 1 with hlt | rfl | hgt
    · have hw_ev : ∀ᶠ t in atTop, w t = 0 := by
        obtain ⟨T, hT⟩ := eventually_atTop.mp (hp1.eventually (lt_mem_nhds hlt))
        exact eventually_atTop.mpr ⟨T + 1, fun t ht => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          exact hbrW_pos k (hT k (by omega))⟩
      have hq0 : Tendsto q atTop (𝓝 0) := tendsto_average_of_eventually_eq hw_bounds hw_ev
      have h1 : Tendsto (fun t => q t * (p t - pStar)) atTop (𝓝 0) := by
        simpa using hq0.mul (hp1.sub tendsto_const_nhds)
      have h2 : ∀ᶠ t in atTop, -(1 - q t) * (p t - pStar) ≤ 0 := by
        filter_upwards [hp1.eventually (lt_mem_nhds hlt)] with t ht
        nlinarith only [ht, (hq_bounds t).2]
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h1
      · by_cases hx : pStar ≤ p t
        · exact (mul_nonneg (hq_bounds t).1 (sub_nonneg.mpr hx)).trans (le_max_left _ _)
        · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2])
            (by linarith)).trans (le_max_right _ _)
      · filter_upwards [h2, hp1.eventually (lt_mem_nhds hlt)] with t ht hpt
        exact max_le le_rfl (ht.trans (mul_nonneg (hq_bounds t).1 (sub_nonneg.mpr hpt.le)))
    · have hgap_le (t : ℕ) : max (q t * (p t - 1)) (-(1 - q t) * (p t - 1)) ≤ |p t - 1| := by
        refine max_le ?_ ?_
        · have := (hq_bounds t).1; have := (hp_bounds t).2; have := abs_nonneg (p t - 1)
          nlinarith
        · have := (hq_bounds t).1; have := (hq_bounds t).2; have := neg_le_abs (p t - 1)
          have := (hp_bounds t).2; nlinarith
      have habs : Tendsto (fun t => |p t - 1|) atTop (𝓝 0) := by
        simpa [sub_self] using (hp1.sub_const 1).abs
      refine squeeze_zero (fun t => ?_) hgap_le habs
      exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2])
        (by linarith [(hp_bounds t).2])).trans (le_max_right _ _)
    · have hw_ev : ∀ᶠ t in atTop, w t = 1 := eventually_atTop.mpr ⟨1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrW_neg k ((hp_bounds k).2.trans_lt hgt)⟩
      have hq1 : Tendsto q atTop (𝓝 1) := tendsto_average_of_eventually_eq hw_bounds hw_ev
      have h1 : Tendsto (fun t => -(1 - q t) * (p t - pStar)) atTop (𝓝 0) := by
        simpa using ((hq1.const_sub 1).neg).mul (hp1.sub_const pStar)
      refine squeeze_zero (fun t => ?_) (fun t => ?_) h1
      · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2])
          (by linarith [(hp_bounds t).2, hgt])).trans (le_max_right _ _)
      · refine max_le ?_ le_rfl
        have hneg : q t * (p t - pStar) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (hq_bounds t).1 (by linarith [(hp_bounds t).2, hgt])
        have hpos : 0 ≤ -(1 - q t) * (p t - pStar) := by
          nlinarith only [(hq_bounds t).2, (hp_bounds t).2, hgt]
        exact hneg.trans hpos
  -- Symmetric helper: once `p → 0`, Col's gap tends to `0`.
  have hcol_of_p_to_zero (hp0 : Tendsto p atTop (𝓝 0)) :
      Tendsto (fun t => max (q t * (p t - pStar)) (-(1 - q t) * (p t - pStar))) atTop (𝓝 0) := by
    rcases lt_trichotomy pStar 0 with hlt | rfl | hgt
    · have hw_ev : ∀ᶠ t in atTop, w t = 0 := eventually_atTop.mpr ⟨1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrW_pos k (hlt.trans_le (hp_bounds k).1)⟩
      have hq0 : Tendsto q atTop (𝓝 0) := tendsto_average_of_eventually_eq hw_bounds hw_ev
      have h1 : Tendsto (fun t => q t * (p t - pStar)) atTop (𝓝 0) := by
        simpa using hq0.mul (hp0.sub tendsto_const_nhds)
      refine squeeze_zero (fun t => ?_) (fun t => ?_) h1
      · exact (mul_nonneg (hq_bounds t).1 (by linarith [(hp_bounds t).1, hlt])).trans
          (le_max_left _ _)
      · refine max_le le_rfl ?_
        nlinarith only [(hq_bounds t).1, (hq_bounds t).2, (hp_bounds t).1, hlt]
    · have hgap_le (t : ℕ) : max (q t * (p t - 0)) (-(1 - q t) * (p t - 0)) ≤ p t := by
        refine max_le ?_ ?_ <;> nlinarith only [(hq_bounds t).1, (hq_bounds t).2, (hp_bounds t).1]
      refine squeeze_zero (fun t => ?_) hgap_le hp0
      exact (mul_nonneg (hq_bounds t).1 (by linarith [(hp_bounds t).1])).trans (le_max_left _ _)
    · have hw_ev : ∀ᶠ t in atTop, w t = 1 := by
        obtain ⟨T, hT⟩ := eventually_atTop.mp (hp0.eventually (gt_mem_nhds hgt))
        exact eventually_atTop.mpr ⟨T + 1, fun t ht => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          exact hbrW_neg k (hT k (by omega))⟩
      have hq1 : Tendsto q atTop (𝓝 1) := tendsto_average_of_eventually_eq hw_bounds hw_ev
      have h1 : Tendsto (fun t => -(1 - q t) * (p t - pStar)) atTop (𝓝 0) := by
        simpa using ((hq1.const_sub 1).neg).mul (hp0.sub_const pStar)
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h1
      · by_cases hx : pStar ≤ p t
        · exact (mul_nonneg (hq_bounds t).1 (sub_nonneg.mpr hx)).trans (le_max_left _ _)
        · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2])
            (by linarith)).trans (le_max_right _ _)
      · filter_upwards [hp0.eventually (gt_mem_nhds hgt)] with t hpt
        refine max_le ?_ le_rfl
        nlinarith only [(hq_bounds t).1, (hq_bounds t).2, hpt]
  -- Symmetric helpers when `q → 1` or `q → 0`: Row's gap tends to `0`.
  have hrow_of_q_to_one (hq1 : Tendsto q atTop (𝓝 1)) :
      Tendsto (fun t => max ((1 - p t) * (q t - qStar)) (-p t * (q t - qStar))) atTop (𝓝 0) := by
    rcases lt_trichotomy qStar 1 with hlt | rfl | hgt
    · have hu_ev : ∀ᶠ t in atTop, u t = 1 := by
        obtain ⟨T, hT⟩ := eventually_atTop.mp (hq1.eventually (lt_mem_nhds hlt))
        exact eventually_atTop.mpr ⟨T + 1, fun t ht => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          exact hbrU_pos k (hT k (by omega))⟩
      have hp1 : Tendsto p atTop (𝓝 1) := tendsto_average_of_eventually_eq hu_bounds hu_ev
      have h1 : Tendsto (fun t => (1 - p t) * (q t - qStar)) atTop (𝓝 0) := by
        simpa using (hp1.const_sub 1).mul (hq1.sub_const qStar)
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h1
      · by_cases hy : qStar ≤ q t
        · exact (mul_nonneg (by linarith [(hp_bounds t).2]) (sub_nonneg.mpr hy)).trans
            (le_max_left _ _)
        · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1])
            (by linarith)).trans (le_max_right _ _)
      · filter_upwards [hq1.eventually (lt_mem_nhds hlt)] with t hqt
        refine max_le le_rfl ?_
        nlinarith only [(hp_bounds t).1, (hp_bounds t).2, hqt]
    · have hgap_le (t : ℕ) : max ((1 - p t) * (q t - 1)) (-p t * (q t - 1)) ≤ |q t - 1| := by
        refine max_le ?_ ?_
        · have := (hp_bounds t).2; have := (hq_bounds t).2; have := abs_nonneg (q t - 1)
          nlinarith
        · have := (hp_bounds t).1; have := (hp_bounds t).2; have := (hq_bounds t).2
          have := neg_le_abs (q t - 1); nlinarith
      have habs : Tendsto (fun t => |q t - 1|) atTop (𝓝 0) := by
        simpa [sub_self] using (hq1.sub_const 1).abs
      refine squeeze_zero (fun t => ?_) hgap_le habs
      exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1])
        (by linarith [(hq_bounds t).2])).trans (le_max_right _ _)
    · have hu_ev : ∀ᶠ t in atTop, u t = 0 := eventually_atTop.mpr ⟨1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrU_neg k ((hq_bounds k).2.trans_lt hgt)⟩
      have hp0 : Tendsto p atTop (𝓝 0) := tendsto_average_of_eventually_eq hu_bounds hu_ev
      have h1 : Tendsto (fun t => -p t * (q t - qStar)) atTop (𝓝 0) := by
        simpa using hp0.neg.mul (hq1.sub tendsto_const_nhds)
      refine squeeze_zero (fun t => ?_) (fun t => ?_) h1
      · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1])
          (by linarith [(hq_bounds t).2, hgt])).trans (le_max_right _ _)
      · refine max_le ?_ le_rfl
        nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).2, hgt]
  have hrow_of_q_to_zero (hq0 : Tendsto q atTop (𝓝 0)) :
      Tendsto (fun t => max ((1 - p t) * (q t - qStar)) (-p t * (q t - qStar))) atTop (𝓝 0) := by
    rcases lt_trichotomy qStar 0 with hlt | rfl | hgt
    · have hu_ev : ∀ᶠ t in atTop, u t = 1 := eventually_atTop.mpr ⟨1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrU_pos k (hlt.trans_le (hq_bounds k).1)⟩
      have hp1 : Tendsto p atTop (𝓝 1) := tendsto_average_of_eventually_eq hu_bounds hu_ev
      have h1 : Tendsto (fun t => (1 - p t) * (q t - qStar)) atTop (𝓝 0) := by
        simpa using (hp1.const_sub 1).mul (hq0.sub_const qStar)
      refine squeeze_zero (fun t => ?_) (fun t => ?_) h1
      · exact (mul_nonneg (by linarith [(hp_bounds t).2])
            (by linarith [(hq_bounds t).1, hlt])).trans (le_max_left _ _)
      · refine max_le le_rfl ?_
        nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1, hlt]
    · have hgap_le (t : ℕ) : max ((1 - p t) * (q t - 0)) (-p t * (q t - 0)) ≤ q t := by
        refine max_le ?_ ?_ <;> nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1]
      refine squeeze_zero (fun t => ?_) hgap_le hq0
      exact (mul_nonneg (by linarith [(hp_bounds t).2]) (by linarith [(hq_bounds t).1])).trans
        (le_max_left _ _)
    · have hu_ev : ∀ᶠ t in atTop, u t = 0 := by
        obtain ⟨T, hT⟩ := eventually_atTop.mp (hq0.eventually (gt_mem_nhds hgt))
        exact eventually_atTop.mpr ⟨T + 1, fun t ht => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
          exact hbrU_neg k (hT k (by omega))⟩
      have hp0 : Tendsto p atTop (𝓝 0) := tendsto_average_of_eventually_eq hu_bounds hu_ev
      have h1 : Tendsto (fun t => -p t * (q t - qStar)) atTop (𝓝 0) := by
        simpa using hp0.neg.mul (hq0.sub tendsto_const_nhds)
      refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ h1
      · by_cases hy : qStar ≤ q t
        · exact (mul_nonneg (by linarith [(hp_bounds t).2]) (sub_nonneg.mpr hy)).trans
            (le_max_left _ _)
        · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1])
            (by linarith)).trans (le_max_right _ _)
      · filter_upwards [hq0.eventually (gt_mem_nhds hgt)] with t hqt
        refine max_le ?_ le_rfl
        nlinarith only [(hp_bounds t).1, (hp_bounds t).2, hqt]
  -- Now split on boundary vs interior `(pStar, qStar)`.
  by_cases hq_le0 : qStar ≤ 0
  · by_cases hex : ∃ t₀, qStar < q t₀
    · obtain ⟨t₀, ht₀⟩ := hex
      have hgt_all (t : ℕ) (ht : t₀ ≤ t) : qStar < q t := by
        rcases hq_le0.eq_or_lt with rfl | hneg
        · have hsum_pos : 0 < ∑ k ∈ range (t₀ + 1), w k := by
            have := ht₀
            dsimp only [q] at this
            exact (div_pos_iff_of_pos_right (by positivity)).mp this
          have hsub : range (t₀ + 1) ⊆ range (t + 1) := range_mono (by omega)
          have hsum_le : ∑ k ∈ range (t₀ + 1), w k ≤ ∑ k ∈ range (t + 1), w k :=
            sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => (hw_bounds k).1
          exact div_pos (hsum_pos.trans_le hsum_le) (by positivity)
        · exact hneg.trans_le (hq_bounds t).1
      have hu_ev : ∀ᶠ t in atTop, u t = 1 := eventually_atTop.mpr ⟨t₀ + 1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrU_pos k (hgt_all k (by omega))⟩
      have hp1 : Tendsto p atTop (𝓝 1) := tendsto_average_of_eventually_eq hu_bounds hu_ev
      refine ⟨?_, hcol_of_p_to_one hp1⟩
      have hgap_le (t : ℕ) : max ((1 - p t) * (q t - qStar)) (-p t * (q t - qStar)) ≤
          (1 - p t) * (1 - qStar) := by
        refine max_le ?_ ?_ <;>
          nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1, (hq_bounds t).2,
            hq_le0]
      have hupper : Tendsto (fun t => (1 - p t) * (1 - qStar)) atTop (𝓝 0) := by
        simpa using (hp1.const_sub 1).mul_const (1 - qStar)
      refine squeeze_zero (fun t => ?_) hgap_le hupper
      exact (mul_nonneg (by linarith [(hp_bounds t).2])
        (by linarith [(hq_bounds t).1, hq_le0])).trans (le_max_left _ _)
    · push Not at hex
      have hq_eq (t : ℕ) : q t = 0 ∧ qStar = 0 := by
        have h1 := hex t; have h2 := (hq_bounds t).1
        exact ⟨by linarith, by linarith⟩
      have hw_zero (t : ℕ) : w (t + 1) = 0 := by
        have hsum0 (n : ℕ) : ∑ k ∈ range (n + 1), w k = 0 := by
          have := (hq_eq n).1
          dsimp only [q] at this
          exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
        have h1 := hsum0 (t + 1)
        rw [sum_range_succ, hsum0 t, zero_add] at h1
        exact h1
      have hp_ge (t : ℕ) : pStar ≤ p t := by
        by_contra hlt
        have := hbrW_neg t (not_le.mp hlt)
        linarith only [this, hw_zero t]
      constructor
      · refine tendsto_const_nhds.congr fun t => ?_
        simp [(hq_eq t).1, (hq_eq t).2]
      · refine tendsto_const_nhds.congr fun t => ?_
        have hq0 := (hq_eq t).1
        have hge := hp_ge t
        rw [hq0, zero_mul, sub_zero, neg_one_mul]
        exact (max_eq_left (by linarith)).symm
  push Not at hq_le0
  by_cases hq_ge1 : 1 ≤ qStar
  · by_cases hex : ∃ t₀, q t₀ < qStar
    · obtain ⟨t₀, ht₀⟩ := hex
      have hlt_all (t : ℕ) (ht : t₀ ≤ t) : q t < qStar := by
        rcases hq_ge1.eq_or_lt with rfl | hgt
        · have hsum_lt : ∑ k ∈ range (t₀ + 1), w k < (t₀ : ℝ) + 1 := by
            have := ht₀; dsimp only [q] at this
            exact (div_lt_one (by positivity)).mp this
          have hsum_le : ∑ k ∈ range (t + 1), (1 - w k) ≥ ∑ k ∈ range (t₀ + 1), (1 - w k) :=
            sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
              fun k _ _ => by linarith [(hw_bounds k).2]
          have h1 : ∑ k ∈ range (t₀ + 1), (1 - w k) =
              ((t₀ : ℝ) + 1) - ∑ k ∈ range (t₀ + 1), w k := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
          have h2 : ∑ k ∈ range (t + 1), (1 - w k) =
              ((t : ℝ) + 1) - ∑ k ∈ range (t + 1), w k := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
          dsimp only [q]
          rw [div_lt_one (by positivity)]
          linarith only [hsum_lt, hsum_le, h1, h2]
        · exact (hq_bounds t).2.trans_lt hgt
      have hu_ev : ∀ᶠ t in atTop, u t = 0 := eventually_atTop.mpr ⟨t₀ + 1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrU_neg k (hlt_all k (by omega))⟩
      have hp0 : Tendsto p atTop (𝓝 0) := tendsto_average_of_eventually_eq hu_bounds hu_ev
      refine ⟨?_, hcol_of_p_to_zero hp0⟩
      have hgap_le (t : ℕ) : max ((1 - p t) * (q t - qStar)) (-p t * (q t - qStar)) ≤
          p t * qStar := by
        refine max_le ?_ ?_ <;>
          nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1, (hq_bounds t).2,
            hq_ge1]
      have hupper : Tendsto (fun t => p t * qStar) atTop (𝓝 0) := by
        simpa using hp0.mul tendsto_const_nhds
      refine squeeze_zero (fun t => ?_) hgap_le hupper
      exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1])
        (by linarith [(hq_bounds t).2, hq_ge1])).trans (le_max_right _ _)
    · push Not at hex
      have hq_eq (t : ℕ) : q t = 1 ∧ qStar = 1 := by
        have h1 := hex t; have h2 := (hq_bounds t).2
        exact ⟨by linarith, by linarith⟩
      have hw_one (t : ℕ) : w (t + 1) = 1 := by
        have hsum1 (n : ℕ) : ∑ k ∈ range (n + 1), w k = (n : ℝ) + 1 := by
          have := (hq_eq n).1; dsimp only [q] at this
          exact (div_eq_one_iff_eq (by positivity)).mp this
        have h1 := hsum1 (t + 1)
        rw [sum_range_succ, hsum1 t] at h1
        push_cast at h1; linarith only [h1]
      have hp_le (t : ℕ) : p t ≤ pStar := by
        by_contra hgt
        have := hbrW_pos t (not_le.mp hgt)
        linarith only [this, hw_one t]
      constructor
      · refine tendsto_const_nhds.congr fun t => ?_
        simp [(hq_eq t).1, (hq_eq t).2]
      · refine tendsto_const_nhds.congr fun t => ?_
        have hq1 := (hq_eq t).1
        have hle := hp_le t
        rw [hq1, sub_self, neg_zero, zero_mul, one_mul]
        exact (max_eq_right (by linarith)).symm
  push Not at hq_ge1
  by_cases hp_le0 : pStar ≤ 0
  · by_cases hex : ∃ t₀, pStar < p t₀
    · obtain ⟨t₀, ht₀⟩ := hex
      have hgt_all (t : ℕ) (ht : t₀ ≤ t) : pStar < p t := by
        rcases hp_le0.eq_or_lt with rfl | hneg
        · have hsum_pos : 0 < ∑ k ∈ range (t₀ + 1), u k := by
            have := ht₀; dsimp only [p] at this
            exact (div_pos_iff_of_pos_right (by positivity)).mp this
          have hsum_le : ∑ k ∈ range (t₀ + 1), u k ≤ ∑ k ∈ range (t + 1), u k :=
            sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun k _ _ => (hu_bounds k).1
          exact div_pos (hsum_pos.trans_le hsum_le) (by positivity)
        · exact hneg.trans_le (hp_bounds t).1
      have hw_ev : ∀ᶠ t in atTop, w t = 0 := eventually_atTop.mpr ⟨t₀ + 1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrW_pos k (hgt_all k (by omega))⟩
      have hq0 : Tendsto q atTop (𝓝 0) := tendsto_average_of_eventually_eq hw_bounds hw_ev
      refine ⟨hrow_of_q_to_zero hq0, ?_⟩
      have hgap_le (t : ℕ) : max (q t * (p t - pStar)) (-(1 - q t) * (p t - pStar)) ≤
          q t * (1 - pStar) := by
        refine max_le ?_ ?_ <;>
          nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1, (hq_bounds t).2,
            hp_le0]
      have hupper : Tendsto (fun t => q t * (1 - pStar)) atTop (𝓝 0) := by
        simpa using hq0.mul tendsto_const_nhds
      refine squeeze_zero (fun t => ?_) hgap_le hupper
      exact (mul_nonneg (hq_bounds t).1 (by linarith [(hp_bounds t).1, hp_le0])).trans
        (le_max_left _ _)
    · push Not at hex
      have hp_eq (t : ℕ) : p t = 0 ∧ pStar = 0 := by
        have h1 := hex t; have h2 := (hp_bounds t).1
        exact ⟨by linarith, by linarith⟩
      have hu_zero (t : ℕ) : u (t + 1) = 0 := by
        have hsum0 (n : ℕ) : ∑ k ∈ range (n + 1), u k = 0 := by
          have := (hp_eq n).1; dsimp only [p] at this
          exact (div_eq_zero_iff.mp this).resolve_right (by positivity)
        have h1 := hsum0 (t + 1)
        rw [sum_range_succ, hsum0 t, zero_add] at h1
        exact h1
      have hq_le (t : ℕ) : q t ≤ qStar := by
        by_contra hgt
        have := hbrU_pos t (not_le.mp hgt)
        linarith only [this, hu_zero t]
      constructor
      · refine tendsto_const_nhds.congr fun t => ?_
        have hp0 := (hp_eq t).1
        have hle := hq_le t
        rw [hp0, sub_zero, one_mul, neg_zero, zero_mul]
        exact (max_eq_right (by linarith)).symm
      · refine tendsto_const_nhds.congr fun t => ?_
        simp [(hp_eq t).1, (hp_eq t).2]
  push Not at hp_le0
  by_cases hp_ge1 : 1 ≤ pStar
  · by_cases hex : ∃ t₀, p t₀ < pStar
    · obtain ⟨t₀, ht₀⟩ := hex
      have hlt_all (t : ℕ) (ht : t₀ ≤ t) : p t < pStar := by
        rcases hp_ge1.eq_or_lt with rfl | hgt
        · have hsum_lt : ∑ k ∈ range (t₀ + 1), u k < (t₀ : ℝ) + 1 := by
            have := ht₀; dsimp only [p] at this
            exact (div_lt_one (by positivity)).mp this
          have hsum_le : ∑ k ∈ range (t + 1), (1 - u k) ≥ ∑ k ∈ range (t₀ + 1), (1 - u k) :=
            sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
              fun k _ _ => by linarith [(hu_bounds k).2]
          have h1 : ∑ k ∈ range (t₀ + 1), (1 - u k) =
              ((t₀ : ℝ) + 1) - ∑ k ∈ range (t₀ + 1), u k := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
          have h2 : ∑ k ∈ range (t + 1), (1 - u k) =
              ((t : ℝ) + 1) - ∑ k ∈ range (t + 1), u k := by
            rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]; push_cast; rfl
          dsimp only [p]
          rw [div_lt_one (by positivity)]
          linarith only [hsum_lt, hsum_le, h1, h2]
        · exact (hp_bounds t).2.trans_lt hgt
      have hw_ev : ∀ᶠ t in atTop, w t = 1 := eventually_atTop.mpr ⟨t₀ + 1, fun t ht => by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        exact hbrW_neg k (hlt_all k (by omega))⟩
      have hq1 : Tendsto q atTop (𝓝 1) := tendsto_average_of_eventually_eq hw_bounds hw_ev
      refine ⟨hrow_of_q_to_one hq1, ?_⟩
      have hgap_le (t : ℕ) : max (q t * (p t - pStar)) (-(1 - q t) * (p t - pStar)) ≤
          (1 - q t) * pStar := by
        refine max_le ?_ ?_ <;>
          nlinarith only [(hp_bounds t).1, (hp_bounds t).2, (hq_bounds t).1, (hq_bounds t).2,
            hp_ge1]
      have hupper : Tendsto (fun t => (1 - q t) * pStar) atTop (𝓝 0) := by
        simpa using (hq1.const_sub 1).mul_const pStar
      refine squeeze_zero (fun t => ?_) hgap_le hupper
      exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2])
        (by linarith [(hp_bounds t).2, hp_ge1])).trans (le_max_right _ _)
    · push Not at hex
      have hp_eq (t : ℕ) : p t = 1 ∧ pStar = 1 := by
        have h1 := hex t; have h2 := (hp_bounds t).2
        exact ⟨by linarith, by linarith⟩
      have hu_one (t : ℕ) : u (t + 1) = 1 := by
        have hsum1 (n : ℕ) : ∑ k ∈ range (n + 1), u k = (n : ℝ) + 1 := by
          have := (hp_eq n).1; dsimp only [p] at this
          exact (div_eq_one_iff_eq (by positivity)).mp this
        have h1 := hsum1 (t + 1)
        rw [sum_range_succ, hsum1 t] at h1
        push_cast at h1; linarith only [h1]
      have hq_ge (t : ℕ) : qStar ≤ q t := by
        by_contra hlt
        have := hbrU_neg t (not_le.mp hlt)
        linarith only [this, hu_one t]
      constructor
      · refine tendsto_const_nhds.congr fun t => ?_
        have hp1 := (hp_eq t).1
        have hge := hq_ge t
        rw [hp1, sub_self, zero_mul]
        exact (max_eq_left (by linarith)).symm
      · refine tendsto_const_nhds.congr fun t => ?_
        simp [(hp_eq t).1, (hp_eq t).2]
  push Not at hp_ge1
  -- Interior case: `0 < pStar < 1` and `0 < qStar < 1`.
  let X : ℕ → ℝ := fun t => (∑ k ∈ range (t + 1), u k) - ((t : ℝ) + 1) * pStar
  let Y : ℕ → ℝ := fun t => (∑ k ∈ range (t + 1), w k) - ((t : ℝ) + 1) * qStar
  have hXdiv (t : ℕ) : X t / ((t : ℝ) + 1) = p t - pStar := by
    dsimp only [X, p]; rw [sub_div, mul_div_cancel_left₀ _ (by positivity)]
  have hYdiv (t : ℕ) : Y t / ((t : ℝ) + 1) = q t - qStar := by
    dsimp only [Y, q]; rw [sub_div, mul_div_cancel_left₀ _ (by positivity)]
  have hXY := tendsto_zero_interior_twoByTwo hp_le0 hp_ge1 hq_le0 hq_ge1 hu01 hw01
    (X := X) (Y := Y)
    (fun t => by dsimp only [X]; rw [sum_range_succ]; push_cast; ring)
    (fun t => by dsimp only [Y]; rw [sum_range_succ]; push_cast; ring)
    (fun t hY => hbrU_pos t (by
      have := div_pos hY (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      rw [hYdiv] at this; linarith))
    (fun t hY => hbrU_neg t (by
      have := div_neg_of_neg_of_pos hY (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      rw [hYdiv] at this; linarith))
    (fun t hX => hbrW_pos t (by
      have := div_pos hX (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      rw [hXdiv] at this; linarith))
    (fun t hX => hbrW_neg t (by
      have := div_neg_of_neg_of_pos hX (by positivity : (0 : ℝ) < (t : ℝ) + 1)
      rw [hXdiv] at this; linarith))
  have hp_sub : Tendsto (fun t => p t - pStar) atTop (𝓝 0) :=
    hXY.1.congr hXdiv
  have hq_sub : Tendsto (fun t => q t - qStar) atTop (𝓝 0) :=
    hXY.2.congr hYdiv
  constructor
  · refine squeeze_zero (fun t => ?_) (fun t => ?_) (by simpa using hq_sub.abs)
    · by_cases hy : 0 ≤ q t - qStar
      · exact (mul_nonneg (by linarith [(hp_bounds t).2]) hy).trans (le_max_left _ _)
      · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hp_bounds t).1]) (by linarith)).trans
          (le_max_right _ _)
    · refine max_le ?_ ?_
      · have := le_abs_self (q t - qStar); nlinarith only [this, (hp_bounds t).1, (hp_bounds t).2,
          abs_nonneg (q t - qStar)]
      · have := neg_le_abs (q t - qStar); nlinarith only [this, (hp_bounds t).1, (hp_bounds t).2,
          abs_nonneg (q t - qStar)]
  · refine squeeze_zero (fun t => ?_) (fun t => ?_) (by simpa using hp_sub.abs)
    · by_cases hx : 0 ≤ p t - pStar
      · exact (mul_nonneg (hq_bounds t).1 hx).trans (le_max_left _ _)
      · exact (mul_nonneg_of_nonpos_of_nonpos (by linarith [(hq_bounds t).2]) (by linarith)).trans
          (le_max_right _ _)
    · refine max_le ?_ ?_
      · have := le_abs_self (p t - pStar); nlinarith only [this, (hq_bounds t).1, (hq_bounds t).2,
          abs_nonneg (p t - pStar)]
      · have := neg_le_abs (p t - pStar); nlinarith only [this, (hq_bounds t).1, (hq_bounds t).2,
          abs_nonneg (p t - pStar)]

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
    rw [iConvexComb_eq_sum_univ, iConvexComb_eq_sum_univ, Fin.sum_univ_two, Fin.sum_univ_two]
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
    rw [iConvexComb_eq_sum_univ, iConvexComb_eq_sum_univ]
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
        rw [iConvexComb_eq_sum_univ]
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
        rw [iConvexComb_eq_sum_univ, Fin.sum_univ_two]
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

end TwoByTwo

end

end GameTheoryLib.TwoPlayerGame
