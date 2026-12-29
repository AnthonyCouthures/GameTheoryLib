module

public import GameTheoryLib.Examples.NormalForm.Cournot
public import GameTheoryLib.Repeated.Discounted.NashReversion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cournot collusion with Nash reversion

Identical marginal costs and linear demand make the deviation gain a quadratic.
Each firm must be able to produce the best response to the cartel. This also
leaves room for its smaller cartel and Cournot outputs. The price is unclamped,
as in the underlying stage game.
-/

namespace GameTheoryLib.Examples.CournotCollusion

public section

open Set

variable {N : Type*} [Fintype N] {a b c δ : ℝ} {capacity : N → ℝ}

local notation "n" => (Fintype.card N : ℝ)

/-- The repeated capacity-constrained Cournot game at common marginal cost `c`. -/
@[expose] def repeated (a b c : ℝ) (capacity : N → ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    RepeatedGame N :=
  ⟨(Cournot.game a b (fun _ q => c * q) capacity).toStrategicGame, δ, h₀, h₁⟩

/-- Profits are bounded on the product of the firms' capacity intervals. -/
theorem boundedPayoff (a b c : ℝ) (capacity : N → ℝ) (h₀ : 0 ≤ δ) (h₁ : δ < 1) (i : N) :
    (repeated a b c capacity h₀ h₁).BoundedPayoff i := by
  let X := ∀ j, Icc (0 : ℝ) (capacity j)
  have hq (j : N) : Continuous (fun q : X => (q j).val) :=
    continuous_subtype_val.comp (continuous_apply j)
  have hf : Continuous (fun q : X => |(a - b * ∑ j, (q j).val) * (q i).val - c * (q i).val|) :=
    (((continuous_const.sub (continuous_const.mul
      (continuous_finsetSum _ fun j _ => hq j))).mul (hq i)).sub
        (continuous_const.mul (hq i))).abs
  obtain ⟨M, hM⟩ := (isCompact_range hf).bddAbove
  exact ⟨M, fun q => hM ⟨q, rfl⟩⟩

/-- The unconstrained best response to the other firms' cartel quantities. -/
@[expose] noncomputable def bestOutput (a b c m : ℝ) : ℝ :=
  (m + 1) * (a - c) / (4 * b * m)

private theorem card_gt_one (hn : 2 ≤ Fintype.card N) : 1 < n := by
  exact_mod_cast hn

/-- Equal shares of the monopoly output are feasible. -/
@[expose] noncomputable def cartel (hn : 2 ≤ Fintype.card N) (hb : 0 < b) (hca : c < a)
    (hcap : ∀ i, bestOutput a b c n ≤ capacity i) :
    (Cournot.game a b (fun _ q => c * q) capacity).toStrategicGame.Profile := by
  have hn' : 1 < n := by exact_mod_cast hn
  have hn₀ : 0 < n := zero_lt_one.trans hn'
  have ha := sub_pos.mpr hca
  refine fun i => ⟨(a - c) / (2 * b * n), by positivity, le_trans ?_ (hcap i)⟩
  unfold bestOutput
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg ha.le hb.le) hn₀.le) (sub_nonneg.mpr hn'.le)]

/-- Output in the punishment phase is the static Cournot quantity. -/
@[expose] noncomputable def punishment (hb : 0 < b) (hca : c < a)
    (hcap : ∀ i, bestOutput a b c n ≤ capacity i) :
    (Cournot.game a b (fun _ q => c * q) capacity).toStrategicGame.Profile := by
  intro i
  have hn₀ : 0 < n := by
    let : Nonempty N := ⟨i⟩
    positivity
  have ha := sub_pos.mpr hca
  refine ⟨(a - c) / (b * (n + 1)), by positivity, le_trans ?_ (hcap i)⟩
  unfold bestOutput
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (n - 1))]

/-- Every firm plays its share of monopoly output until Nash reversion. -/
@[expose] noncomputable def collusion (h₀ : 0 ≤ δ) (h₁ : δ < 1)
    (hn : 2 ≤ Fintype.card N) (hb : 0 < b) (hca : c < a)
    (hcap : ∀ i, bestOutput a b c n ≤ capacity i) :
    (repeated a b c capacity h₀ h₁).Profile :=
  (repeated a b c capacity h₀ h₁).nashReversion (cartel hn hb hca hcap) (punishment hb hca hcap)

variable (hn : 2 ≤ Fintype.card N) (hb : 0 < b) (hca : c < a)
  (hcap : ∀ i, bestOutput a b c (Fintype.card N) ≤ capacity i)
  (h₀ : 0 ≤ δ) (h₁ : δ < 1)

/-- Each cartel member receives an equal share of monopoly profit. -/
theorem payoff_cartel (i : N) :
    (repeated a b c capacity h₀ h₁).stage.payoff (cartel hn hb hca hcap) i =
      (a - c) ^ 2 / (4 * b * n) := by
  have hn₀ : 0 < n := zero_lt_one.trans (card_gt_one hn)
  let q := (a - c) / (2 * b * n)
  change (a - b * ∑ _ : N, q) * q - c * q = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold q
  field_simp
  ring

/-- Profit per firm under permanent Nash reversion. -/
theorem payoff_punishment (i : N) :
    (repeated a b c capacity h₀ h₁).stage.payoff (punishment hb hca hcap) i =
      (a - c) ^ 2 / (b * (n + 1) ^ 2) := by
  let q := (a - c) / (b * (n + 1))
  change (a - b * ∑ _ : N, q) * q - c * q = _
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  unfold q
  field_simp
  ring

variable [DecidableEq N]

/-- The proposed punishment is a Nash equilibrium of the original stage game. -/
theorem punishment_isNashEquilibrium :
    (repeated a b c capacity h₀ h₁).stage.IsNashEquilibrium (punishment hb hca hcap) :=
  (Cournot.isNashEquilibrium_iff hb hca.le
    (fun i => (punishment hb hca hcap i).property.2) _).mpr fun _ => rfl

/-- Completing the square gives an attained maximum over all feasible deviations. -/
theorem deviation_isGreatest (i : N) :
    IsGreatest ((repeated a b c capacity h₀ h₁).deviationPayoffs (cartel hn hb hca hcap) i)
      (b * bestOutput a b c n ^ 2) := by
  have hn₀ : 0 < n := zero_lt_one.trans (card_gt_one hn)
  let G := repeated a b c capacity h₀ h₁
  let σ : G.stage.Profile := cartel hn hb hca hcap
  let q := (a - c) / (2 * b * n)
  have hprofit (x : G.stage.strategy i) :
      G.stage.payoff (StrategicGame.deviate σ i x) i =
        b * bestOutput a b c n ^ 2 - b * (x.val - bestOutput a b c n) ^ 2 := by
    have hsum : ∑ j, (StrategicGame.deviate σ i x j).val = (∑ _ : N, q) + (x.val - q) := by
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
        Finset.sum_eq_single_of_mem i (Finset.mem_univ i), StrategicGame.deviate_self]
      intro j _ hj
      rw [StrategicGame.deviate_of_ne σ x hj]
      exact sub_self q
    change (a - b * ∑ j, (StrategicGame.deviate σ i x j).val) *
      (StrategicGame.deviate σ i x i).val - c * (StrategicGame.deviate σ i x i).val = _
    rw [hsum, StrategicGame.deviate_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold q bestOutput
    field_simp
    ring
  constructor
  · have ha := sub_pos.mpr hca
    let x : G.stage.strategy i := ⟨bestOutput a b c n, by unfold bestOutput; positivity, hcap i⟩
    refine ⟨x, ?_⟩
    change G.stage.payoff (StrategicGame.deviate σ i x) i = _
    rw [hprofit, show x.val = bestOutput a b c n from rfl, sub_self]
    simp
  · rintro _ ⟨x, rfl⟩
    change G.stage.payoff (StrategicGame.deviate σ i x) i ≤ _
    rw [hprofit]
    exact sub_le_self _ (mul_nonneg hb.le (sq_nonneg _))

/-- The exact discount threshold for a cartel of at least two firms. -/
theorem collusion_iff :
    (repeated a b c capacity h₀ h₁).IsSubgamePerfect (collusion h₀ h₁ hn hb hca hcap) ↔
      (n + 1) ^ 2 / ((n + 1) ^ 2 + 4 * n) ≤ δ := by
  let G := repeated a b c capacity h₀ h₁
  have hn' := card_gt_one hn
  have hn₀ : 0 < n := zero_lt_one.trans hn'
  have gain (i : N) :
      G.stage.payoff (punishment hb hca hcap) i < G.stage.payoff (cartel hn hb hca hcap) i := by
    rw [payoff_punishment, payoff_cartel]
    apply div_lt_div_of_pos_left (pow_pos (sub_pos.mpr hca) _) (by positivity)
    linarith only [mul_pos hb (pow_pos (sub_pos.mpr hn') 2)]
  have hd (i : N) := (deviation_isGreatest hn hb hca hcap h₀ h₁ i).isLUB
  have ratio (i : N) :
      (b * bestOutput a b c n ^ 2 - G.stage.payoff (cartel hn hb hca hcap) i) /
        (b * bestOutput a b c n ^ 2 - G.stage.payoff (punishment hb hca hcap) i) =
        (n + 1) ^ 2 / ((n + 1) ^ 2 + 4 * n) := by
    have hden := sub_pos.mpr ((gain i).trans_le (G.payoff_le_deviation (hd i)))
    rw [div_eq_div_iff hden.ne' (by positivity), payoff_cartel, payoff_punishment]
    unfold bestOutput
    field_simp
    ring
  unfold collusion
  rw [G.isSubgamePerfect_nashReversion_iff_threshold (boundedPayoff a b c capacity h₀ h₁)
    (punishment_isNashEquilibrium hb hca hcap h₀ h₁) gain hd]
  have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
  simp_rw [ratio]
  exact forall_const N

/-- Two identical firms can sustain the cartel exactly from discount `9 / 17` on. -/
theorem duopoly_iff {a b c δ : ℝ} {capacity : Fin 2 → ℝ}
    (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hb : 0 < b) (hca : c < a)
    (hcap : ∀ i, bestOutput a b c (Fintype.card (Fin 2)) ≤ capacity i) :
    (repeated a b c capacity h₀ h₁).IsSubgamePerfect
      (collusion h₀ h₁ (by decide) hb hca hcap) ↔ 9 / 17 ≤ δ := by
  have h := collusion_iff (N := Fin 2) (by decide) hb hca hcap h₀ h₁
  norm_num at h
  exact h

end

end GameTheoryLib.Examples.CournotCollusion
