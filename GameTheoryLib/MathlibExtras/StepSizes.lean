module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence from step sizes

A real sequence moves by at most a multiple of the step size in each round. If the total
step size spent above every positive level is finite while the step sizes themselves are
not summable, the sequence is eventually below every positive level. The steps
`1 / (n + 1) ^ p` with `1 / 2 < p ≤ 1` are square summable but not summable.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter Finset Topology

variable {γ d : ℕ → ℝ} {L : ℝ}

/-- If a sequence moves by at most `L * γ n` upward per round and spends finite total step
size above each positive level, then it is eventually below each positive level. -/
theorem eventually_lt_of_summable_indicator (hγ : ∀ n, 0 ≤ γ n) (hγ₀ : Tendsto γ atTop (𝓝 0))
    (hdiv : ¬ Summable γ) (hd : ∀ n, d (n + 1) ≤ d n + L * γ n)
    (hs : ∀ δ > (0 : ℝ), Summable ({n | δ ≤ d n}.indicator γ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, d n < ε := by
  classical
  let M := max L 1
  have hM : 0 < M := lt_max_of_lt_right one_pos
  have hd' (n : ℕ) : d (n + 1) ≤ d n + M * γ n :=
    (hd n).trans (by gcongr; exacts [hγ n, le_max_left L 1])
  let u := {n | ε / 4 ≤ d n}.indicator γ
  have hu (n : ℕ) : 0 ≤ u n := Set.indicator_nonneg (fun n _ => hγ n) n
  have hsu : Summable u := hs (ε / 4) (by linarith)
  obtain ⟨a, ha⟩ := eventually_atTop.mp
    ((hγ₀.eventually_lt_const (show 0 < ε / (4 * M) by positivity)).and
      ((tendsto_sum_nat_add u).eventually_lt_const (show 0 < ε / (4 * M) by positivity)))
  obtain ⟨b, hab, hb⟩ : ∃ b ≥ a, d b < ε / 4 := by
    by_contra! hcon
    refine hdiv ((summable_nat_add_iff a).mp (((summable_nat_add_iff a).mpr hsu).congr fun n => ?_))
    exact Set.indicator_of_mem (hcon (n + a) (Nat.le_add_left a n)) γ
  have hbound (n : ℕ) : d (b + n) ≤ ε / 4 + ε / 4 + M * ∑ k ∈ range n, u (k + b) := by
    induction n with
    | zero => simpa using (hb.le.trans (by linarith))
    | succ n ih =>
      have hstep := hd' (b + n)
      rw [sum_range_succ, mul_add, ← Nat.add_assoc]
      by_cases hn : ε / 4 ≤ d (b + n)
      · have : u (n + b) = γ (b + n) := by
          rw [Nat.add_comm n b]
          exact Set.indicator_of_mem hn γ
        rw [this]
        linarith only [ih, hstep]
      · have h₁ := (ha (b + n) (by omega)).1
        rw [lt_div_iff₀ (by positivity)] at h₁
        have h₂ : 0 ≤ M * ∑ k ∈ range n, u (k + b) :=
          mul_nonneg hM.le (sum_nonneg fun k _ => hu _)
        have h₃ := mul_nonneg hM.le (hu (n + b))
        linarith only [not_le.mp hn, hstep, h₁, h₂, h₃]
  refine eventually_atTop.mpr ⟨b, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h₁ := ((summable_nat_add_iff b).mpr hsu).sum_le_tsum (range n) fun k _ => hu _
  have h₂ := (ha b hab).2
  rw [lt_div_iff₀ (by positivity)] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ hM.le
  linarith only [hbound n, h₂, h₃, hε]

/-- A nonnegative sequence that moves by at most `L * γ n` per round and is summable
against non-summable vanishing step sizes tends to zero. -/
theorem tendsto_zero_of_summable_mul (hγ : ∀ n, 0 ≤ γ n) (hγ₀ : Tendsto γ atTop (𝓝 0))
    (hdiv : ¬ Summable γ) (hd₀ : ∀ n, 0 ≤ d n) (hd : ∀ n, d (n + 1) ≤ d n + L * γ n)
    (hs : Summable fun n => γ n * d n) : Tendsto d atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le (hd₀ n),
    fun ε hε => eventually_lt_of_summable_indicator hγ hγ₀ hdiv hd (fun δ hδ => ?_) hε⟩
  refine (hs.mul_left δ⁻¹).of_nonneg_of_le (Set.indicator_nonneg fun n _ => hγ n) fun n => ?_
  by_cases hn : δ ≤ d n
  · rw [Set.indicator_of_mem (show n ∈ {n | δ ≤ d n} from hn), inv_mul_eq_div, le_div_iff₀ hδ]
    exact mul_le_mul_of_nonneg_left hn (hγ n)
  · rw [Set.indicator_of_notMem (show n ∉ {n | δ ≤ d n} from hn)]
    exact mul_nonneg (inv_nonneg.mpr hδ.le) (mul_nonneg (hγ n) (hd₀ n))

/-- The steps `1 / (n + 1) ^ p` have infinite sum for `p ≤ 1`. -/
theorem not_summable_one_div_add_one_rpow {p : ℝ} (hp : p ≤ 1) :
    ¬ Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ p := by
  intro h
  refine hp.not_gt (Real.summable_one_div_nat_rpow.mp ((summable_nat_add_iff 1).mp ?_))
  simpa only [Nat.cast_add, Nat.cast_one] using h

/-- The squares of the steps `1 / (n + 1) ^ p` have finite sum for `p > 1 / 2`. -/
theorem summable_one_div_add_one_rpow_sq {p : ℝ} (hp : 1 / 2 < p) :
    Summable fun n : ℕ => (1 / ((n : ℝ) + 1) ^ p) ^ 2 := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (show 1 < p * (2 : ℕ) by push_cast; linarith))
  refine h.congr fun n => ?_
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_mul_natCast (by positivity), div_pow, one_pow]

end

end GameTheoryLib.MathlibExtras
