module

public import GameTheoryLib.Repeated.StochasticFolk.Punishment

import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Choosing public stopping probabilities

The reward block uses a fixed effective discount. Its normalized weight
therefore vanishes as players grow patient. The minmax block keeps a
small positive weight, so its effective discount approaches one.
-/

namespace GameTheoryLib.StochasticGame

public section

open Set Filter
open scoped Topology

/-- Admissible discounts ordered by patience. -/
abbrev Discount := Ico (0 : ℝ) 1

/-- Discount factors in the half-open interval approach one from below. -/
theorem tendsto_discount : Tendsto (fun d : Discount => d.val) atTop (𝓝 1) := by
  refine le_trans (le_of_eq ?_) (nhdsWithin_le_nhds (s := Iio 1))
  exact map_coe_atTop_of_Ioo_subset (b := (1 : ℝ)) Ico_subset_Iio_self
    (fun _ _ => ⟨0, zero_lt_one, Ioo_subset_Ico_self⟩)

namespace Clock

/-- Continue with probability `b / δ` to implement a prescribed effective discount. -/
@[expose] noncomputable def ofDiscount (δ b : Discount) (hd : 0 < δ.val) (hb : b ≤ δ) :
    Clock δ.val where
  b := b.val
  nonneg := b.2.1
  lt := b.2.2
  r := b.val / δ.val
  prob := ⟨div_nonneg b.2.1 hd.le, (div_le_one hd).mpr hb⟩
  time := mul_div_cancel₀ _ hd.ne'
  k := (1 - δ.val) / (1 - b.val)
  share := ⟨div_nonneg (sub_nonneg.mpr δ.2.2.le) (sub_nonneg.mpr b.2.2.le),
    (div_le_one (sub_pos.mpr b.2.2)).mpr (sub_le_sub_left (show b.val ≤ δ.val from hb) _)⟩
  scale := div_mul_cancel₀ _ (sub_pos.mpr b.2.2).ne'

/-- For sufficiently patient players a block of any fixed positive share
can have effective discount above any preassigned threshold. -/
theorem eventually_fixed_share {k : ℝ} (hk : k ∈ Ioc (0 : ℝ) 1) (a : Discount) :
    ∀ᶠ δ : Discount in atTop, ∃ D : Clock δ.val, D.k = k ∧ a.val ≤ D.b := by
  have ht : Tendsto (fun δ : Discount => 1 - (1 - δ.val) / k) atTop (𝓝 1) := by
    simpa using ((tendsto_discount.const_sub 1).div_const k).const_sub 1
  filter_upwards [ht.eventually (lt_mem_nhds a.2.2),
    tendsto_discount.eventually (lt_mem_nhds zero_lt_one)] with δ ha hd
  let b : Discount := ⟨1 - (1 - δ.val) / k, a.2.1.trans ha.le,
    sub_lt_self _ (div_pos (sub_pos.mpr δ.2.2) hk.1)⟩
  have he : b ≤ δ := by
    change 1 - (1 - δ.val) / k ≤ δ.val
    have hu := (le_div_iff₀ hk.1).mpr
      (mul_le_of_le_one_right (sub_nonneg.mpr δ.2.2.le) hk.2)
    linarith
  refine ⟨ofDiscount δ b hd he, ?_, ha.le⟩
  change (1 - δ.val) / (1 - b.val) = k
  rw [div_eq_iff (sub_pos.mpr b.2.2).ne']
  dsimp only [b]
  rw [sub_sub_cancel, mul_div_cancel₀ _ hk.1.ne']

end Clock

variable {N S : Type*} {A : N → Type*} (G : StochasticGame N S A)

/-- Evaluate a fixed game at a discount in the half-open unit interval. -/
abbrev withDiscount (δ : Discount) : StochasticGame N S A :=
  G.atDiscount δ.val δ.2.1 δ.2.2

/-- The expected value of a fresh punishment after the deviation gain is bounded
by both the worst reward history and the worst history punishing someone else. -/
structure Incentives (δ : Discount) (B D : Clock δ.val) (M : ℝ) (l c h : N → ℝ) : Prop where
  /-- All histories in a reward block. -/
  reward : ∀ i, (1 - δ.val) * M + δ.val * (D.k * l i + (1 - D.k) * c i) ≤
    B.k * (-M) + (1 - B.k) * c i
  /-- All histories in another player's minmax block. -/
  other : ∀ i, (1 - δ.val) * M + δ.val * (D.k * l i + (1 - D.k) * c i) ≤
    D.k * (-M) + (1 - D.k) * h i

/-- The two public clocks can be chosen uniformly over all players.
The reward clock implements the given block discount `b`. The minmax
clock has effective discount above `a`. -/
theorem eventually_clocks [Finite N] (a b : Discount) (M : ℝ) {l c h : N → ℝ}
    (hl : ∀ i, l i < c i) (hh : ∀ i, c i < h i) :
    ∀ᶠ δ : Discount in atTop, ∃ B D : Clock δ.val, B.b = b.val ∧ a.val ≤ D.b ∧
      Incentives δ B D M l c h := by
  have hs : ∀ᶠ k in 𝓝[>] (0 : ℝ), ∀ i, c i < k * (-M) + (1 - k) * h i := by
    refine eventually_all.mpr fun i => ?_
    have ht : Continuous (fun k : ℝ => k * (-M) + (1 - k) * h i) := by fun_prop
    exact (ht.continuousAt.eventually (lt_mem_nhds (by simpa using hh i))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨k, hk, hs⟩ := (Eventually.and (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT zero_lt_one)) hs).exists
  let u := fun i => k * l i + (1 - k) * c i
  have hu (i) : u i < c i := by
    dsimp only [u]
    nlinarith only [mul_pos hk.1 (sub_pos.mpr (hl i))]
  let α (t : ℝ) := (1 - t) / (1 - b.val)
  have he : ∀ᶠ δ : Discount in atTop, ∀ i,
      (1 - δ.val) * M + δ.val * u i < α δ.val * (-M) + (1 - α δ.val) * c i ∧
      (1 - δ.val) * M + δ.val * u i < k * (-M) + (1 - k) * h i := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun d : Discount => (1 - d.val) * M + d.val * u i) atTop (𝓝 (u i)) := by
      simpa using (((tendsto_discount.const_sub 1).mul_const M).add
        (tendsto_discount.mul_const (u i)))
    have hr : Tendsto (fun d : Discount => α d.val * (-M) + (1 - α d.val) * c i) atTop
        (𝓝 (c i)) := by
      have ha := (tendsto_discount.const_sub 1).div_const (1 - b.val)
      simpa [α] using (ha.mul_const (-M)).add ((ha.const_sub 1).mul_const (c i))
    exact (ht.eventually_lt hr (hu i)).and (ht.eventually (gt_mem_nhds ((hu i).trans (hs i))))
  filter_upwards [he, Clock.eventually_fixed_share ⟨hk.1, hk.2.le⟩ a, eventually_ge_atTop b,
    tendsto_discount.eventually (lt_mem_nhds zero_lt_one)] with δ hd hd' hb hp
  obtain ⟨D, hD, ha⟩ := hd'
  refine ⟨Clock.ofDiscount δ b hp hb, D, rfl, ha, ?_, ?_⟩
  · intro i
    rw [hD]
    exact (hd i).1.le
  · intro i
    rw [hD]
    exact (hd i).2.le

end

end GameTheoryLib.StochasticGame
