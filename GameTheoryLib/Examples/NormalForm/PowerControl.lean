module

public import GameTheoryLib.NormalForm.StandardBestResponse
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Energy-efficient power control

Several transmitters share one channel. User `i` chooses a power `p i`, and the receiver sees the
ratio of the received power `h i * p i` to the noise plus the received powers of the others. The
payoff is the rate of successful transmission per unit of power, where `f` maps the ratio to the
success rate.

Assume positive gains, noise power and transmission rates, with `IsPeak f β`. The unconstrained
best response sets the ratio to `β` and defines a standard map. For `K ≥ 1` users an equilibrium
exists if and only if `(K - 1) * β < 1`, and it equalizes the received powers. With positive power
limits, each user takes the smaller of the unconstrained best response and their limit. The
resulting game has exactly one equilibrium.
-/

namespace GameTheoryLib.Examples.PowerControl

@[expose] public section

open Filter Function MathlibExtras Topology
open scoped NNReal

/-- The success rate `f` gives the most successful transmissions per unit of power at the
ratio `β`, and fewer on either side. -/
structure IsPeak (f : ℝ → ℝ) (β : ℝ) : Prop where
  /-- The best ratio is positive. -/
  pos : 0 < β
  /-- Below `β` the efficiency grows. -/
  strictMonoOn : StrictMonoOn (fun x => f x / x) (Set.Icc 0 β)
  /-- Above `β` the efficiency is smaller than at `β`. -/
  lt_of_gt : ∀ x, β < x → f x / x < f β / β

/-- The success rate `exp (-c / x)` is most efficient at the ratio `c`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §7.3.1,
where this rate is one minus an outage probability. -/
theorem isPeak_exp {c : ℝ} (hc : 0 < c) : IsPeak (fun x => Real.exp (-(c / x))) c := by
  -- In terms of `t = c / x`, the efficiency is `t * exp (-t) / c`.
  have key {t u : ℝ} (ht : 1 ≤ t) (htu : t < u) : u * Real.exp (-u) < t * Real.exp (-t) := by
    have h := Real.add_one_lt_exp (sub_pos.mpr htu).ne'
    have h₁ : u ≤ t * (u - t + 1) := by nlinarith
    calc u * Real.exp (-u) ≤ t * (u - t + 1) * Real.exp (-u) := by gcongr
      _ < t * Real.exp (u - t) * Real.exp (-u) := by gcongr
      _ = t * Real.exp (-t) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have hform {x : ℝ} (hx : 0 < x) :
      Real.exp (-(c / x)) / x = c / x * Real.exp (-(c / x)) / c := by field_simp
  refine ⟨hc, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
  · have hy₀ : 0 < y := hx.1.trans_lt hxy
    rcases hx.1.eq_or_lt with rfl | hx₀
    · simp only [div_zero]
      positivity
    · dsimp only
      rw [hform hx₀, hform hy₀]
      refine div_lt_div_of_pos_right ?_ hc
      exact key ((one_le_div hy₀).mpr hy.2) (div_lt_div_of_pos_left hc hx₀ hxy)
  · have hx₀ : 0 < x := hc.trans hx
    have h := Real.add_one_lt_exp (sub_neg.mpr ((div_lt_one hx₀).mpr hx)).ne
    rw [hform hx₀, hform hc, div_self hc.ne', one_mul]
    gcongr
    calc c / x * Real.exp (-(c / x)) < Real.exp (c / x - 1) * Real.exp (-(c / x)) := by
          gcongr
          linarith
      _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

variable {N : Type*} [Fintype N] [DecidableEq N] (h : N → ℝ≥0) (s : ℝ≥0) (R : N → ℝ)
  (f : ℝ → ℝ) {β : ℝ≥0}

/-- Noise plus the received powers of the other users. -/
def interference (p : N → ℝ≥0) (i : N) : ℝ≥0 :=
  s + ∑ j ∈ Finset.univ.erase i, h j * p j

/-- Transmission rate times success rate, per unit of power.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Definition 177. -/
noncomputable def efficiency (p : N → ℝ≥0) (i : N) : ℝ :=
  R i * f (h i * p i / interference h s p i) / p i

/-- The power control game with unbounded powers. -/
noncomputable def game : StrategicGame N ℝ where
  strategy _ := ℝ≥0
  payoff := efficiency h s R f

/-- The power control game in which user `i` has the power limit `P i`. -/
noncomputable def boundedGame (P : N → ℝ≥0) : StrategicGame N ℝ where
  strategy i := Set.Iic (P i)
  payoff p := efficiency h s R f fun i => p i

/-- The power that brings the ratio of user `i` to `β`. -/
noncomputable def bestPower (β : ℝ≥0) (p : N → ℝ≥0) (i : N) : ℝ≥0 :=
  β * interference h s p i / h i

variable {h s R f}

omit [Fintype N] in
private theorem update_coe {P : N → ℝ≥0} (p : ∀ i, Set.Iic (P i)) (i : N) (a : Set.Iic (P i)) :
    (fun j => (update p i a j : ℝ≥0)) = update (fun j => (p j : ℝ≥0)) i a :=
  funext (apply_update (fun j (b : Set.Iic (P j)) => (b : ℝ≥0)) p i a)

/-- The interference does not depend on the own power. -/
theorem interference_update (p : N → ℝ≥0) (i : N) (a : ℝ≥0) :
    interference h s (update p i a) i = interference h s p i := by
  unfold interference
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- **The best-response map is standard.** -/
theorem isStandard_bestPower (hh : ∀ i, 0 < h i) (hs : 0 < s) (hβ : 0 < β) :
    IsStandard (bestPower h s β) where
  monotone p q hpq i := by
    unfold bestPower interference
    gcongr with j
    exact hpq j
  scalable α hα p i := by
    have hsum : interference h s (α • p) i < α * interference h s p i := by
      simp only [interference, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum,
        mul_left_comm (h _)]
      gcongr
      exact lt_mul_of_one_lt_left hs hα
    have := hh i
    calc bestPower h s β (α • p) i < β * (α * interference h s p i) / h i := by
          unfold bestPower
          gcongr
      _ = α * bestPower h s β p i := by rw [bestPower, mul_left_comm, mul_div_assoc]

/-- The payoff of user `i` as a multiple of the efficiency at the attained ratio. -/
private theorem efficiency_update (hh : ∀ i, 0 < h i) (hs : 0 < s) (p : N → ℝ≥0) (i : N)
    (a : ℝ≥0) :
    efficiency h s R f (update p i a) i = R i * (h i / interference h s p i) *
      (f (h i * a / interference h s p i) / (h i * a / interference h s p i)) := by
  have hI : (interference h s p i : ℝ) ≠ 0 := by
    have : 0 < interference h s p i := add_pos_of_pos_of_nonneg hs zero_le
    exact_mod_cast this.ne'
  have hi : (h i : ℝ) ≠ 0 := by exact_mod_cast (hh i).ne'
  rw [efficiency, interference_update, update_self]
  rcases eq_or_ne (a : ℝ) 0 with ha | ha
  · simp [ha]
  · field_simp

/-- The payoff grows strictly up to the best power and is smaller above it. -/
private theorem efficiency_lt (hh : ∀ i, 0 < h i) (hs : 0 < s) (hR : ∀ i, 0 < R i)
    (hf : IsPeak f β) (p : N → ℝ≥0) (i : N) {a b : ℝ≥0}
    (hab : a < b ∧ b ≤ bestPower h s β p i ∨ bestPower h s β p i < a ∧ b = bestPower h s β p i) :
    efficiency h s R f (update p i a) i < efficiency h s R f (update p i b) i := by
  have hI : 0 < interference h s p i := add_pos_of_pos_of_nonneg hs zero_le
  have hi := hh i
  have hI' : (0 : ℝ) < interference h s p i := hI
  have hi' : (0 : ℝ) < h i := hi
  have hRi := hR i
  -- Compare powers through the ratios that they attain.
  have hle (c : ℝ≥0) : c ≤ bestPower h s β p i ↔ (h i * c / interference h s p i : ℝ) ≤ β := by
    rw [bestPower, le_div_iff₀ hi, div_le_iff₀ hI', mul_comm c]
    exact_mod_cast Iff.rfl
  rw [efficiency_update hh hs, efficiency_update hh hs]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  rcases hab with ⟨hab, hb⟩ | ⟨ha, rfl⟩
  · refine hf.strictMonoOn ⟨by positivity, (hle a).mp (hab.le.trans hb)⟩
      ⟨by positivity, (hle b).mp hb⟩ ?_
    have : (a : ℝ) < b := hab
    gcongr
  · have hβ : (h i * bestPower h s β p i / interference h s p i : ℝ) = β := by
      rw [bestPower]
      push_cast
      field_simp
    rw [hβ]
    exact hf.lt_of_gt _ (not_le.mp ((hle a).not.mp ha.not_ge))

/-- The only best response of user `i` brings the ratio to `β`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
equation (7.6). -/
theorem isBestResponse_iff (hh : ∀ i, 0 < h i) (hs : 0 < s) (hR : ∀ i, 0 < R i)
    (hf : IsPeak f β) (p : N → ℝ≥0) (i : N) (a : ℝ≥0) :
    (game h s R f).IsBestResponse p i a ↔ a = bestPower h s β p i := by
  have key {a : ℝ≥0} (ha : a ≠ bestPower h s β p i) :
      efficiency h s R f (update p i a) i <
        efficiency h s R f (update p i (bestPower h s β p i)) i :=
    efficiency_lt hh hs hR hf p i (ha.lt_or_gt.imp (fun h => ⟨h, le_rfl⟩) fun h => ⟨h, rfl⟩)
  refine ⟨fun hbr => ?_, ?_⟩
  · by_contra ha
    exact (key ha).not_ge (hbr _)
  · rintro rfl b
    by_cases hb : b = bestPower h s β p i
    · exact (congrArg (fun c => efficiency h s R f (update p i c) i) hb).le
    · exact (key hb).le

/-- With a power limit, the best response is the smaller of the limit and the unbounded best
response. -/
theorem isBestResponse_boundedGame_iff (hh : ∀ i, 0 < h i) (hs : 0 < s) (hR : ∀ i, 0 < R i)
    (hf : IsPeak f β) {P : N → ℝ≥0} (p : ∀ i, Set.Iic (P i)) (i : N) (a : Set.Iic (P i)) :
    (boundedGame h s R f P).IsBestResponse p i a ↔
      (a : ℝ≥0) = min (bestPower h s β (fun j => p j) i) (P i) := by
  let q : N → ℝ≥0 := fun j => p j
  let m : Set.Iic (P i) := ⟨min (bestPower h s β q i) (P i), min_le_right _ _⟩
  have hpay (b : Set.Iic (P i)) : (boundedGame h s R f P).payoff (update p i b) i =
      efficiency h s R f (update q i b) i :=
    congrArg (fun x => efficiency h s R f x i) (update_coe p i b)
  have key {b : Set.Iic (P i)} (hb : b ≠ m) :
      efficiency h s R f (update q i b) i < efficiency h s R f (update q i m) i := by
    refine efficiency_lt hh hs hR hf q i ?_
    have hb' : (b : ℝ≥0) ≠ min (bestPower h s β q i) (P i) := fun h => hb (Subtype.ext h)
    rcases hb'.lt_or_gt with h | h
    · exact .inl ⟨h, min_le_left _ _⟩
    · have hlt := (min_lt_iff.mp h).resolve_right (not_lt.mpr b.2)
      exact .inr ⟨hlt, min_eq_left (hlt.le.trans b.2)⟩
  refine Iff.trans ⟨fun hbr => ?_, ?_⟩ (Subtype.ext_iff (a1 := a) (a2 := m))
  · by_contra ha
    exact (key ha).not_ge ((hpay m).ge.trans ((hbr m).trans (hpay a).le))
  · rintro rfl b
    refine (hpay b).trans_le (le_trans ?_ (hpay m).ge)
    by_cases hb : b = m
    · rw [hb]
    · exact (key hb).le

/-- **With positive power limits there is exactly one equilibrium**, and best-response play
converges to it from every start. -/
theorem existsUnique_isNashEquilibrium_boundedGame (hh : ∀ i, 0 < h i) (hs : 0 < s)
    (hR : ∀ i, 0 < R i) (hf : IsPeak f β) {P : N → ℝ≥0} (hP : ∀ i, 0 < P i) :
    ∃ p : ∀ i, Set.Iic (P i), (∀ q, (boundedGame h s R f P).IsNashEquilibrium q ↔ q = p) ∧
      ∀ q : N → ℝ≥0, Tendsto (fun n => (fun x i => min (bestPower h s β x i) (P i))^[n] q) atTop
        (𝓝 fun i => (p i : ℝ≥0)) :=
  StrategicGame.existsUnique_isNashEquilibrium_of_isStandard
    (isStandard_bestPower hh hs (by exact_mod_cast hf.pos)) hP
    (isBestResponse_boundedGame_iff hh hs hR hf)

/-- At an equilibrium every received power is `β` times the interference. -/
private theorem isNashEquilibrium_iff_mul (hh : ∀ i, 0 < h i) (hs : 0 < s) (hR : ∀ i, 0 < R i)
    (hf : IsPeak f β) (p : N → ℝ≥0) :
    (game h s R f).IsNashEquilibrium p ↔
      ∀ i, (h i * p i : ℝ) * (1 + β) = β * (s + ∑ j, (h j * p j : ℝ)) := by
  refine StrategicGame.isNashEquilibrium_iff_isBestResponse.trans (forall_congr' fun i =>
    (isBestResponse_iff hh hs hR hf p i (p i)).trans ?_)
  rw [bestPower, eq_div_iff (hh i).ne', interference,
    ← NNReal.coe_inj]
  push_cast
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  constructor <;> intro h <;> linarith

/-- **An equilibrium exists if and only if `(K - 1) * β < 1`**, where `K` is the number of
users. -/
theorem exists_isNashEquilibrium_iff [Nonempty N] (hh : ∀ i, 0 < h i) (hs : 0 < s)
    (hR : ∀ i, 0 < R i) (hf : IsPeak f β) :
    (∃ p, (game h s R f).IsNashEquilibrium p) ↔ ((Fintype.card N : ℝ) - 1) * β < 1 := by
  have hβ : (0 : ℝ) < β := hf.pos
  have hs' : (0 : ℝ) < s := hs
  constructor
  · rintro ⟨(p : N → ℝ≥0), hp⟩
    have hp := (isNashEquilibrium_iff_mul hh hs hR hf p).mp hp
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hp i
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hK : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
    have hQ : (0 : ℝ) ≤ ∑ i, (h i * p i : ℝ) := by positivity
    have hpos : (0 : ℝ) < Fintype.card N * (β * s) := by positivity
    by_contra! hle
    nlinarith
  · intro hlt
    let d : ℝ≥0 := ⟨1 - ((Fintype.card N : ℝ) - 1) * β, by linarith⟩
    have hd : (d : ℝ) = 1 - ((Fintype.card N : ℝ) - 1) * β := rfl
    have hd₀ : (d : ℝ) ≠ 0 := by rw [hd]; linarith
    refine ⟨fun i => β * s / d / h i, (isNashEquilibrium_iff_mul hh hs hR hf _).mpr fun i => ?_⟩
    have hmul (j : N) : (h j * ((β * s / d / h j : ℝ≥0) : ℝ) : ℝ) = β * s / d := by
      have : (h j : ℝ) ≠ 0 := by exact_mod_cast (hh j).ne'
      push_cast
      field_simp
    simp only [hmul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linear_combination div_mul_cancel₀ (β * s : ℝ) hd₀ - β * s / d * hd

/-- **The equilibrium in closed form.** Every user is received with the same power
`β * s / (1 - (K - 1) * β)`.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
equation (7.5). -/
theorem isNashEquilibrium_iff [Nonempty N] (hh : ∀ i, 0 < h i) (hs : 0 < s) (hR : ∀ i, 0 < R i)
    (hf : IsPeak f β) (hlt : ((Fintype.card N : ℝ) - 1) * β < 1) (p : N → ℝ≥0) :
    (game h s R f).IsNashEquilibrium p ↔
      ∀ i, (h i * p i : ℝ) = β * s / (1 - ((Fintype.card N : ℝ) - 1) * β) := by
  have hβ : (0 : ℝ) < β := hf.pos
  have hd : 1 - ((Fintype.card N : ℝ) - 1) * β ≠ 0 := by linarith
  rw [isNashEquilibrium_iff_mul hh hs hR hf]
  constructor
  · intro hp i
    have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hp i
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hi := hp i
    rw [eq_div_iff hd]
    refine mul_right_cancel₀ (b := 1 + (β : ℝ)) (by positivity) ?_
    linear_combination (1 - ((Fintype.card N : ℝ) - 1) * β) * hi + β * hsum
  · intro hp i
    simp only [hp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linear_combination div_mul_cancel₀ (β * s : ℝ) hd

/-- Best-response play converges to the equilibrium from every start. -/
theorem tendsto_iterate_bestPower (hh : ∀ i, 0 < h i) (hs : 0 < s) (hR : ∀ i, 0 < R i)
    (hf : IsPeak f β) {p : N → ℝ≥0} (hp : (game h s R f).IsNashEquilibrium p) (q : N → ℝ≥0) :
    Tendsto (fun n => (bestPower h s β)^[n] q) atTop (𝓝 p) :=
  StrategicGame.tendsto_iterate_of_isStandard
    (isStandard_bestPower hh hs (by exact_mod_cast hf.pos)) (isBestResponse_iff hh hs hR hf) hp q

/-- Two users with unit gains and unit noise have the best ratio `1 / 2`, so both powers are `1` at
the unbounded equilibrium. If the first user is limited to `1 / 2` and the second one to `2`, then
the second user lowers its power to `3 / 4`. So cutting off the unbounded equilibrium at the limits
does not give the equilibrium of the bounded game.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §7.3.2,
which proposes that cutoff after equation (7.5). -/
theorem isNashEquilibrium_limited_iff {f : ℝ → ℝ} (hf : IsPeak f (1 / 2 : ℝ≥0))
    (p : ∀ i : Bool, Set.Iic (cond i 2 (1 / 2) : ℝ≥0)) :
    (boundedGame (fun _ => 1) 1 (fun _ => 1) f fun i => cond i 2 (1 / 2)).IsNashEquilibrium p ↔
      (p false : ℝ≥0) = 1 / 2 ∧ (p true : ℝ≥0) = 3 / 4 := by
  have hbr (i : Bool) := isBestResponse_boundedGame_iff (h := fun _ : Bool => 1) (s := 1)
    (R := fun _ => 1) (fun _ => one_pos) one_pos (fun _ => one_pos) hf p i (p i)
  have hf₀ : Finset.univ.erase false = {true} := by decide
  have ht₀ : Finset.univ.erase true = {false} := by decide
  have h₀ := hbr false
  have h₁ := hbr true
  simp only [bestPower, interference, hf₀, ht₀, Finset.sum_singleton, one_mul, div_one,
    Bool.cond_true, Bool.cond_false] at h₀ h₁
  have hmin : min (1 / 2 * (1 + (p true : ℝ≥0))) (1 / 2) = 1 / 2 :=
    min_eq_right (le_mul_of_one_le_right zero_le le_self_add)
  rw [hmin] at h₀
  refine StrategicGame.isNashEquilibrium_iff_isBestResponse.trans
    (Bool.forall_bool.trans ((and_congr h₀ h₁).trans ?_))
  refine and_congr_right fun h => ?_
  have h₂ : min (1 / 2 * (1 + (p false : ℝ≥0))) 2 = 3 / 4 := by
    have h₃ : (1 / 2 * (1 + 1 / 2) : ℝ≥0) = 3 / 4 := by
      rw [← NNReal.coe_inj]
      norm_num
    rw [h, h₃, min_eq_left]
    rw [← NNReal.coe_le_coe]
    norm_num
  rw [h₂]

end

end GameTheoryLib.Examples.PowerControl
