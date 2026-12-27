module

public import GameTheoryLib.MathlibExtras.Mixture
public import GameTheoryLib.Population.Defs

import GameTheoryLib.MathlibExtras.SimplexTopology
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Evolutionary stability

A population state is evolutionarily stable if it does better than every nearby state in that nearby
state. Equivalently, every group of mutants that is small enough does worse than the rest of the
population. If payoffs are Lipschitz, then this is also equivalent to a condition on equilibria: the
state is a Nash equilibrium, and it beats every nearby alternative best reply. For random matching,
this is the definition of Maynard Smith and Price.
-/

namespace GameTheoryLib.PopulationGame

public section

open Convexity Filter MathlibExtras Set
open scoped Topology

variable {A : Type*} (G : PopulationGame A) (x : MixedStrategy A)

/-- In every other nearby state, `x` earns more than the average payoff.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), equation
(13.34). -/
@[expose] def IsEvolutionarilyStable : Prop :=
  ∀ᶠ y in 𝓝[≠] x, G.groupPayoff y y < G.groupPayoff x y

/-- In every other state, `x` earns more than the average payoff.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.7.4. -/
@[expose] def IsGloballyEvolutionarilyStable : Prop :=
  ∀ y, y ≠ x → G.groupPayoff y y < G.groupPayoff x y

/-- A group of mutants `y` enters the population. If their share is smaller than a bound that does
not depend on `y`, then they earn less than the others.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), equation
(13.35). -/
@[expose] def HasInvasionBarrier : Prop :=
  ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ y, y ≠ x → ∀ ε ∈ Ioo 0 ε₀,
    G.groupPayoff y (mix x y ε) < G.groupPayoff x (mix x y ε)

/-- A group of mutants `y` enters the population. If their share is small enough, then they earn
less than the others. The bound can depend on `y`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 5.63, for random
matching. -/
@[expose] def ResistsMutants : Prop :=
  ∀ y, y ≠ x → ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo 0 ε₀,
    G.groupPayoff y (mix x y ε) < G.groupPayoff x (mix x y ε)

variable {G x} {y : MixedStrategy A}

/-- A barrier that works for all mutants works for each of them. -/
theorem HasInvasionBarrier.resistsMutants (h : G.HasInvasionBarrier x) : G.ResistsMutants x :=
  fun y hy => h.imp fun _ hε => ⟨hε.1, hε.2 y hy⟩

/-- A mixture with a positive weight on `y` earns less than `x` if and only if `y` does. -/
theorem groupPayoff_mix_lt_iff {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (z : MixedStrategy A) :
    G.groupPayoff (mix x y ε) z < G.groupPayoff x z ↔ G.groupPayoff y z < G.groupPayoff x z := by
  rw [groupPayoff, iConvexComb_mix x y (Ioc_subset_Icc_self hε)]
  change (1 - ε) * G.groupPayoff x z + ε * G.groupPayoff y z < _ ↔ _
  constructor <;> intro h <;> nlinarith [hε.1]

section Finite

variable [Finite A]

/-- An evolutionarily stable state has an invasion barrier, and conversely. Payoffs need not be
continuous.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.8, (i) if and only if (ii). -/
theorem isEvolutionarilyStable_iff_hasInvasionBarrier :
    G.IsEvolutionarilyStable x ↔ G.HasInvasionBarrier x := by
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff]
  constructor
  · intro h
    obtain ⟨δ, hδ, h⟩ := (nhds_basis_weights x).eventually_iff.mp h
    refine ⟨min δ 1, ⟨lt_min hδ one_pos, min_le_right _ _⟩, fun y hy ε hε => ?_⟩
    have hε₁ : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, (hε.2.trans_le (min_le_right _ _)).le⟩
    have hd (a : A) : (mix x y ε).weights a - x.weights a = ε * (y.weights a - x.weights a) := by
      rw [weights_mix x y (Ioc_subset_Icc_self hε₁)]
      ring
    refine (groupPayoff_mix_lt_iff hε₁ _).mp (h (fun a => ?_) fun heq => hy ?_)
    · have h₁ : |y.weights a - x.weights a| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [x.weights_nonneg a, y.weights_nonneg a,
          x.weights_apply_le_one a, y.weights_apply_le_one a]
      rw [hd, abs_mul, abs_of_pos hε.1]
      calc ε * |y.weights a - x.weights a| ≤ ε * 1 := mul_le_mul_of_nonneg_left h₁ hε.1.le
        _ < δ := by linarith [hε.2.trans_le (min_le_left δ 1)]
    · refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
      have := hd a
      rw [heq, sub_self, zero_eq_mul] at this
      linarith [this.resolve_left hε.1.ne']
  · rintro ⟨ε₀, hε₀, h⟩
    let := Fintype.ofFinite A
    -- A state `y` near `x` is a mixture of `x` with the fixed weight `ε` on some mutants `z`.
    let ε := ε₀ / 2
    have hε : ε ∈ Ioo 0 ε₀ := ⟨half_pos hε₀.1, half_lt_self hε₀.1⟩
    have hε₁ : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.le.trans hε₀.2⟩
    obtain ⟨δ, hδ, hx⟩ : ∃ δ > (0 : ℝ), ∀ a ∈ x.weights.support, δ ≤ ε * x.weights a := by
      obtain ⟨a₀, ha₀, hmin⟩ := x.weights.support.exists_min_image x.weights
        x.support_weights_nonempty
      have hpos : 0 < x.weights a₀ :=
        (x.weights_nonneg a₀).lt_of_ne (Finsupp.mem_support_iff.mp ha₀).symm
      exact ⟨ε * x.weights a₀, mul_pos hε.1 hpos,
        fun a ha => mul_le_mul_of_nonneg_left (hmin a ha) hε.1.le⟩
    refine (nhds_basis_weights x).eventually_iff.mpr ⟨δ, hδ, fun y hy hyx => ?_⟩
    let w (a : A) : ℝ := x.weights a + (y.weights a - x.weights a) / ε
    have hw (a : A) : 0 ≤ w a := by
      by_cases ha : a ∈ x.weights.support
      · have h₁ := (abs_lt.mp ((hy a).trans_le (hx a ha))).1
        have h₂ : -x.weights a ≤ (y.weights a - x.weights a) / ε := by
          rw [le_div_iff₀ hε.1]
          linarith
        simp only [w]
        linarith
      · simp only [w, Finsupp.notMem_support_iff.mp ha, zero_add, sub_zero]
        exact div_nonneg (y.weights_nonneg a) hε.1.le
    have hw₁ : ∑ a, w a = 1 := by
      simp only [w, Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib,
        StdSimplex.total_of_fintype, sub_self, zero_div, add_zero]
    let z : MixedStrategy A :=
      { weights := Finsupp.equivFunOnFinite.symm w
        nonneg := fun a => hw a
        total := by simpa [Finsupp.sum_fintype] using hw₁ }
    have hz : mix x z ε = y := by
      refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
      rw [weights_mix x z (Ioc_subset_Icc_self hε₁)]
      change (1 - ε) * x.weights a + ε * w a = _
      simp only [w]
      field_simp [hε.1.ne']
      ring
    have hzx : z ≠ x := by
      rintro hzx
      refine hyx (hz.symm.trans ?_)
      refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
      rw [weights_mix x z (Ioc_subset_Icc_self hε₁), hzx]
      ring
    have h₁ := (groupPayoff_mix_lt_iff hε₁ (mix x z ε)).mpr (h z hzx ε hε)
    rwa [hz] at h₁

end Finite

section Lipschitz

variable [Fintype A] {K : ℝ}

/-- The payoff of a group that replaces the actions outside `s` by the mixture `x`. -/
private theorem groupPayoff_replace (G : PopulationGame A) (s : Set A) [DecidablePred (· ∈ s)]
    (x y z : MixedStrategy A) :
    G.groupPayoff (y.iConvexComb fun a => if a ∈ s then StdSimplex.single a else x) z =
      ∑ a, y.weights a * if a ∈ s then G.payoff z a else G.groupPayoff x z := by
  rw [groupPayoff, ← iConvexComb_assoc, iConvexComb_eq_univ_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp [groupPayoff]

private theorem abs_groupPayoff_sub_le (hK : G.IsLipschitz K) (z x y : MixedStrategy A) :
    |G.groupPayoff z x - G.groupPayoff z y| ≤ K * l1Dist x y := by
  rw [groupPayoff, groupPayoff, ← iConvexComb_sub, abs_le]
  constructor
  · rw [← iConvexComb_const z (-(K * _))]
    exact iConvexComb_mono fun a _ => (abs_le.mp (hK x y a)).1
  · rw [← iConvexComb_const z (K * _)]
    exact iConvexComb_mono fun a _ => (abs_le.mp (hK x y a)).2

/-- Let payoffs be Lipschitz. If `x` is a Nash equilibrium that beats every nearby alternative best
reply `y` in the state `y`, then `x` is evolutionarily stable.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.8, (iii) implies (i). There, payoffs are only assumed to be continuous, which is not enough: see
`GameTheoryLib/Examples/Population/RootPayoffs.lean`. -/
theorem IsLipschitz.isEvolutionarilyStable (hK : G.IsLipschitz K) (hx : G.IsNashEquilibrium x)
    (h : ∀ᶠ y in 𝓝[≠] x, G.groupPayoff y x = G.groupPayoff x x →
      G.groupPayoff y y < G.groupPayoff x y) :
    G.IsEvolutionarilyStable x := by
  classical
  -- The constant can be taken nonnegative.
  wlog hK₀ : 0 ≤ K generalizing K
  · refine this (K := 0) (fun y z a => ?_) le_rfl
    exact (hK y z a).trans (mul_le_mul_of_nonneg_right (not_le.mp hK₀).le (l1Dist_nonneg y z))
  let D (y z : MixedStrategy A) : ℝ := l1Dist y z
  have hD (y z : MixedStrategy A) (a : A) : |y.weights a - z.weights a| ≤ D y z :=
    Finset.single_le_sum (f := fun a => |y.weights a - z.weights a|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  have hD₀ (y z : MixedStrategy A) : 0 ≤ D y z := l1Dist_nonneg y z
  -- The best replies to `x`, and the loss of the other actions.
  let B : Set A := {a | G.payoff x a = G.groupPayoff x x}
  have hxB {a : A} (ha : a ∉ B) : x.weights a = 0 := by
    by_contra hne
    exact ha (hx.payoff_eq (Finsupp.mem_support_iff.mpr hne))
  obtain ⟨c, hc, hcB⟩ : ∃ c > (0 : ℝ), ∀ a ∉ B, G.payoff x a ≤ G.groupPayoff x x - c := by
    have hlt (a : A) (ha : a ∉ B) : 0 < G.groupPayoff x x - G.payoff x a :=
      sub_pos.mpr ((isNashEquilibrium_iff_forall_payoff_le.mp hx a).lt_of_ne ha)
    by_cases hne : (Finset.univ.filter (· ∉ B)).Nonempty
    · obtain ⟨a₀, ha₀, hmin⟩ := (Finset.univ.filter (· ∉ B)).exists_min_image
        (fun a => G.groupPayoff x x - G.payoff x a) hne
      refine ⟨_, hlt a₀ (Finset.mem_filter.mp ha₀).2, fun a ha => ?_⟩
      linarith [hmin a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)]
    · refine ⟨1, one_pos, fun a ha => ?_⟩
      exact absurd ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩ hne
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨δ₀, hδ₀, h⟩ := (nhds_basis_weights x).eventually_iff.mp h
  have hnear {y : MixedStrategy A} (hy : D y x < δ₀) (hyx : y ≠ x)
      (hyB : G.groupPayoff y x = G.groupPayoff x x) :
      G.groupPayoff y y < G.groupPayoff x y :=
    h (fun a => (hD y x a).trans_lt hy) hyx hyB
  let δ : ℝ := min (δ₀ / 3) (c / (24 * (K + 1)))
  have hδ : 0 < δ := by positivity
  have hcont : Continuous fun y => D y x := continuous_l1Dist.comp (Continuous.prodMk_left x)
  have hev : ∀ᶠ y in 𝓝 x, D y x < δ :=
    hcont.continuousAt.eventually_lt continuousAt_const (by simpa [D, l1Dist] using hδ)
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff]
  filter_upwards [hev] with y hy hyx
  -- Replace the actions of `y` that are not best replies by `x`.
  let b : MixedStrategy A := y.iConvexComb fun a => if a ∈ B then StdSimplex.single a else x
  let l : ℝ := ∑ a, if a ∈ B then 0 else y.weights a
  have hl₀ : 0 ≤ l := Finset.sum_nonneg fun a _ => by
    split_ifs
    exacts [le_rfl, y.weights_nonneg a]
  have hl : l ≤ D y x := Finset.sum_le_sum fun a _ => by
    split_ifs with ha
    · exact abs_nonneg _
    · rw [hxB ha, sub_zero, abs_of_nonneg (y.weights_nonneg a)]
  have hb (a : A) : b.weights a = (if a ∈ B then y.weights a else 0) + l * x.weights a := by
    have h₁ : (if a ∈ B then y.weights a else 0) =
        ∑ i, if i = a then if i ∈ B then y.weights i else 0 else 0 := by simp
    rw [weights_iConvexComb_apply, iConvexComb_eq_univ_sum, Finset.sum_mul, h₁,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ B
    · simp [hi, Finsupp.single_apply]
    · simp [hi]
  have hby : D b y ≤ 2 * l := by
    have h₁ (a : A) : |b.weights a - y.weights a| ≤
        l * x.weights a + if a ∈ B then 0 else y.weights a := by
      have h₂ := mul_nonneg hl₀ (x.weights_nonneg a)
      rw [hb]
      split_ifs with ha
      · rw [add_sub_cancel_left, abs_of_nonneg h₂, add_zero]
      · rw [hxB ha, mul_zero, zero_add, zero_add, zero_sub, abs_neg,
          abs_of_nonneg (y.weights_nonneg a)]
    refine (Finset.sum_le_sum fun a _ => h₁ a).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, StdSimplex.total_of_fintype]
    ring
  have hbx : D b x ≤ 3 * D y x := by
    have h₁ : D b x ≤ D b y + D y x := by
      simp only [D, l1Dist, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => abs_sub_le _ _ _
    linarith
  have hδ₁ : D y x < δ₀ / 3 := hy.trans_le (min_le_left _ _)
  have hδ₂ : 24 * (K + 1) * D y x < c := by
    have := hy.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity), mul_comm] at this
  -- The group `b` consists of best replies to `x`, so it does not beat `x`.
  have hbB : G.groupPayoff b x = G.groupPayoff x x := by
    have h₁ : ∑ a, y.weights a * G.groupPayoff x x = G.groupPayoff x x := by
      rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
    rw [groupPayoff_replace]
    refine (Finset.sum_congr rfl fun a _ => congrArg _ ?_).trans h₁
    split_ifs with ha
    exacts [ha, rfl]
  have hbb : G.groupPayoff b b ≤ G.groupPayoff x b := by
    by_cases hbx' : b = x
    · rw [hbx']
    · exact (hnear (by linarith) hbx' hbB).le
  have hsum : G.groupPayoff b y - G.groupPayoff x y ≤ 6 * K * D y x * l := by
    have h₁ : G.groupPayoff b y - G.groupPayoff x y - (G.groupPayoff b b - G.groupPayoff x b) =
        ∑ a, (b.weights a - x.weights a) * (G.payoff y a - G.payoff b a) := by
      simp only [groupPayoff_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have h₂ : ∑ a, (b.weights a - x.weights a) * (G.payoff y a - G.payoff b a) ≤
        D b x * (K * D b y) := by
      simp only [D, l1Dist, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ => (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm (G.payoff y a)]
      exact mul_le_mul_of_nonneg_left (hK b y a) (abs_nonneg _)
    have h₃ : D b x * (K * D b y) ≤ 3 * D y x * (K * (2 * l)) :=
      mul_le_mul hbx (mul_le_mul_of_nonneg_left hby hK₀) (mul_nonneg hK₀ (hD₀ _ _))
        (mul_nonneg (by norm_num) (hD₀ _ _))
    linarith
  have hrest : G.groupPayoff y y - G.groupPayoff b y ≤ -(c / 2) * l := by
    rw [groupPayoff_replace, groupPayoff_eq_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs with ha
    · simp
    · have h₁ := (abs_le.mp (hK y x a)).2
      have h₂ := (abs_le.mp (abs_groupPayoff_sub_le hK x y x)).1
      have h₃ : K * D y x ≤ c / 24 := by nlinarith [hD₀ y x]
      have h₄ : G.payoff y a - G.groupPayoff x y ≤ -(c / 2) := by
        have := hcB a ha
        simp only [D] at h₃
        linarith
      rw [← mul_sub, mul_comm]
      exact mul_le_mul_of_nonneg_right h₄ (y.weights_nonneg a)
  rcases hl₀.eq_or_lt with hl' | hl'
  · -- All actions of `y` are best replies to `x`.
    have hyb : b = y := eq_of_l1Dist_eq_zero
      (le_antisymm (hby.trans_eq (by rw [← hl', mul_zero])) (hD₀ b y))
    exact hnear (by linarith [hD₀ y x]) hyx (hyb ▸ hbB)
  · have h₁ : 6 * K * D y x * l ≤ c / 4 * l := by
      refine mul_le_mul_of_nonneg_right ?_ hl₀
      nlinarith [hD₀ y x]
    have h₂ : 0 < c / 4 * l := by positivity
    linarith

end Lipschitz

/-! ## Consequences for equilibria -/

section Equilibrium

variable [Finite A]

/-- If no small group of mutants does better than the others, then the state is a Nash
equilibrium. -/
private theorem isNashEquilibrium_of_mix (hG : ∀ a, Continuous fun x => G.payoff x a)
    (h : ∀ y, y ≠ x → ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo 0 ε₀,
      G.groupPayoff y (mix x y ε) ≤ G.groupPayoff x (mix x y ε)) : G.IsNashEquilibrium x := by
  intro y
  by_cases hy : y = x
  · rw [hy]
  · obtain ⟨ε₀, hε₀, h⟩ := h y hy
    have hlim (z : MixedStrategy A) : Tendsto (fun ε => G.groupPayoff z (mix x y ε)) (𝓝[>] 0)
        (𝓝 (G.groupPayoff z x)) :=
      (((continuous_groupPayoff hG).comp (Continuous.prodMk_right z)).tendsto x).comp
        (tendsto_mix x y)
    refine le_of_tendsto_of_tendsto (hlim y) (hlim x) ?_
    filter_upwards [Ioo_mem_nhdsGT hε₀.1] with ε hε
    exact h ε hε

/-- If payoffs are continuous, a state that resists all mutants is a Nash equilibrium.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 5.64, for random matching. -/
theorem ResistsMutants.isNashEquilibrium (h : G.ResistsMutants x)
    (hG : ∀ a, Continuous fun x => G.payoff x a) : G.IsNashEquilibrium x :=
  isNashEquilibrium_of_mix hG fun y hy => (h y hy).imp fun _ hε =>
    ⟨hε.1, fun ε hε' => (hε.2 ε hε').le⟩

/-- If payoffs are continuous, an evolutionarily stable state is a Nash equilibrium. -/
theorem IsEvolutionarilyStable.isNashEquilibrium (h : G.IsEvolutionarilyStable x)
    (hG : ∀ a, Continuous fun x => G.payoff x a) : G.IsNashEquilibrium x :=
  (isEvolutionarilyStable_iff_hasInvasionBarrier.mp h).resistsMutants.isNashEquilibrium hG

/-- Let payoffs be continuous. If a state earns at least the average payoff in every state, then it
is a Nash equilibrium.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Proposition
13.3. -/
theorem isNashEquilibrium_of_forall_le (hG : ∀ a, Continuous fun x => G.payoff x a)
    (hx : ∀ y, G.groupPayoff y y ≤ G.groupPayoff x y) : G.IsNashEquilibrium x := by
  refine isNashEquilibrium_of_mix hG fun y _ => ⟨1, ⟨one_pos, le_rfl⟩, fun ε hε => ?_⟩
  by_contra hlt
  have h₁ := hx (mix x y ε)
  rw [groupPayoff, iConvexComb_mix x y (Ioo_subset_Icc_self hε)] at h₁
  change (1 - ε) * G.groupPayoff x _ + ε * G.groupPayoff y _ ≤ _ at h₁
  nlinarith [hε.1, not_le.mp hlt]

/-- In a contractive game with continuous payoffs, a state is a Nash equilibrium if and only if it
earns at least the average payoff in every state.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.9. -/
theorem IsContractive.isNashEquilibrium_iff (h : G.IsContractive)
    (hG : ∀ a, Continuous fun x => G.payoff x a) :
    G.IsNashEquilibrium x ↔ ∀ y, G.groupPayoff y y ≤ G.groupPayoff x y :=
  ⟨fun hx y => by linarith [h x y, hx y], isNashEquilibrium_of_forall_le hG⟩

end Equilibrium

/-- A globally evolutionarily stable state is evolutionarily stable. -/
theorem IsGloballyEvolutionarilyStable.isEvolutionarilyStable
    (h : G.IsGloballyEvolutionarilyStable x) : G.IsEvolutionarilyStable x :=
  eventually_nhdsWithin_of_forall fun y hy => h y hy

/-- There is no other Nash equilibrium than a globally evolutionarily stable state. -/
theorem IsGloballyEvolutionarilyStable.eq_of_isNashEquilibrium
    (h : G.IsGloballyEvolutionarilyStable x) (hy : G.IsNashEquilibrium y) : y = x := by
  by_contra hne
  exact absurd (hy x) (not_le.mpr (h y hne))

/-- Let payoffs be continuous, and suppose that `a` is the only best reply if everybody uses `a`.
Then this state is evolutionarily stable.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Corollary 5.66, for random
matching. -/
theorem isEvolutionarilyStable_single [Finite A] (hG : ∀ a, Continuous fun x => G.payoff x a)
    {a : A} (h : ∀ b, b ≠ a → G.payoff (.single a) b < G.payoff (.single a) a) :
    G.IsEvolutionarilyStable (.single a) := by
  let := Fintype.ofFinite A
  rw [IsEvolutionarilyStable, eventually_nhdsWithin_iff]
  -- Close to the state, `a` is still the only best reply.
  have hev : ∀ᶠ y in 𝓝 (.single a : MixedStrategy A),
      ∀ b, b ≠ a → G.payoff y b < G.payoff y a := by
    refine eventually_all.mpr fun b => ?_
    by_cases hb : b = a
    · exact Eventually.of_forall fun _ hb' => absurd hb hb'
    · exact ((hG b).continuousAt.eventually_lt (hG a).continuousAt (h b hb)).mono
        fun _ hy _ => hy
  filter_upwards [hev] with y hy hya
  have hle (b : A) : G.payoff y b ≤ G.payoff y a := by
    by_cases hb : b = a
    · rw [hb]
    · exact (hy b hb).le
  obtain ⟨b, hb, hyb⟩ : ∃ b, b ≠ a ∧ 0 < y.weights b := by
    by_contra! hzero
    refine hya (StdSimplex.support_weights_eq_singleton.mp ?_)
    refine Finset.Subset.antisymm (fun b hb => ?_) (Finset.singleton_subset_iff.mpr ?_)
    · by_contra hba
      exact Finsupp.mem_support_iff.mp hb
        (le_antisymm (hzero b (by simpa using hba)) (y.weights_nonneg b))
    · obtain ⟨b, hb⟩ := y.support_weights_nonempty
      by_cases hba : b = a
      · exact hba ▸ hb
      · exact absurd (le_antisymm (hzero b hba) (y.weights_nonneg b))
          (Finsupp.mem_support_iff.mp hb)
  rw [groupPayoff_single, groupPayoff_eq_sum, ← one_mul (G.payoff y a),
    ← StdSimplex.total_of_fintype y, Finset.sum_mul]
  exact Finset.sum_lt_sum (fun c _ => mul_le_mul_of_nonneg_left (hle c) (y.weights_nonneg c))
    ⟨b, Finset.mem_univ b, mul_lt_mul_of_pos_left (hy b hb) hyb⟩

/-- In a strictly contractive game, a Nash equilibrium is globally evolutionarily stable.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Section
13.7.4. -/
theorem IsStrictlyContractive.isGloballyEvolutionarilyStable (h : G.IsStrictlyContractive)
    (hx : G.IsNashEquilibrium x) : G.IsGloballyEvolutionarilyStable x := fun y hy => by
  linarith [h x y (Ne.symm hy), hx y]

/-! ## Random matching -/

section Matching

variable {u : A → A → ℝ}

/-- Payoffs of random matching are affine along a mixture of states. -/
theorem groupPayoff_matching_mix (z : MixedStrategy A) {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) :
    (matching u).groupPayoff z (mix x y ε) =
      (1 - ε) * (matching u).groupPayoff z x + ε * (matching u).groupPayoff z y := by
  have h (a : A) : (matching u).payoff (mix x y ε) a =
      (1 - ε) * (matching u).payoff x a + ε * (matching u).payoff y a :=
    iConvexComb_mix x y hε (u a)
  simp only [groupPayoff, iConvexComb_eq_sum, Finsupp.sum, h, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- In random matching, a state resists all mutants if and only if it is a Nash equilibrium that
beats every alternative best reply `y` in the state `y`. The number of actions can be infinite.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorems 5.64 and 5.65. -/
theorem resistsMutants_matching_iff : (matching u).ResistsMutants x ↔
    (matching u).IsNashEquilibrium x ∧ ∀ y, y ≠ x →
      (matching u).groupPayoff y x = (matching u).groupPayoff x x →
        (matching u).groupPayoff y y < (matching u).groupPayoff x y := by
  constructor
  · intro h
    have key (y) (hy : y ≠ x) : ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo 0 ε₀,
        (1 - ε) * ((matching u).groupPayoff y x - (matching u).groupPayoff x x) +
          ε * ((matching u).groupPayoff y y - (matching u).groupPayoff x y) < 0 := by
      obtain ⟨ε₀, hε₀, h⟩ := h y hy
      refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
      have h₁ := h ε hε
      rw [groupPayoff_matching_mix y ⟨hε.1.le, hε.2.le.trans hε₀.2⟩,
        groupPayoff_matching_mix x ⟨hε.1.le, hε.2.le.trans hε₀.2⟩] at h₁
      linarith
    refine ⟨fun y => ?_, fun y hy heq => ?_⟩
    · by_cases hy : y = x
      · rw [hy]
      · obtain ⟨ε₀, hε₀, h⟩ := key y hy
        by_contra hlt
        rw [not_le] at hlt
        set α := (matching u).groupPayoff y x - (matching u).groupPayoff x x with hα
        set β := (matching u).groupPayoff y y - (matching u).groupPayoff x y
        have hα₀ : 0 < α := sub_pos.mpr hlt
        have hd : 0 < α + |β| + 1 := by positivity
        let ε := min (ε₀ / 2) (α / (α + |β| + 1))
        have hε : 0 < ε := lt_min (half_pos hε₀.1) (div_pos hα₀ hd)
        have h₁ := h ε ⟨hε, (min_le_left _ _).trans_lt (half_lt_self hε₀.1)⟩
        have h₂ : ε * (α + |β| + 1) ≤ α := (le_div_iff₀ hd).mp (min_le_right _ _)
        nlinarith [mul_le_mul_of_nonneg_left (neg_abs_le β) hε.le]
    · obtain ⟨ε₀, hε₀, h⟩ := key y hy
      have h₁ := h (ε₀ / 2) ⟨half_pos hε₀.1, half_lt_self hε₀.1⟩
      rw [heq, sub_self, mul_zero, zero_add] at h₁
      exact sub_neg.mp (neg_of_mul_neg_right h₁ (half_pos hε₀.1).le)
  · rintro ⟨hx, h⟩ y hy
    set α := (matching u).groupPayoff y x - (matching u).groupPayoff x x with hα
    set β := (matching u).groupPayoff y y - (matching u).groupPayoff x y with hβ
    suffices hs : ∃ ε₀ ∈ Ioc (0 : ℝ) 1, ∀ ε ∈ Ioo 0 ε₀, (1 - ε) * α + ε * β < 0 by
      obtain ⟨ε₀, hε₀, hs⟩ := hs
      refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
      rw [groupPayoff_matching_mix y ⟨hε.1.le, hε.2.le.trans hε₀.2⟩,
        groupPayoff_matching_mix x ⟨hε.1.le, hε.2.le.trans hε₀.2⟩]
      linarith [hs ε hε]
    rcases (sub_nonpos.mpr (hx y)).lt_or_eq with hlt | heq
    · have hd : 0 < -α + |β| + 1 := by
        have := abs_nonneg β
        linarith
      refine ⟨min 1 (-α / (-α + |β| + 1)),
        ⟨lt_min one_pos (div_pos (neg_pos.mpr hlt) hd), min_le_left _ _⟩, fun ε hε => ?_⟩
      have h₂ : ε * (-α + |β| + 1) < -α :=
        (lt_div_iff₀ hd).mp (hε.2.trans_le (min_le_right _ _))
      nlinarith [mul_le_mul_of_nonneg_left (le_abs_self β) hε.1.le, hε.1]
    · refine ⟨1, ⟨one_pos, le_rfl⟩, fun ε hε => ?_⟩
      have h₁ : β < 0 := sub_neg.mpr (h y hy (sub_eq_zero.mp heq))
      rw [← hα] at heq
      rw [heq, mul_zero, zero_add]
      exact mul_neg_of_pos_of_neg hε.1 h₁

/-- In random matching with finitely many actions, a state is evolutionarily stable if and only if
it resists all mutants, with bounds that can depend on the mutants.

Reference: Sandholm, *Population Games and Deterministic Evolutionary Dynamics* (2015), Theorem
13.8, and Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 5.63. -/
theorem isEvolutionarilyStable_matching_iff [Finite A] :
    (matching u).IsEvolutionarilyStable x ↔ (matching u).ResistsMutants x := by
  refine ⟨fun h => (isEvolutionarilyStable_iff_hasInvasionBarrier.mp h).resistsMutants, fun h => ?_⟩
  let := Fintype.ofFinite A
  obtain ⟨K, hK⟩ := (Set.finite_range fun s : A × A => |u s.1 s.2|).bddAbove
  obtain ⟨hx, h⟩ := resistsMutants_matching_iff.mp h
  exact (isLipschitz_matching (K := K) fun a b => hK ⟨(a, b), rfl⟩).isEvolutionarilyStable hx
    (eventually_nhdsWithin_of_forall fun y hy => h y hy)

/-- In random matching, let `x` resist all mutants. Then there is no other Nash equilibrium
whose actions are all best replies to `x`. -/
theorem ResistsMutants.eq_of_isNashEquilibrium (h : (matching u).ResistsMutants x)
    (hy : (matching u).IsNashEquilibrium y)
    (hyx : ∀ a ∈ y.weights.support, (matching u).payoff x a = (matching u).groupPayoff x x) :
    y = x := by
  by_contra hne
  refine absurd (hy x) (not_le.mpr ((resistsMutants_matching_iff.mp h).2 y hne ?_))
  exact (iConvexComb_congr fun a ha => hyx a (Finsupp.mem_support_iff.mpr ha)).trans
    (iConvexComb_const y _)

/-- In random matching, a state that resists all mutants and uses every action is globally
evolutionarily stable. So it is the only Nash equilibrium. -/
theorem ResistsMutants.isGloballyEvolutionarilyStable (h : (matching u).ResistsMutants x)
    (hx : ∀ a, 0 < x.weights a) : (matching u).IsGloballyEvolutionarilyStable x := by
  obtain ⟨hx', h⟩ := resistsMutants_matching_iff.mp h
  refine fun y hy => h y hy ?_
  exact (iConvexComb_congr fun a _ => hx'.payoff_eq
    (Finsupp.mem_support_iff.mpr (hx a).ne')).trans (iConvexComb_const y _)

end Matching

end

end GameTheoryLib.PopulationGame
