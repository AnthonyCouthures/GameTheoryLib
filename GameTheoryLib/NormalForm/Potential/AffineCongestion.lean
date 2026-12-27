module

public import GameTheoryLib.NormalForm.Potential.Congestion
public import GameTheoryLib.NormalForm.Smoothness

import GameTheoryLib.NormalForm.Potential.Concave
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The price of anarchy in affine congestion games

The social cost of a congestion game is a sum over resources, and one player's move
raises a load by at most one. So smoothness reduces to an inequality for each cost
function. Costs `a * n + b` with `a, b ≥ 0` give the constants `5/3` and `1/3`, and
every pure Nash equilibrium costs at most `5/2` times the optimum. The best one costs at
most `8/5` times the optimum. The constant `5/2` also covers coarse correlated
equilibria. As in `Congestion.lean`, players minimize costs, and
`toStrategicGame` changes the sign.
-/

namespace GameTheoryLib.CongestionGame

public section

open Convexity Finset StrategicGame

variable {N R C : Type*} [Fintype N] [DecidableEq R]

/-- The sum of the players' costs.

Reference: Christodoulou & Koutsoupias, *The Price of Anarchy of Finite Congestion Games*
(2005), §2. -/
@[expose]
def socialCost [AddCommMonoid C] (G : CongestionGame N R C) (σ : ∀ i, G.strategy i) : C :=
  ∑ i, G.playerCost σ i

/-- The change of sign in `toStrategicGame` does not affect the social cost. -/
@[simp]
theorem socialCost_toStrategicGame [AddCommGroup C] (G : CongestionGame N R C)
    (σ : ∀ i, G.strategy i) : G.toStrategicGame.socialCost σ = G.socialCost σ :=
  sum_congr rfl fun _ _ => neg_neg _

private theorem sum_sum_resources [AddCommMonoid C] (G : CongestionGame N R C)
    (σ : ∀ i, G.strategy i) (f : R → C) :
    ∑ i, ∑ r ∈ G.resources i (σ i), f r = ∑ r ∈ G.usedResources σ, G.load σ r • f r := by
  have hsub (i : N) : G.resources i (σ i) ⊆ G.usedResources σ :=
    subset_biUnion_of_mem (fun i => G.resources i (σ i)) (mem_univ i)
  calc
    _ = ∑ i, ∑ r ∈ G.usedResources σ, if r ∈ G.resources i (σ i) then f r else 0 :=
      sum_congr rfl fun i _ => by rw [sum_ite_mem, inter_eq_right.mpr (hsub i)]
    _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun r _ => by simp only [load, sum_smul, ite_smul, one_smul, zero_smul]

/-- Each used resource contributes its load times its cost at that load.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), Example 2.5. -/
theorem socialCost_eq_sum [AddCommMonoid C] (G : CongestionGame N R C) (σ : ∀ i, G.strategy i) :
    G.socialCost σ = ∑ r ∈ G.usedResources σ, G.load σ r • G.cost r (G.load σ r) :=
  G.sum_sum_resources σ fun r => G.cost r (G.load σ r)

-- Resources outside `usedResources σ` have load zero, so they can be added to the sum.
private theorem sum_usedResources_eq [AddCommMonoid C] (G : CongestionGame N R C)
    (σ : ∀ i, G.strategy i) {S : Finset R} (hS : G.usedResources σ ⊆ S) {f : R → ℕ → C}
    (hf : ∀ r, f r 0 = 0) :
    ∑ r ∈ G.usedResources σ, f r (G.load σ r) = ∑ r ∈ S, f r (G.load σ r) :=
  sum_subset hS fun r _ hr => by
    have h : G.load σ r = 0 := sum_eq_zero fun i _ => ite_eq_right fun h =>
      hr (mem_biUnion.mpr ⟨i, mem_univ i, h⟩)
    rw [h, hf]

variable [DecidableEq N]

private theorem load_update_le (G : CongestionGame N R C) (σ : ∀ i, G.strategy i) (i : N)
    (a : G.strategy i) (r : R) : G.load (Function.update σ i a) r ≤ G.load σ r + 1 := by
  calc
    _ ≤ ∑ j, ((if r ∈ G.resources j (σ j) then 1 else 0) + if j = i then 1 else 0) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · subst hj
        rw [ite_eq_left (rfl : j = j)]
        split_ifs <;> simp
      · simp [hj]
    _ = _ := by simp [load, sum_add_distrib]

/-- Let each player in turn move alone from `σ` to their action in `τ`. When the mover
arrives, a resource has at most one more user than under `σ`.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015),
inequality (38). -/
theorem sum_playerCost_update_le [AddCommMonoid C] [PartialOrder C] [IsOrderedAddMonoid C]
    (G : CongestionGame N R C) (hmono : ∀ r, Monotone (G.cost r)) (σ τ : ∀ i, G.strategy i) :
    ∑ i, G.playerCost (Function.update σ i (τ i)) i ≤
      ∑ r ∈ G.usedResources τ, G.load τ r • G.cost r (G.load σ r + 1) := by
  rw [← G.sum_sum_resources τ fun r => G.cost r (G.load σ r + 1)]
  refine sum_le_sum fun i _ => ?_
  rw [playerCost, Function.update_self]
  exact sum_le_sum fun r _ => hmono r (G.load_update_le σ i (τ i) r)

/-- A congestion game with nondecreasing costs is smooth if each cost function satisfies
the corresponding inequality for all loads `x` and `y`.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015),
the main step of Proposition 5.2, for one pair `(lam, mu)`. The source does not assume the
inequality for `y = 0`. -/
theorem isSmooth_of_forall_load [Ring C] [PartialOrder C] [IsOrderedAddMonoid C]
    (G : CongestionGame N R C) (hmono : ∀ r, Monotone (G.cost r)) {lam mu : C}
    (h : ∀ r (x y : ℕ), y * G.cost r (x + 1) ≤
      lam * (y * G.cost r y) + mu * (x * G.cost r x)) :
    G.toStrategicGame.IsSmooth G.socialCost lam mu := by
  intro τ σ
  change ∀ i, G.strategy i at σ τ
  calc
    _ = ∑ i, G.playerCost (Function.update σ i (τ i)) i := sum_congr rfl fun _ _ => neg_neg _
    _ ≤ _ := G.sum_playerCost_update_le hmono σ τ
    _ = ∑ r ∈ G.usedResources σ ∪ G.usedResources τ, G.load τ r • G.cost r (G.load σ r + 1) :=
      G.sum_usedResources_eq τ subset_union_right (f := fun r n => n • G.cost r (G.load σ r + 1))
        fun _ => zero_smul _ _
    _ ≤ ∑ r ∈ G.usedResources σ ∪ G.usedResources τ,
        (lam * (G.load τ r • G.cost r (G.load τ r)) +
          mu * (G.load σ r • G.cost r (G.load σ r))) :=
      sum_le_sum fun r _ => by simpa only [nsmul_eq_mul] using h r (G.load σ r) (G.load τ r)
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, socialCost_eq_sum, socialCost_eq_sum,
        G.sum_usedResources_eq τ subset_union_right (f := fun r n => n • G.cost r n)
          fun _ => zero_smul _ _,
        G.sum_usedResources_eq σ subset_union_left (f := fun r n => n • G.cost r n)
          fun _ => zero_smul _ _]

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {G : CongestionGame N R K}

omit [Fintype N] [DecidableEq R] [DecidableEq N] in
/-- Every resource costs `a * n + b` at load `n`, with `a, b ≥ 0`. -/
@[expose]
def HasAffineCosts (G : CongestionGame N R K) : Prop :=
  ∀ r, ∃ a b : K, 0 ≤ a ∧ 0 ≤ b ∧ ∀ n : ℕ, G.cost r n = a * n + b

omit [Fintype N] [DecidableEq R] [DecidableEq N] in
/-- Affine costs with nonnegative coefficients are nondecreasing. -/
theorem HasAffineCosts.monotone (hG : G.HasAffineCosts) (r : R) : Monotone (G.cost r) := by
  obtain ⟨a, b, ha, -, hc⟩ := hG r
  intro m n hmn
  rw [hc, hc]
  gcongr

/-- Congestion games with nonnegative affine costs are `(5/3, 1/3)`-smooth.

Reference: Roughgarden, *Intrinsic Robustness of the Price of Anarchy* (2015), Example 2.5,
using Lemma 1 of Christodoulou & Koutsoupias, *The Price of Anarchy of Finite Congestion
Games* (2005). That lemma is printed with its two coefficients in the wrong order. -/
theorem HasAffineCosts.isSmooth (hG : G.HasAffineCosts) :
    G.toStrategicGame.IsSmooth G.socialCost (5 / 3) (1 / 3) := by
  refine G.isSmooth_of_forall_load hG.monotone fun r x y => ?_
  obtain ⟨a, b, ha, hb, hc⟩ := hG r
  have key : 3 * ((y : K) * (x + 1)) ≤ 5 * y ^ 2 + x ^ 2 := by
    have : 3 * ((y : ℤ) * (x + 1)) ≤ 5 * y ^ 2 + x ^ 2 := by
      obtain h | h | h : y = 0 ∨ y = 1 ∨ 2 ≤ y := by omega
      · subst h
        simp
      · subst h
        push_cast
        obtain h | h : (x : ℤ) ≤ 1 ∨ 2 ≤ (x : ℤ) := by omega
        all_goals nlinarith
      · have : (2 : ℤ) ≤ y := by exact_mod_cast h
        nlinarith [sq_nonneg (2 * (x : ℤ) - 3 * y)]
    exact_mod_cast this
  have h₁ := mul_le_mul_of_nonneg_left key ha
  have h₂ : 0 ≤ b * (2 * (y : K) + x) := by positivity
  rw [hc, hc, hc]
  push_cast
  linarith

/-- With nonnegative affine costs, a pure Nash equilibrium costs at most `5/2` times any
other profile. `Examples/NormalForm/CyclicCongestion.lean` attains this ratio.

Reference: Christodoulou & Koutsoupias, *The Price of Anarchy of Finite Congestion Games*
(2005), Theorem 1; Awerbuch, Azar & Epstein, *The Price of Routing Unsplittable Flow*
(2005), Theorem 3.2. -/
theorem HasAffineCosts.socialCost_le_of_isNashEquilibrium (hG : G.HasAffineCosts)
    {σ : ∀ i, G.strategy i} (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (τ : ∀ i, G.strategy i) : G.socialCost σ ≤ 5 / 2 * G.socialCost τ := by
  have h := (hG.isSmooth τ).mul_le_of_isNashEquilibrium (G.socialCost_toStrategicGame σ).ge hσ
  linarith

/-- With nonnegative affine costs, a pure Nash equilibrium costs at most `8/5` times any
profile where Rosenthal's potential is not larger.

Reference: Christodoulou & Koutsoupias, *On the Price of Anarchy and Stability of Correlated
Equilibria of Linear Congestion Games* (2005), Theorem 1. -/
theorem HasAffineCosts.socialCost_le_of_rosenthalPotential_le (hG : G.HasAffineCosts)
    {σ τ : ∀ i, G.strategy i} (hσ : G.toStrategicGame.IsNashEquilibrium σ)
    (hΦ : G.rosenthalPotential τ ≤ G.rosenthalPotential σ) :
    G.socialCost σ ≤ 8 / 5 * G.socialCost τ := by
  have hdev : G.socialCost σ ≤ ∑ r ∈ G.usedResources τ, G.load τ r • G.cost r (G.load σ r + 1) :=
    calc
      _ ≤ _ := (G.socialCost_toStrategicGame σ).ge.trans (hσ.socialCost_le τ)
      _ = ∑ i, G.playerCost (Function.update σ i (τ i)) i := sum_congr rfl fun _ _ => neg_neg _
      _ ≤ _ := G.sum_playerCost_update_le hG.monotone σ τ
  have hpot (r : R) (n : ℕ) :
      2 * ∑ k ∈ range n, G.cost r (k + 1) = n * G.cost r n + n * G.cost r 1 := by
    obtain ⟨a, b, -, -, hc⟩ := hG r
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih]
      simp only [hc]
      push_cast
      ring
  have hr (r : R) (x y : ℕ) :
      y * G.cost r (x + 1) + 2 * ∑ k ∈ range y, G.cost r (k + 1) + 7 / 8 * (x * G.cost r x) ≤
        3 * (y * G.cost r y) + 2 * ∑ k ∈ range x, G.cost r (k + 1) := by
    obtain ⟨a, b, ha, hb, hc⟩ := hG r
    have key : 8 * ((x : K) * y + 2 * y - x) ≤ x ^ 2 + 16 * y ^ 2 := by
      have : 8 * ((x : ℤ) * y + 2 * y - x) ≤ x ^ 2 + 16 * y ^ 2 := by
        obtain h | h : y = 0 ∨ 1 ≤ y := by omega
        · subst h; push_cast; nlinarith [sq_nonneg (x : ℤ)]
        · have : (1 : ℤ) ≤ y := by exact_mod_cast h
          nlinarith [sq_nonneg ((x : ℤ) - 4 * (y - 1))]
      exact_mod_cast this
    have h₁ := mul_le_mul_of_nonneg_left key ha
    have h₂ : 0 ≤ b * (x : K) := by positivity
    rw [hpot, hpot]
    simp only [hc]
    push_cast
    linarith
  have hS : G.usedResources σ ⊆ G.usedResources σ ∪ G.usedResources τ := subset_union_left
  have hT : G.usedResources τ ⊆ G.usedResources σ ∪ G.usedResources τ := subset_union_right
  have hsum := sum_le_sum fun r (_ : r ∈ G.usedResources σ ∪ G.usedResources τ) =>
    hr r (G.load σ r) (G.load τ r)
  simp only [rosenthalPotential, neg_le_neg_iff] at hΦ
  simp only [socialCost_eq_sum, nsmul_eq_mul] at hdev ⊢
  rw [G.sum_usedResources_eq τ hT
      (f := fun r n => n * G.cost r (G.load σ r + 1)) (by simp),
    G.sum_usedResources_eq σ hS (f := fun r n => n * G.cost r n) (by simp)] at hdev
  rw [G.sum_usedResources_eq σ hS
      (f := fun r n => ∑ k ∈ range n, G.cost r (k + 1)) (by simp),
    G.sum_usedResources_eq τ hT
      (f := fun r n => ∑ k ∈ range n, G.cost r (k + 1)) (by simp)] at hΦ
  rw [G.sum_usedResources_eq σ hS (f := fun r n => n * G.cost r n) (by simp),
    G.sum_usedResources_eq τ hT (f := fun r n => n * G.cost r n) (by simp)]
  simp only [sum_add_distrib, ← mul_sum] at hsum
  linarith

/-- A finite congestion game with nonnegative affine costs has a pure Nash equilibrium that
costs at most `8/5` times any other profile.

Reference: Christodoulou & Koutsoupias, *On the Price of Anarchy and Stability of Correlated
Equilibria of Linear Congestion Games* (2005), Theorem 1. -/
theorem HasAffineCosts.exists_isNashEquilibrium_socialCost_le (hG : G.HasAffineCosts)
    [Finite G.toStrategicGame.Profile] [Nonempty G.toStrategicGame.Profile] :
    ∃ σ, G.toStrategicGame.IsNashEquilibrium σ ∧
      ∀ τ, G.socialCost σ ≤ 8 / 5 * G.socialCost τ := by
  obtain ⟨σ, hσ⟩ := Finite.exists_max (α := G.toStrategicGame.Profile) G.rosenthalPotential
  have hN := G.isExactPotential_rosenthalPotential.isOrdinalPotential
    |>.isGeneralizedOrdinalPotential.isNashEquilibrium_of_forall_le hσ
  exact ⟨σ, hN, fun τ => hG.socialCost_le_of_rosenthalPotential_le hN (hσ τ)⟩

/-- With nonnegative affine costs, the expected social cost of an `ε`-coarse correlated
equilibrium is at most `5/2` times the cost of any profile, plus `3/2 * ε` for each player.

Reference: Christodoulou & Koutsoupias, *On the Price of Anarchy and Stability of Correlated
Equilibria of Linear Congestion Games* (2005), Theorem 4; Roughgarden, *Intrinsic Robustness
of the Price of Anarchy* (2015), Example 2.5 and Theorem 3.2. -/
theorem HasAffineCosts.iConvexComb_socialCost_le {G : CongestionGame N R ℝ} (hG : G.HasAffineCosts)
    {ν : StdSimplex ℝ G.toStrategicGame.Profile} {ε : ℝ} (hν : G.toStrategicGame.IsApproxCCE ν ε)
    (τ : ∀ i, G.strategy i) :
    ν.iConvexComb G.socialCost ≤ 5 / 2 * G.socialCost τ + 3 / 2 * (Fintype.card N * ε) := by
  have h := (hG.isSmooth τ).mul_iConvexComb_le_of_isApproxCCE
    (fun σ => (G.socialCost_toStrategicGame σ).ge) hν
  linarith

end

end GameTheoryLib.CongestionGame
