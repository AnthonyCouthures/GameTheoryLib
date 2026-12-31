module

public import GameTheoryLib.NormalForm.ApproximateNash

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Mixed best-response equivalence

Changing the payoffs without changing the best responses preserves mixed Nash equilibria.
On finite action sets, compactness also gives a uniform transfer of approximate equilibria.
-/

namespace GameTheoryLib

public section

open Convexity Finset MathlibExtras

namespace StrategicGame

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- Replace the payoff function of a strategic game while keeping its strategy types. -/
abbrev withPayoff {U V : Type*} (G : StrategicGame N U) (v : G.Profile → N → V) :
    StrategicGame N V where
  strategy := G.strategy
  payoff := v

/-- Two payoff assignments on the same strategy sets are best-response equivalent in mixed
strategies when every player has the same mixed best responses against every mixed profile.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, p. 263. -/
@[expose] def IsMixedBestResponseEquiv (G : StrategicGame N ℝ) (v : G.Profile → N → ℝ) : Prop :=
  ∀ (μ : G.mixedExtension.Profile) (i : N) (q : MixedStrategy (G.strategy i)),
    G.mixedExtension.IsBestResponse μ i q ↔
      (G.withPayoff v).mixedExtension.IsBestResponse μ i q

/-- A game has identical interests when it is best-response equivalent in mixed strategies to
a game in which all players share the same payoff function.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, p. 263. -/
@[expose] def HasIdenticalInterests (G : StrategicGame N ℝ) : Prop :=
  ∃ u : G.Profile → ℝ, G.IsMixedBestResponseEquiv fun σ _ => u σ

/-- Mixed best-response equivalence preserves the set of mixed Nash equilibria. -/
theorem IsMixedBestResponseEquiv.isNashEquilibrium_mixedExtension_iff {v : G.Profile → N → ℝ}
    (h : G.IsMixedBestResponseEquiv v) (μ : G.mixedExtension.Profile) :
    G.mixedExtension.IsNashEquilibrium μ ↔
      (G.withPayoff v).mixedExtension.IsNashEquilibrium μ := by
  rw [G.mixedExtension.isNashEquilibrium_iff_isBestResponse,
    (G.withPayoff v).mixedExtension.isNashEquilibrium_iff_isBestResponse]
  exact forall_congr' fun i => h μ i (μ i)

variable [∀ i, Finite (G.strategy i)]

/-- On finite action sets, mixed best-response equivalence transfers `ε`-equilibria:
every sufficiently tight `δ`-equilibrium of `G.withPayoff v` is an `ε`-equilibrium of `G`. -/
theorem IsMixedBestResponseEquiv.exists_isApproxNashEquilibrium {v : G.Profile → N → ℝ}
    (h : G.IsMixedBestResponseEquiv v) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ μ : G.mixedExtension.Profile,
      (G.withPayoff v).mixedExtension.IsApproxNashEquilibrium δ μ →
        G.mixedExtension.IsApproxNashEquilibrium ε μ := by
  let _ : ∀ i, Fintype (G.strategy i) := fun i => Fintype.ofFinite (G.strategy i)
  have hcont_exp (w : G.Profile → N → ℝ) (i : N) :
      Continuous fun μ : G.mixedExtension.Profile =>
        (G.withPayoff w).expectedPayoff μ i := by
    have heq : (fun μ : G.mixedExtension.Profile => (G.withPayoff w).expectedPayoff μ i) =
        fun μ => ∑ a : G.Profile, (∏ j, (μ j).weights (a j)) * w a i :=
      funext fun μ => (G.withPayoff w).expectedPayoff_eq_sum μ i
    rw [heq]
    refine continuous_finsetSum _ fun a _ => Continuous.mul ?_ continuous_const
    exact continuous_finsetProd _ fun j _ =>
      (StdSimplex.continuous_weights_apply ℝ (a j)).comp (continuous_apply j)
  have hcont_dev (w : G.Profile → N → ℝ) (i : N) (b : G.strategy i) :
      Continuous fun μ : G.mixedExtension.Profile =>
        (G.withPayoff w).expectedPayoff (deviate μ i (.single b)) i := by
    refine (hcont_exp w i).comp (continuous_pi fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simpa [deviate] using continuous_const
    · simpa [deviate, hj] using continuous_apply j
  -- Sum of nonnegative pure-deviation gains: continuous, vanishes iff mixed NE.
  let gap (w : G.Profile → N → ℝ) (μ : G.mixedExtension.Profile) : ℝ :=
    ∑ i : N, ∑ b : G.strategy i,
      max ((G.withPayoff w).expectedPayoff (deviate μ i (.single b)) i -
        (G.withPayoff w).expectedPayoff μ i) 0
  have hcont_gap (w : G.Profile → N → ℝ) : Continuous (gap w) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun b _ =>
      ((hcont_dev w i b).sub (hcont_exp w i)).max continuous_const
  have hgap_nonneg (w : G.Profile → N → ℝ) (μ : G.mixedExtension.Profile) : 0 ≤ gap w μ :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => le_max_right _ _
  have hgap_eq_zero (w : G.Profile → N → ℝ) (μ : G.mixedExtension.Profile) :
      gap w μ = 0 ↔ (G.withPayoff w).mixedExtension.IsNashEquilibrium μ := by
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ => le_max_right _ _)]
    refine ⟨fun h0 i q => ?_, fun hne i _ => ?_⟩
    · have hpure (b : G.strategy i) :
          (G.withPayoff w).expectedPayoff (deviate μ i (.single b)) i ≤
            (G.withPayoff w).expectedPayoff μ i := by
        have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ => le_max_right _ _)).mp
          (h0 i (mem_univ i)) b (mem_univ b)
        exact sub_nonpos.mp (max_eq_right_iff.mp hi)
      change (G.withPayoff w).expectedPayoff (deviate μ i q) i ≤ (G.withPayoff w).expectedPayoff μ i
      rw [(G.withPayoff w).expectedPayoff_update μ i q]
      have := iConvexComb_le_add q (g := fun _ => (G.withPayoff w).expectedPayoff μ i) (c := 0)
        fun b _ => by simpa using hpure b
      rwa [iConvexComb_const, add_zero] at this
    · refine sum_eq_zero fun b _ => max_eq_right (sub_nonpos.mpr ?_)
      exact hne i (.single b)
  have happrox_of_gap_lt {μ : G.mixedExtension.Profile} (hμ : gap G.payoff μ < ε) :
      G.mixedExtension.IsApproxNashEquilibrium ε μ := by
    intro i q
    have hpure (b : G.strategy i) :
        G.expectedPayoff (deviate μ i (.single b)) i ≤ G.expectedPayoff μ i + ε := by
      have hinner : max (G.expectedPayoff (deviate μ i (.single b)) i - G.expectedPayoff μ i) 0 ≤
          ∑ b' : G.strategy i,
            max (G.expectedPayoff (deviate μ i (.single b')) i - G.expectedPayoff μ i) 0 :=
        single_le_sum (f := fun b' : G.strategy i =>
            max (G.expectedPayoff (deviate μ i (.single b')) i - G.expectedPayoff μ i) 0)
          (fun _ _ => le_max_right _ _) (mem_univ b)
      have houter : (∑ b' : G.strategy i,
            max (G.expectedPayoff (deviate μ i (.single b')) i - G.expectedPayoff μ i) 0) ≤
          gap G.payoff μ :=
        single_le_sum (f := fun j : N => ∑ b' : G.strategy j,
            max ((G.withPayoff G.payoff).expectedPayoff (deviate μ j (.single b')) j -
              (G.withPayoff G.payoff).expectedPayoff μ j) 0)
          (fun _ _ => sum_nonneg fun _ _ => le_max_right _ _) (mem_univ i)
      have hle : G.expectedPayoff (deviate μ i (.single b)) i - G.expectedPayoff μ i ≤
          gap G.payoff μ := (le_max_left _ _).trans (hinner.trans houter)
      linarith only [hle, hμ]
    change G.expectedPayoff (deviate μ i q) i ≤ G.expectedPayoff μ i + ε
    rw [G.expectedPayoff_update μ i q]
    have := iConvexComb_le_add q (g := fun _ => G.expectedPayoff μ i) (c := ε)
      fun b _ => hpure b
    rwa [iConvexComb_const] at this
  let S : Set G.mixedExtension.Profile := {μ | ε ≤ gap G.payoff μ}
  have hS_compact : IsCompact S := (isClosed_le continuous_const (hcont_gap G.payoff)).isCompact
  rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
  · refine ⟨1, one_pos, fun μ _ => happrox_of_gap_lt ?_⟩
    by_contra hge
    have hmem : μ ∈ S := not_lt.mp hge
    rw [hS_empty] at hmem
    exact hmem
  · obtain ⟨μ₀, hμ₀S, hμ₀min⟩ := hS_compact.exists_isMinOn hS_ne (hcont_gap v).continuousOn
    have hpos : 0 < gap v μ₀ := by
      refine (hgap_nonneg v μ₀).lt_of_ne' fun hzero => ?_
      have hne_v : (G.withPayoff v).mixedExtension.IsNashEquilibrium μ₀ :=
        (hgap_eq_zero v μ₀).mp hzero
      have hne_G : G.mixedExtension.IsNashEquilibrium μ₀ :=
        (h.isNashEquilibrium_mixedExtension_iff μ₀).mpr hne_v
      have hG0 : gap G.payoff μ₀ = 0 := (hgap_eq_zero G.payoff μ₀).mpr hne_G
      have hεle : ε ≤ gap G.payoff μ₀ := hμ₀S
      linarith only [hε, hG0, hεle]
    let C : ℝ := ∑ i : N, (Fintype.card (G.strategy i) : ℝ)
    have hC : 0 ≤ C := sum_nonneg fun _ _ => Nat.cast_nonneg _
    refine ⟨gap v μ₀ / (C + 1), by positivity, fun μ hμ => happrox_of_gap_lt ?_⟩
    have hgap_le : gap v μ ≤ C * (gap v μ₀ / (C + 1)) := by
      have hδ0 : 0 ≤ gap v μ₀ / (C + 1) := by positivity
      calc gap v μ
          ≤ ∑ i : N, ∑ _b : G.strategy i, (gap v μ₀ / (C + 1)) := by
            refine sum_le_sum fun i _ => sum_le_sum fun b _ => max_le ?_ hδ0
            exact sub_le_iff_le_add'.mpr (by simpa [add_comm] using hμ i (.single b))
        _ = C * (gap v μ₀ / (C + 1)) := by
            simp only [C, sum_const, card_univ, nsmul_eq_mul, sum_mul]
    have hlt : gap v μ < gap v μ₀ := by
      have hlt' : C * (gap v μ₀ / (C + 1)) < gap v μ₀ := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
        nlinarith only [hpos]
      exact hgap_le.trans_lt hlt'
    by_contra hge
    exact hlt.not_ge (hμ₀min (not_lt.mp hge))

end StrategicGame

namespace TwoPlayerGame

open StrategicGame TwoPlayer

universe u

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
      simp only [iConvexComb_eq_univ_sum, h₁, mul_add, sum_add_distrib,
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
      simp only [hfun, iConvexComb_eq_univ_sum, mul_add, sum_add_distrib,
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
      simp only [iConvexComb_eq_univ_sum, h₂, mul_add, sum_add_distrib,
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
      simp only [hfun, iConvexComb_eq_univ_sum, mul_add, sum_add_distrib,
        mul_left_comm _ c₂, ← mul_sum, ← sum_mul, StdSimplex.total_of_fintype,
        one_mul]
    refine forall_congr' fun q' => ?_
    change G.toStrategicGame.expectedPayoff (deviate μ .col (q' : StdSimplex ℝ B)) .col ≤
        G.toStrategicGame.expectedPayoff (deviate μ .col (q : StdSimplex ℝ B)) .col ↔
      H.toStrategicGame.expectedPayoff (deviate μH .col (q' : StdSimplex ℝ B)) .col ≤
        H.toStrategicGame.expectedPayoff (deviate μH .col (q : StdSimplex ℝ B)) .col
    rw [hqG q', hqG q, add_le_add_iff_right, mul_le_mul_iff_right₀ hc₂]

end TwoPlayerGame

end

end GameTheoryLib
