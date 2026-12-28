import GameTheoryLib.NormalForm
import Mathlib.Tactic.Linarith

/-!
# Tutorial 3: Prove a Price of Anarchy bound via smoothness

Part A defines an `n`-player affine congestion network and obtains the `5/2`
Price of Anarchy, `8/5` Price of Stability, and `ε`-CCE bounds directly from
`HasAffineCosts`. Part B shows the custom `IsSmooth` template on a `StrategicGame`
with Pigou-style latencies (`(4/3, 0)`-smooth).
-/

open GameTheoryLib Convexity

namespace Formalize.PriceOfAnarchy

-- ## Part A: Out-of-the-box affine congestion (`5/2` PoA & `8/5` PoS)

/-- `n` commuters choose between a highway (`false`, latency `2x + 1`) and a
local road (`true`, latency `x + 4`). -/
def commute (n : ℕ) : CongestionGame (Fin n) Bool ℝ where
  strategy _ := Bool
  resources _ r := {r}
  cost r load := if r then (load : ℝ) + 4 else 2 * (load : ℝ) + 1

/-- Both roads have nonnegative affine latency functions. -/
theorem commute_affine (n : ℕ) : (commute n).HasAffineCosts := by
  intro r
  cases r
  · exact ⟨2, 1, by norm_num, by norm_num, fun _ => rfl⟩
  · exact ⟨1, 4, by norm_num, by norm_num, fun _ => by simp [commute]⟩

/-- Every pure Nash equilibrium costs at most `5/2` times any profile `τ`. -/
theorem commute_poa {n : ℕ} {σ : Fin n → Bool}
    (hσ : (commute n).toStrategicGame.IsNashEquilibrium σ) (τ : Fin n → Bool) :
    (commute n).socialCost σ ≤ 5 / 2 * (commute n).socialCost τ :=
  (commute_affine n).socialCost_le_of_isNashEquilibrium hσ τ

/-- Some pure Nash equilibrium costs at most `8/5` times any profile `τ`. -/
theorem commute_pos (n : ℕ) :
    ∃ σ, (commute n).toStrategicGame.IsNashEquilibrium σ ∧
      ∀ τ, (commute n).socialCost σ ≤ 8 / 5 * (commute n).socialCost τ := by
  have : Finite (commute n).toStrategicGame.Profile :=
    show Finite (Fin n → Bool) from inferInstance
  have : Nonempty (commute n).toStrategicGame.Profile :=
    show Nonempty (Fin n → Bool) from inferInstance
  exact (commute_affine n).exists_isNashEquilibrium_socialCost_le

/-- The `5/2` bound extends directly to `ε`-coarse correlated equilibria. -/
theorem commute_cce_poa {n : ℕ} {ν : StdSimplex ℝ (commute n).toStrategicGame.Profile} {ε : ℝ}
    (hν : (commute n).toStrategicGame.IsApproxCCE ν ε) (τ : Fin n → Bool) :
    ν.iConvexComb (commute n).socialCost ≤
      5 / 2 * (commute n).socialCost τ + 3 / 2 * (n * ε) := by
  simpa using (commute_affine n).iConvexComb_socialCost_le hν τ

-- ## Part B: Custom `IsSmooth` proof template on a `StrategicGame`

/-- Two-player Pigou routing: route `false` has constant cost `1`, while route
`true` has cost `1/2` alone and `1` when shared. Strategic games maximize
payoff, so each player's payoff is the negative of their cost. -/
noncomputable def pigou : StrategicGame TwoPlayer ℝ where
  strategy _ := Bool
  payoff σ i :=
    if σ i then (if σ .row && σ .col then -1 else -(1 / 2)) else -1

/-- `pigou` is `(4/3, 0)`-smooth with respect to `pigou.socialCost`. -/
theorem pigou_isSmooth : pigou.IsSmooth pigou.socialCost (4 / 3) 0 := by
  intro τ σ
  have hsum (f : TwoPlayer → ℝ) : ∑ i : TwoPlayer, f i = f .row + f .col := by
    change ∑ i ∈ ({TwoPlayer.row, TwoPlayer.col} : Finset TwoPlayer), f i = _
    rw [Finset.sum_pair (by decide)]
  have hdev (σ' : pigou.Profile) (i : TwoPlayer) : -pigou.payoff σ' i ≤ 1 := by
    dsimp [pigou]; split_ifs <;> norm_num
  have hopt : (3 / 2 : ℝ) ≤ pigou.socialCost τ := by
    rw [StrategicGame.socialCost, hsum]
    cases h₁ : τ .row <;> cases h₂ : τ .col <;> simp [pigou, h₁, h₂] <;> norm_num
  rw [hsum, zero_mul, add_zero]
  linarith [hdev (StrategicGame.deviate σ .row (τ .row)) .row,
    hdev (StrategicGame.deviate σ .col (τ .col)) .col]

/-- Pure Nash equilibria of `pigou` have Price of Anarchy at most `4/3`. -/
theorem pigou_poa {σ : pigou.Profile} (hσ : pigou.IsNashEquilibrium σ) (τ : pigou.Profile) :
    pigou.socialCost σ ≤ 4 / 3 * pigou.socialCost τ := by
  simpa using (pigou_isSmooth τ).le_of_isNashEquilibrium (by norm_num) le_rfl hσ

/-- Any `ε`-coarse correlated equilibrium of `pigou` inherits the `4/3` bound up to `2ε`. -/
theorem pigou_cce_poa {ν : StdSimplex ℝ pigou.Profile} {ε : ℝ}
    (hν : pigou.IsApproxCCE ν ε) (τ : pigou.Profile) :
    ν.iConvexComb pigou.socialCost ≤ 4 / 3 * pigou.socialCost τ + 2 * ε := by
  have h := (pigou_isSmooth τ).mul_iConvexComb_le_of_isApproxCCE (fun _ => le_rfl) hν
  have hcard : (Fintype.card TwoPlayer : ℝ) = 2 := by
    norm_num [show Fintype.card TwoPlayer = 2 by decide]
  rw [hcard] at h
  linarith

end Formalize.PriceOfAnarchy
