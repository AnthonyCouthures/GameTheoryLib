module

public import GameTheoryLib.NormalForm.Decomposition.Operators
public import GameTheoryLib.NormalForm.Potential.Approximate

import GameTheoryLib.MathlibExtras.Projection
import Mathlib.Tactic.Abel

/-!
# Closest potential and harmonic games

Orthogonality of the Hodge family in the action-count weighted inner
product ([CMOP11], Theorem 6.1) identifies the two projections. Both retain
the nonstrategic component. A bound on a single payoff coordinate transfers
approximate equilibria between arbitrary games, including a game and its
closest potential game.
-/

namespace GameTheoryLib.PayoffSpace

public section

variable {N : Type*} (A : N → Type*) [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]

/-- The discarded harmonic component is orthogonal to every potential game. -/
theorem isOrtho_normalizedHarmonic_potential :
    normalizedHarmonicSubspace A ⟂ potentialSubspace A := by
  rw [potentialSubspace_eq_sup, Submodule.isOrtho_sup_right]
  exact ⟨(isOrtho_normalizedPotential_normalizedHarmonic A).symm,
    isOrtho_normalizedHarmonic_nonStrategic A⟩

/-- The discarded potential component is orthogonal to every harmonic game. -/
theorem isOrtho_normalizedPotential_harmonic :
    normalizedPotentialSubspace A ⟂ harmonicSubspace A := by
  rw [harmonicSubspace_eq_sup, Submodule.isOrtho_sup_right]
  exact ⟨isOrtho_normalizedPotential_normalizedHarmonic A,
    isOrtho_normalizedPotential_nonStrategic A⟩

/-- Projecting onto potential games removes just the harmonic component.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.2(i). -/
theorem starProjection_potentialSubspace (u : PayoffSpace A ℝ) :
    (potentialSubspace A).starProjection u = u - harmonicComponent A u := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · have he := hodge_add A u
    rw [add_right_comm] at he
    rw [← eq_sub_of_add_eq he, potentialSubspace_eq_sup]
    exact Submodule.add_mem_sup (potentialComponent_mem A u) (nonStrategicComponent_mem A u)
  · rw [sub_sub_cancel]
    exact isOrtho_normalizedHarmonic_potential A (harmonicComponent_mem A u)

/-- Projecting onto harmonic games removes just the potential component.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.2(ii). -/
theorem starProjection_harmonicSubspace (u : PayoffSpace A ℝ) :
    (harmonicSubspace A).starProjection u = u - potentialComponent A u := by
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · have he := hodge_add A u
    rw [add_assoc] at he
    rw [← eq_sub_of_add_eq' he, harmonicSubspace_eq_sup]
    exact Submodule.add_mem_sup (harmonicComponent_mem A u) (nonStrategicComponent_mem A u)
  · rw [sub_sub_cancel]
    exact isOrtho_normalizedPotential_harmonic A (potentialComponent_mem A u)

/-- The unique nearest exact potential game in the weighted norm.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.2(i). -/
theorem nearestPotential_iff (u v : PayoffSpace A ℝ) :
    (v ∈ potentialSubspace A ∧ ∀ w ∈ potentialSubspace A, ‖u - v‖ ≤ ‖u - w‖) ↔
      v = u - harmonicComponent A u := by
  rw [MathlibExtras.nearest_iff_eq_starProjection, starProjection_potentialSubspace]

/-- The unique nearest harmonic game in the weighted norm.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.2(ii). -/
theorem nearestHarmonic_iff (u v : PayoffSpace A ℝ) :
    (v ∈ harmonicSubspace A ∧ ∀ w ∈ harmonicSubspace A, ‖u - v‖ ≤ ‖u - w‖) ↔
      v = u - potentialComponent A u := by
  rw [MathlibExtras.nearest_iff_eq_starProjection, starProjection_harmonicSubspace]

/-- Each player receives the centered potential plus the old own-action mean.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.2(i). -/
theorem playerPayoff_closestPotential (u : PayoffSpace A ℝ) (i : N) :
    playerPayoff A i ((potentialSubspace A).starProjection u) =
      playerProjection A i (hodgePotential A u) +
        (playerPayoff A i u - playerProjection A i (playerPayoff A i u)) := by
  rw [starProjection_potentialSubspace, map_sub, playerPayoff_harmonicComponent]
  abel

/-- Each player loses precisely the centered potential in the nearest harmonic game.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.2(ii). -/
theorem playerPayoff_closestHarmonic (u : PayoffSpace A ℝ) (i : N) :
    playerPayoff A i ((harmonicSubspace A).starProjection u) =
      playerPayoff A i u - playerProjection A i (hodgePotential A u) := by
  rw [starProjection_harmonicSubspace, map_sub, playerPayoff_potentialComponent]

/-- A single payoff coordinate is controlled by its player's weight in the norm.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), proof of Theorem 6.3. -/
theorem abs_payoff_sub_le (u v : PayoffSpace A ℝ) (p : ∀ i, A i) (i : N) :
    |u p i - v p i| ≤ ‖u - v‖ / Real.sqrt (Fintype.card (A i)) := by
  have : Nonempty (A i) := ⟨p i⟩
  have hi : 0 < (Fintype.card (A i) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hi)]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, sq_abs, Real.sq_sqrt hi.le, mul_comm, sq, ← real_inner_self_eq_norm_sq,
    inner_eq_sum]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hi.le)
    (Finset.single_le_sum (f := fun j => (Fintype.card (A j) : ℝ) *
      ∑ q, (u - v) q j * (u - v) q j) (fun j _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun q => (u - v) q i * (u - v) q i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ p)

variable {u v : PayoffSpace A ℝ} {ε : ℝ} {p : ∀ i, A i} {μ : ∀ i, MixedStrategy (A i)}

/-- Transfer a pure equilibrium bound at the individual player's rate.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.3. -/
theorem approxNash_player_of_norm
    (h : (StrategicGame.ofPayoff A u).IsApproxNashEquilibrium ε p) (v : PayoffSpace A ℝ)
    (i : N) (a : A i) :
    v (Function.update p i a) i ≤ v p i + (2 * ‖u - v‖ / Real.sqrt (Fintype.card (A i)) + ε) := by
  rw [norm_sub_rev, mul_div_assoc, two_mul]
  simpa only [two_nsmul] using h.perturb_player (v := v) (abs_payoff_sub_le A v u) i a

/-- The same player-specific rate controls arbitrary mixed deviations.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.3 applied to mixed play. -/
theorem approxNash_mixed_player_of_norm
    (h : (StrategicGame.ofPayoff A u).mixedExtension.IsApproxNashEquilibrium ε μ)
    (v : PayoffSpace A ℝ) (i : N) (a : MixedStrategy (A i)) :
    (StrategicGame.ofPayoff A v).expectedPayoff (Function.update μ i a) i ≤
      (StrategicGame.ofPayoff A v).expectedPayoff μ i +
        (2 * ‖u - v‖ / Real.sqrt (Fintype.card (A i)) + ε) := by
  rw [norm_sub_rev, mul_div_assoc]
  exact StrategicGame.IsApproxNashEquilibrium.perturb_mixed_player
    (H := StrategicGame.ofPayoff A u) h (w := v) (abs_payoff_sub_le A v u) i a

variable [Nonempty N]

/-- Largest increase of the player-specific tolerance bounds at distance `α`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.3. -/
@[expose] noncomputable def equilibriumError (α : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => 2 * α / Real.sqrt (Fintype.card (A i))

omit [DecidableEq N] in
/-- The uniform error covers each player's deviation bound. -/
theorem le_equilibriumError (α : ℝ) (i : N) :
    2 * α / Real.sqrt (Fintype.card (A i)) ≤ equilibriumError A α :=
  Finset.le_sup' (fun j => 2 * α / Real.sqrt (Fintype.card (A j))) (Finset.mem_univ i)

/-- Uniform pure equilibrium bound between any two games. -/
theorem approxNash_of_norm (h : (StrategicGame.ofPayoff A u).IsApproxNashEquilibrium ε p)
    (v : PayoffSpace A ℝ) :
    (StrategicGame.ofPayoff A v).IsApproxNashEquilibrium (equilibriumError A ‖u - v‖ + ε) p :=
  fun i a => (approxNash_player_of_norm A h v i a).trans
    (add_le_add le_rfl (add_le_add (le_equilibriumError A _ i) le_rfl))

/-- Uniform mixed equilibrium bound between any two games. -/
theorem approxNash_mixed_of_norm
    (h : (StrategicGame.ofPayoff A u).mixedExtension.IsApproxNashEquilibrium ε μ)
    (v : PayoffSpace A ℝ) :
    (StrategicGame.ofPayoff A v).mixedExtension.IsApproxNashEquilibrium
      (equilibriumError A ‖u - v‖ + ε) μ :=
  fun i a => (approxNash_mixed_player_of_norm A h v i a).trans
    (add_le_add le_rfl (add_le_add (le_equilibriumError A _ i) le_rfl))

/-- Transfer in either direction between a game and its nearest potential game.
The distance is exactly the norm of the harmonic component.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.3. -/
theorem approxNash_closestPotential (u : PayoffSpace A ℝ) (p : ∀ i, A i) (ε : ℝ) :
    let v := (potentialSubspace A).starProjection u
    let η := equilibriumError A ‖harmonicComponent A u‖ + ε
    ((StrategicGame.ofPayoff A v).IsApproxNashEquilibrium ε p →
      (StrategicGame.ofPayoff A u).IsApproxNashEquilibrium η p) ∧
    ((StrategicGame.ofPayoff A u).IsApproxNashEquilibrium ε p →
      (StrategicGame.ofPayoff A v).IsApproxNashEquilibrium η p) := by
  intro v η
  have hd : ‖u - v‖ = ‖harmonicComponent A u‖ := by
    rw [show v = _ from starProjection_potentialSubspace A u, sub_sub_cancel]
  constructor <;> intro h
  · simpa only [norm_sub_rev v u, hd] using approxNash_of_norm A h u
  · simpa only [hd] using approxNash_of_norm A h v

/-- Bidirectional transfer for the mixed extensions at the same distance.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 6.3 applied to mixed play. -/
theorem approxNash_mixed_closestPotential (u : PayoffSpace A ℝ)
    (μ : ∀ i, MixedStrategy (A i)) (ε : ℝ) :
    let v := (potentialSubspace A).starProjection u
    let η := equilibriumError A ‖harmonicComponent A u‖ + ε
    ((StrategicGame.ofPayoff A v).mixedExtension.IsApproxNashEquilibrium ε μ →
      (StrategicGame.ofPayoff A u).mixedExtension.IsApproxNashEquilibrium η μ) ∧
    ((StrategicGame.ofPayoff A u).mixedExtension.IsApproxNashEquilibrium ε μ →
      (StrategicGame.ofPayoff A v).mixedExtension.IsApproxNashEquilibrium η μ) := by
  intro v η
  have hd : ‖u - v‖ = ‖harmonicComponent A u‖ := by
    rw [show v = _ from starProjection_potentialSubspace A u, sub_sub_cancel]
  constructor <;> intro h
  · simpa only [norm_sub_rev v u, hd] using approxNash_mixed_of_norm A h u
  · simpa only [hd] using approxNash_mixed_of_norm A h v

end

end GameTheoryLib.PayoffSpace
