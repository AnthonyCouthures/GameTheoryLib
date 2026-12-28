module

public import GameTheoryLib.Coalitional.ShapleyValue
public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Logic.Function.DependsOn

import GameTheoryLib.NormalForm.Potential.Interaction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Shapley values and exact potential games

Two results connect strategic games with an exact potential to the Shapley value.

* A strategic game has an exact potential if and only if its payoffs are the Shapley values of
  coalitional games, one for each profile, in which the worth of a coalition depends only on the
  actions of its members.
* Let every player join a coalition or stay out, and let the members share its worth. This game
  has an exact potential if and only if the members receive their Shapley values.

Two different potentials occur here. An exact potential (`StrategicGame.IsExactPotential`) is a
function of the profile. The Hart–Mas-Colell potential
(`CoalitionalGame.hartMasColellPotential`) is a function of the coalition, for one coalitional
game. In the first result, its value at the set of all players, taken at every profile, is an
exact potential.
-/

namespace GameTheoryLib

public section

open CoalitionalGame StrategicGame

variable {N K : Type*} [Field K]

namespace StrategicGame

variable {G : StrategicGame N K} {v : G.Profile → CoalitionalGame N K}

/-- A dividend depends on the actions of the members if all worths do.

Reference: Ui, *A Shapley Value Representation of Potential Games* (February 1999 version),
Lemma 4. -/
private theorem dependsOn_dividend
    (hv : ∀ S : Finset N, DependsOn (fun σ => (v σ).worth S) S) (S : Finset N) :
    DependsOn (fun σ => (v σ).dividend S) S := fun _ _ h =>
  Finset.sum_congr rfl fun T hT => congrArg _ <|
    hv T fun i hi => h i (Finset.mem_powerset.mp hT hi)

variable [DecidableEq N] [Fintype N] [CharZero K]

/-- Let payoffs be the Shapley values of coalitional games in which the worth of a coalition
depends only on the actions of its members. At each profile, take the Hart–Mas-Colell potential of
the set of all players. This function of the profile is an exact potential.

Reference: Ui, *A Shapley Value Representation of Potential Games* (February 1999 version),
Theorem 2, equation (7). -/
theorem isExactPotential_hartMasColellPotential
    (hv : ∀ S : Finset N, DependsOn (fun σ => (v σ).worth S) S)
    (h : ∀ σ i, G.payoff σ i = (v σ).shapleyValue i) :
    G.IsExactPotential fun σ => (v σ).hartMasColellPotential Finset.univ := by
  have key := isExactPotential_sum_interaction (G := G)
    (Φ := fun S σ => (v σ).dividend S / S.card)
    (fun S σ τ hστ => congrArg (· / (S.card : K)) (dependsOn_dividend hv S hστ))
    fun σ i => by rw [h, shapleyValue, shapleyValueOn_eq_sum_dividend, Finset.powerset_univ]
  simpa only [hartMasColellPotential, Finset.powerset_univ] using key

/-- A strategic game with finitely many players has an exact potential if and only if its payoffs
are the Shapley values of coalitional games indexed by the profiles, in which the worth of a
coalition depends only on the actions of its members.

Reference: Ui, *A Shapley Value Representation of Potential Games* (February 1999 version),
Theorem 2. -/
theorem isExactPotentialGame_iff_exists_shapleyValue :
    G.IsExactPotentialGame ↔ ∃ v : G.Profile → CoalitionalGame N K,
      (∀ S : Finset N, DependsOn (fun σ => (v σ).worth S) S) ∧
        ∀ σ i, G.payoff σ i = (v σ).shapleyValue i := by
  constructor
  · intro hG
    obtain ⟨Φ, hΦ, h⟩ := isExactPotentialGame_iff_exists_interaction.mp hG
    let v (σ : G.Profile) : CoalitionalGame N K :=
      { worth := fun S => ∑ T ∈ S.powerset, (T.card : K) * Φ T σ
        worth_empty := by simp }
    have hd (σ : G.Profile) : (fun T => (T.card : K) * Φ T σ) = (v σ).dividend :=
      eq_dividend fun _ => rfl
    refine ⟨v, fun S σ τ hστ => Finset.sum_congr rfl fun T hT => ?_, fun σ i => ?_⟩
    · exact congrArg _ (hΦ T fun i hi => hστ i (Finset.mem_powerset.mp hT hi))
    · rw [h, shapleyValue, shapleyValueOn_eq_sum_dividend, Finset.powerset_univ, ← hd]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hT' : (T.card : K) ≠ 0 := Nat.cast_ne_zero.mpr
        (Finset.card_ne_zero_of_mem (Finset.mem_filter.mp hT).2)
      exact (mul_div_cancel_left₀ _ hT').symm
  · rintro ⟨v, hv, h⟩
    exact ⟨_, isExactPotential_hartMasColellPotential hv h⟩

end StrategicGame

namespace CoalitionalGame

variable [DecidableEq N] [Fintype N]

/-- Every player either joins (`true`) or stays out (`false`). If `S` is the set of players who
join, each member `i` receives `ψ S i`. Player `i` receives `c i` when staying out.

Reference: Monderer & Shapley, *Potential Games* (1996), §6. -/
@[expose]
def participationGame {U : Type*} (ψ : Finset N → N → U) (c : N → U) : StrategicGame N U where
  strategy _ := Bool
  payoff σ i := if σ i then ψ {j | σ j} i else c i

/-- A function of the choices is an exact potential of the participation game if and only if it
changes by `ψ S i - c i` when player `i` completes the set `S` of players who join.

Reference: Monderer & Shapley, *Potential Games* (1996), equation (6.2). -/
theorem isExactPotential_participationGame_iff {U : Type*} [AddCommGroup U]
    {ψ : Finset N → N → U} {c : N → U} {Φ : (N → Bool) → U} :
    (participationGame ψ c).IsExactPotential Φ ↔
      ∀ S, ∀ i ∈ S, Φ (fun j => decide (j ∈ S)) - Φ (fun j => decide (j ∈ S.erase i)) =
        ψ S i - c i := by
  -- Work with plain functions to `Bool` instead of profiles.
  let u (σ : N → Bool) (i : N) : U := if σ i then ψ {j | σ j} i else c i
  have hon (S : Finset N) (i : N) (hi : i ∈ S) : u (fun j => decide (j ∈ S)) i = ψ S i := by
    simp [u, hi]
  have hoff (S : Finset N) (i : N) : u (fun j => decide (j ∈ S.erase i)) i = c i := by
    simp [u]
  have hdef : (participationGame ψ c).IsExactPotential Φ ↔ ∀ (σ : N → Bool) (i : N) (b : Bool),
      Φ (Function.update σ i b) - Φ σ = u (Function.update σ i b) i - u σ i := Iff.rfl
  rw [hdef]
  constructor
  · intro h S i hi
    have hS : Function.update (fun j => decide (j ∈ S.erase i)) i true =
        fun j => decide (j ∈ S) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [hi]
      · simp [hj]
    have h' := h (fun j => decide (j ∈ S.erase i)) i true
    rwa [hS, hon S i hi, hoff] at h'
  · intro h σ i b
    let S : Finset N := insert i ({j | σ j} : Finset N)
    have hi : i ∈ S := Finset.mem_insert_self _ _
    have htrue : Function.update σ i true = fun j => decide (j ∈ S) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp [S]
      · simp [S, hj]
    have hfalse : Function.update σ i false = fun j => decide (j ∈ S.erase i) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [S, hj]
    -- It is enough to compare joining and staying out.
    have key : Φ (Function.update σ i true) - Φ (Function.update σ i false) =
        u (Function.update σ i true) i - u (Function.update σ i false) i := by
      rw [htrue, hfalse, hon S i hi, hoff, h S i hi]
    have hσ : Function.update σ i (σ i) = σ := Function.update_eq_self i σ
    cases b <;> cases hb : σ i <;> rw [hb] at hσ
    · rw [hσ, sub_self, sub_self]
    · rw [hσ] at key
      rw [← neg_sub, key, neg_sub]
    · rwa [hσ] at key
    · rw [hσ, sub_self, sub_self]

/-- Let the members of each coalition share its worth. The participation game has an exact
potential if and only if every member of every coalition receives their Shapley value in the
subgame of its members. The payoffs for staying out are arbitrary.

Reference: Monderer & Shapley, *Potential Games* (1996), Theorem 6.1. There, the shares come from
an efficient solution, applied to the subgames of one game. -/
theorem isExactPotentialGame_participationGame_iff [CharZero K] {G : CoalitionalGame N K}
    {ψ : Finset N → N → K} (hψ : ∀ S, ∑ i ∈ S, ψ S i = G.worth S) (c : N → K) :
    (participationGame ψ c).IsExactPotentialGame ↔
      ∀ S, ∀ i ∈ S, ψ S i = G.shapleyValueOn S i := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    replace hΦ := isExactPotential_participationGame_iff.mp hΦ
    -- Corrected by the payoffs for staying out, the exact potential satisfies the condition
    -- that determines the Hart–Mas-Colell potential.
    let P (S : Finset N) : K :=
      Φ (fun j => decide (j ∈ S)) - Φ (fun j => decide (j ∈ (∅ : Finset N))) + ∑ j ∈ S, c j
    have hP (S : Finset N) (i : N) (hi : i ∈ S) : P S - P (S.erase i) = ψ S i := by
      simp only [P]
      rw [← Finset.add_sum_erase S c hi]
      linear_combination hΦ S i hi
    have hPG (S : Finset N) : P S = G.hartMasColellPotential S :=
      eq_hartMasColellPotential (by simp [P]) fun B _ => by
        rw [Finset.sum_congr rfl (hP B), hψ]
    intro S i hi
    rw [← hP S i hi, hPG, hPG, hartMasColellPotential_sub_erase_eq_shapleyValueOn]
  · intro h
    refine ⟨fun σ : N → Bool => G.hartMasColellPotential {j | σ j} - ∑ j with σ j, c j,
      isExactPotential_participationGame_iff.mpr fun S i hi => ?_⟩
    have hS (T : Finset N) : ({j | decide (j ∈ T) = true} : Finset N) = T := by ext; simp
    simp only [hS]
    rw [h S i hi, ← hartMasColellPotential_sub_erase_eq_shapleyValueOn,
      ← Finset.add_sum_erase S c hi]
    ring

end CoalitionalGame

end

end GameTheoryLib
