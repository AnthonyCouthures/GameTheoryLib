module

public import GameTheoryLib.NormalForm.Improvement
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Order.Fin.Basic

/-!
# Potential games and improvement convergence

A potential assigns a single value to each profile: exactness matches unilateral
payoff differences, ordinality matches strict gains, and convergence needs only
strict increase along improvement edges. On a finite profile space this bounds
the number of moves even when players choose improvements in an arbitrary order.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U V : Type*} [DecidableEq N]

section Defs

variable (G : StrategicGame N U)

/-- Every unilateral payoff change equals the change in the potential.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, equation (2.2) with unit weights. -/
def IsExactPotential [AddGroup U] (Φ : G.Profile → U) : Prop :=
  ∀ (σ : G.Profile) (i : N) (a : G.strategy i),
    Φ (deviate σ i a) - Φ σ = G.payoff (deviate σ i a) i - G.payoff σ i

/-- An exact potential game admits a potential on its payoff scale. -/
def IsExactPotentialGame [AddGroup U] : Prop :=
  ∃ Φ, G.IsExactPotential Φ

/-- A unilateral deviation raises the player's payoff exactly when it raises
the potential. The two quantities may use different scales.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, equation (2.1). -/
def IsOrdinalPotential [LT U] [LT V] (Φ : G.Profile → V) : Prop :=
  ∀ (σ : G.Profile) (i : N) (a : G.strategy i),
    G.payoff σ i < G.payoff (deviate σ i a) i ↔ Φ σ < Φ (deviate σ i a)

/-- An ordinal potential game admits an ordinal potential with values in `V`. -/
def IsOrdinalPotentialGame [LT U] (V : Type*) [LT V] : Prop :=
  ∃ Φ : G.Profile → V, G.IsOrdinalPotential Φ

/-- A generalized ordinal potential strictly increases along every improvement
edge. It may also increase on a move that leaves the deviator indifferent.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, equation (2.3). -/
def IsGeneralizedOrdinalPotential [LT U] [LT V] (Φ : G.Profile → V) : Prop :=
  ∀ ⦃σ τ⦄, G.Improves σ τ → Φ σ < Φ τ

end Defs

variable {G : StrategicGame N U}

/-- Equal payoff and potential differences have the same strict sign. -/
theorem IsExactPotential.isOrdinalPotential [AddGroup U] [LT U] [AddRightStrictMono U]
    {Φ : G.Profile → U} (hΦ : G.IsExactPotential Φ) : G.IsOrdinalPotential Φ := by
  intro σ i a
  rw [← sub_pos, ← hΦ σ i a, sub_pos]

/-- An exact potential also witnesses that the game is ordinal on its payoff scale. -/
theorem IsExactPotentialGame.isOrdinalPotentialGame [AddGroup U] [LT U] [AddRightStrictMono U]
    (h : G.IsExactPotentialGame) : G.IsOrdinalPotentialGame U := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Φ, hΦ.isOrdinalPotential⟩

/-- An ordinal potential increases on all strict improvement edges. -/
theorem IsOrdinalPotential.isGeneralizedOrdinalPotential [LT U] [LT V]
    {Φ : G.Profile → V} (hΦ : G.IsOrdinalPotential Φ) : G.IsGeneralizedOrdinalPotential Φ := by
  rintro σ τ ⟨i, a, rfl, h⟩
  exact (hΦ σ i a).mp h

/-- Pure Nash equilibria are precisely the unilateral maxima of an ordinal potential.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 2.1. -/
theorem IsOrdinalPotential.isNashEquilibrium_iff [LinearOrder U] [LinearOrder V]
    {Φ : G.Profile → V} (hΦ : G.IsOrdinalPotential Φ) (σ : G.Profile) :
    G.IsNashEquilibrium σ ↔ ∀ i (a : G.strategy i), Φ (deviate σ i a) ≤ Φ σ := by
  simp only [IsNashEquilibrium, ← not_lt, hΦ σ]

variable [Preorder V] {Φ : G.Profile → V} [Finite G.Profile]

/-- A path of `n` strict improvements visits `n + 1` distinct profiles.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, Lemmas 2.3 and 2.5. -/
theorem IsGeneralizedOrdinalPotential.length_lt_card [LT U]
    (hΦ : G.IsGeneralizedOrdinalPotential Φ) {n : ℕ} (p : Fin (n + 1) → G.Profile)
    (hp : ∀ i : Fin n, G.Improves (p i.castSucc) (p i.succ)) : n < Nat.card G.Profile := by
  have h : StrictMono (Φ ∘ p) := Fin.strictMono_iff_lt_succ.mpr fun i => hΦ (hp i)
  have hcard := Nat.card_le_card_of_injective p h.injective.of_comp
  rw [Nat.card_fin] at hcard
  exact hcard

/-- There is no infinite path consisting entirely of strict improvements.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, Lemma 2.5, which also has
the converse. -/
theorem IsGeneralizedOrdinalPotential.no_infinite_improvement_path [LT U]
    (hΦ : G.IsGeneralizedOrdinalPotential Φ) :
    ¬ ∃ p : ℕ → G.Profile, ∀ n, G.Improves (p n) (p (n + 1)) := by
  rintro ⟨p, hp⟩
  exact lt_irrefl _ (hΦ.length_lt_card (n := Nat.card G.Profile) (fun i => p i) fun i => hp i)

variable [LinearOrder U]

/-- Every maximal improvement path reaches a pure Nash equilibrium in fewer
moves than there are profiles and remains there.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, Lemma 2.5 and the remark after
Lemma 2.3. -/
theorem IsGeneralizedOrdinalPotential.converges (hΦ : G.IsGeneralizedOrdinalPotential Φ)
    {p : ℕ → G.Profile} (hp : G.IsMaximalImprovementPath p) :
    ∃ n < Nat.card G.Profile, G.IsNashEquilibrium (p n) ∧ ∀ m ≥ n, p m = p n := by
  obtain ⟨n, hn, hstop⟩ : ∃ n < Nat.card G.Profile, ¬ G.Improves (p n) (p (n + 1)) := by
    by_contra! h
    exact lt_irrefl _ (hΦ.length_lt_card (n := Nat.card G.Profile) (fun i => p i)
      fun i => h i i.isLt)
  have h := ((hp n).resolve_left hstop).1
  refine ⟨n, hn, isNashEquilibrium_iff_no_improvement.mpr h, ?_⟩
  intro m hm
  induction hm with
  | refl => rfl
  | @step m _ ih =>
    have hstep := hp m
    rw [ih] at hstep
    exact (hstep.resolve_left fun he => h ⟨_, he⟩).2

/-- A nonempty finite profile space and a generalized ordinal potential
guarantee a pure Nash equilibrium.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, Corollary 2.2 and Lemma 2.5. -/
theorem IsGeneralizedOrdinalPotential.exists_isNashEquilibrium [Nonempty G.Profile]
    (hΦ : G.IsGeneralizedOrdinalPotential Φ) : ∃ σ, G.IsNashEquilibrium σ := by
  obtain ⟨σ⟩ := ‹Nonempty G.Profile›
  obtain ⟨p, _, hp⟩ := G.exists_maximalImprovementPath σ
  obtain ⟨n, _, hn, _⟩ := hΦ.converges hp
  exact ⟨p n, hn⟩

end

end GameTheoryLib.StrategicGame
