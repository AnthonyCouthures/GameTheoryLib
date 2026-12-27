module

public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation
public import Mathlib.Order.Basic

import Mathlib.Data.Set.Countable
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Extension.Linear

/-!
# Recognizing ordinal potential games

A weak improvement is a unilateral move that does not hurt the player who makes it.
An ordinal potential exists precisely when no path of weak improvements leads back
across a strict improvement. For countably many profiles the potential can take
rational or real values. For finitely many it can count the profiles from which a
path of weak improvements arrives.
-/

namespace GameTheoryLib.StrategicGame

universe u v w

@[expose] public section

variable {N : Type u} {U : Type w} [DecidableEq N]

/-- A single player can switch from `σ` to `τ` without losing payoff. -/
def WeaklyImproves [LE U] (G : StrategicGame.{u, w, v} N U) (σ τ : G.Profile) : Prop :=
  ∃ (i : N) (a : G.strategy i), τ = deviate σ i a ∧ G.payoff σ i ≤ G.payoff τ i

/-- No path of weak improvements returns from the end of a strict improvement to its
start. Equivalently, no cycle of weak improvements contains a strict one.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Definition 2.11. -/
def HasNoWeakImprovementCycle [Preorder U] (G : StrategicGame.{u, w, v} N U) : Prop :=
  ∀ σ τ, G.Improves σ τ → ¬ Relation.ReflTransGen G.WeaklyImproves τ σ

variable [LinearOrder U] {G : StrategicGame.{u, w, v} N U}

/-- A move that is not a strict improvement is undone by a weak improvement. -/
private theorem weaklyImproves_symm {σ : G.Profile} {i : N} {a : G.strategy i}
    (h : ¬ G.payoff σ i < G.payoff (deviate σ i a) i) : G.WeaklyImproves (deviate σ i a) σ :=
  ⟨i, σ i, by rw [deviate, deviate, Function.update_idem, Function.update_eq_self], not_lt.mp h⟩

/-- An ordinal potential never decreases along a path of weak improvements. -/
theorem IsOrdinalPotential.le_of_reflTransGen {V : Type*} [LinearOrder V] {Φ : G.Profile → V}
    (hΦ : G.IsOrdinalPotential Φ) {σ τ : G.Profile}
    (h : Relation.ReflTransGen G.WeaklyImproves σ τ) : Φ σ ≤ Φ τ := by
  induction h with
  | refl => exact le_rfl
  | @tail ρ _ _ hstep ih =>
    obtain ⟨i, a, rfl, hle⟩ := hstep
    refine ih.trans (not_lt.mp fun hlt => hle.not_gt ?_)
    have hback := hΦ (deviate ρ i a) i (ρ i)
    rw [deviate, deviate, Function.update_idem, Function.update_eq_self] at hback
    exact hback.mpr hlt

/-- An ordinal potential rules out weak improvement cycles. -/
theorem IsOrdinalPotential.hasNoWeakImprovementCycle {V : Type*} [LinearOrder V]
    {Φ : G.Profile → V} (hΦ : G.IsOrdinalPotential Φ) : G.HasNoWeakImprovementCycle :=
  fun _ _ h hback => (hΦ.isGeneralizedOrdinalPotential h).not_ge (hΦ.le_of_reflTransGen hback)

/-- A function that does not decrease along weak improvement paths, and increases
strictly when there is no way back, is an ordinal potential. -/
private theorem isOrdinalPotential_of_path {V : Type*} [Preorder V] {Φ : G.Profile → V}
    (hG : G.HasNoWeakImprovementCycle)
    (hmono : ∀ {σ τ}, Relation.ReflTransGen G.WeaklyImproves σ τ → Φ σ ≤ Φ τ)
    (hstrict : ∀ {σ τ}, Relation.ReflTransGen G.WeaklyImproves σ τ →
      ¬ Relation.ReflTransGen G.WeaklyImproves τ σ → Φ σ < Φ τ) : G.IsOrdinalPotential Φ := by
  intro σ i a
  constructor
  · intro h
    exact hstrict (.single ⟨i, a, rfl, h.le⟩) (hG _ _ ⟨i, a, rfl, h⟩)
  · intro h
    by_contra hn
    exact (hmono (.single (weaklyImproves_symm hn))).not_gt h

/-- For arbitrary player and action sets, a game has an ordinal potential with values
in some linear order if and only if it has no weak improvement cycle.

Reference: Voorneveld & Norde, *A Characterization of Ordinal Potential Games* (1997),
Theorem 3.1. There the potential is real-valued, which needs a second condition on the
order of the profiles. -/
theorem exists_isOrdinalPotentialGame_iff :
    (∃ (V : Type (max u v)) (_ : LinearOrder V), G.IsOrdinalPotentialGame V) ↔
      G.HasNoWeakImprovementCycle := by
  constructor
  · rintro ⟨V, _, Φ, hΦ⟩
    exact hΦ.hasNoWeakImprovementCycle
  · intro hG
    let _ : Preorder G.Profile :=
      { le := Relation.ReflTransGen G.WeaklyImproves
        le_refl := fun _ => .refl
        le_trans := fun _ _ _ => .trans }
    let Φ (σ : G.Profile) : LinearExtension (Antisymmetrization G.Profile (· ≤ ·)) :=
      toLinearExtension (toAntisymmetrization (· ≤ ·) σ)
    have hmono {σ τ : G.Profile} (h : σ ≤ τ) : Φ σ ≤ Φ τ :=
      toLinearExtension.monotone (toAntisymmetrization_mono h)
    refine ⟨_, inferInstance, Φ, isOrdinalPotential_of_path hG hmono fun {σ τ} h hback =>
      (hmono h).lt_of_ne fun he => hback ?_⟩
    have he : toAntisymmetrization (· ≤ ·) σ = toAntisymmetrization (· ≤ ·) τ := he
    exact (Quotient.exact he).2

/-- With countably many profiles, a game has an ordinal potential with values in a
given nontrivial dense linear order, such as `ℚ` or `ℝ`, if and only if it has no weak
improvement cycle.

Reference: Voorneveld & Norde, *A Characterization of Ordinal Potential Games* (1997),
Theorem 4.1; Lã, Chew & Soong, *Potential Game Theory* (2016), Corollary 2.5. -/
theorem isOrdinalPotentialGame_iff_of_countable [Countable G.Profile] {V : Type*}
    [LinearOrder V] [DenselyOrdered V] [Nontrivial V] :
    G.IsOrdinalPotentialGame V ↔ G.HasNoWeakImprovementCycle := by
  constructor
  · rintro ⟨Φ, hΦ⟩
    exact hΦ.hasNoWeakImprovementCycle
  · intro hG
    obtain ⟨W, _, Φ, hΦ⟩ := exists_isOrdinalPotentialGame_iff.mpr hG
    have : Countable (Set.range Φ) := (Set.countable_range Φ).to_subtype
    obtain ⟨f⟩ := Order.embedding_from_countable_to_dense (Set.range Φ) V
    refine ⟨fun σ => f ⟨Φ σ, σ, rfl⟩, fun σ i a => ?_⟩
    change _ ↔ f _ < f _
    rw [f.lt_iff_lt]
    exact hΦ σ i a

/-- With finitely many profiles and no weak improvement cycle, the number of profiles
from which a path of weak improvements arrives is an ordinal potential.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.11. -/
theorem HasNoWeakImprovementCycle.isOrdinalPotential_ncard [Finite G.Profile]
    (hG : G.HasNoWeakImprovementCycle) :
    G.IsOrdinalPotential fun σ => {ρ | Relation.ReflTransGen G.WeaklyImproves ρ σ}.ncard := by
  refine isOrdinalPotential_of_path hG
    (fun h => Set.ncard_le_ncard fun ρ hρ => Relation.ReflTransGen.trans hρ h)
    fun {σ τ} h hback => Set.ncard_lt_ncard ⟨fun ρ hρ => Relation.ReflTransGen.trans hρ h, ?_⟩
  exact fun hsub => hback (hsub (.refl : Relation.ReflTransGen G.WeaklyImproves τ τ))

end

end GameTheoryLib.StrategicGame
