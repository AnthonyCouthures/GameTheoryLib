module

public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Relation

import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Monotone.Basic

/-!
# Best-response and pseudo-potentials

A best-response potential has the same maximizers as each player's payoff when that
player alone moves. A pseudo-potential only needs each of its own maximizers to be a
best response. Both locate pure equilibria. Best-response play stops in a finite game
with a best-response potential. With a pseudo-potential it can cycle, and it stops when
players move to maximizers of the pseudo-potential.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U V : Type*} [DecidableEq N]

section Defs

variable (G : StrategicGame N U)

/-- An action is a best response exactly when it maximizes `Φ` against the same
actions of the other players.

Reference: Voorneveld, *Best-Response Potential Games* (2000), Definition 2.1. -/
def IsBestResponsePotential [LE U] [LE V] (Φ : G.Profile → V) : Prop :=
  ∀ (σ : G.Profile) (i : N) (a : G.strategy i),
    G.IsBestResponse σ i a ↔ ∀ b, Φ (deviate σ i b) ≤ Φ (deviate σ i a)

/-- An action that maximizes `Φ` against the other players' actions is a best response.
There can be other best responses. Where `Φ` has no maximum, this says nothing.

Reference: Dubey, Haimanko & Zapechelnyuk, *Strategic Complements and Substitutes, and
Potential Games* (2006), §3, equation (2), which also requires `Φ` to be continuous. -/
def IsPseudoPotential [LE U] [LE V] (Φ : G.Profile → V) : Prop :=
  ∀ (σ : G.Profile) (i : N) (a : G.strategy i),
    (∀ b, Φ (deviate σ i b) ≤ Φ (deviate σ i a)) → G.IsBestResponse σ i a

/-- A single player whose action is not a best response switches to one. -/
def BestResponds [LE U] (σ τ : G.Profile) : Prop :=
  ∃ (i : N) (a : G.strategy i),
    τ = deviate σ i a ∧ G.IsBestResponse σ i a ∧ ¬ G.IsBestResponse σ i (σ i)

end Defs

variable {G : StrategicGame N U} {Φ : G.Profile → V}

/-- Best responses only depend on the other players' actions. -/
private theorem isBestResponse_deviate [LE U] {σ : G.Profile} {i : N} (a b : G.strategy i) :
    G.IsBestResponse (deviate σ i a) i b ↔ G.IsBestResponse σ i b := by
  simp only [IsBestResponse, deviate, Function.update_idem]

/-- Every ordinal potential is a best-response potential.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Lemma 2.2. -/
theorem IsOrdinalPotential.isBestResponsePotential [LinearOrder U] [LinearOrder V]
    (hΦ : G.IsOrdinalPotential Φ) : G.IsBestResponsePotential Φ := by
  intro σ i a
  refine forall_congr' fun b => ?_
  have h := hΦ (deviate σ i a) i b
  rw [deviate, deviate, Function.update_idem] at h
  exact not_lt.symm.trans ((not_congr h).trans not_lt)

/-- Every best-response potential is a pseudo-potential. -/
theorem IsBestResponsePotential.isPseudoPotential [LE U] [LE V]
    (hΦ : G.IsBestResponsePotential Φ) : G.IsPseudoPotential Φ :=
  fun σ i a => (hΦ σ i a).mpr

/-- Every generalized ordinal potential is a pseudo-potential.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.1, one of the
inclusions. -/
theorem IsGeneralizedOrdinalPotential.isPseudoPotential [LinearOrder U] [Preorder V]
    (hΦ : G.IsGeneralizedOrdinalPotential Φ) : G.IsPseudoPotential Φ := by
  intro σ i a ha b
  by_contra! h
  refine (hΦ ⟨i, b, ?_, h⟩).not_ge (ha b)
  rw [deviate, deviate, deviate, Function.update_idem]

/-- Pure Nash equilibria are precisely the unilateral maxima of a best-response
potential.

Reference: Voorneveld, *Best-Response Potential Games* (2000), Proposition 2.2. -/
theorem IsBestResponsePotential.isNashEquilibrium_iff [LE U] [LE V]
    (hΦ : G.IsBestResponsePotential Φ) (σ : G.Profile) :
    G.IsNashEquilibrium σ ↔ ∀ i (a : G.strategy i), Φ (deviate σ i a) ≤ Φ σ := by
  rw [isNashEquilibrium_iff_isBestResponse]
  refine forall_congr' fun i => ?_
  rw [hΦ σ i, deviate_eq_self]

/-- A unilateral maximum of a pseudo-potential is a pure Nash equilibrium.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.4. -/
theorem IsPseudoPotential.isNashEquilibrium [LE U] [LE V] (hΦ : G.IsPseudoPotential Φ)
    {σ : G.Profile} (hσ : ∀ i (a : G.strategy i), Φ (deviate σ i a) ≤ Φ σ) :
    G.IsNashEquilibrium σ := by
  rw [isNashEquilibrium_iff_isBestResponse]
  intro i
  refine hΦ σ i (σ i) ?_
  rw [deviate_eq_self]
  exact hσ i

/-- A finite game with a pseudo-potential has a pure Nash equilibrium.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Corollary 2.2, finite case. -/
theorem IsPseudoPotential.exists_isNashEquilibrium [LE U] [LinearOrder V] [Finite G.Profile]
    [Nonempty G.Profile] (hΦ : G.IsPseudoPotential Φ) : ∃ σ, G.IsNashEquilibrium σ := by
  obtain ⟨σ, hσ⟩ := Finite.exists_max Φ
  exact ⟨σ, hΦ.isNashEquilibrium fun _ _ => hσ _⟩

/-- With finitely many actions and at most one best response in every situation, a
pseudo-potential is a best-response potential.

Reference: Dubey, Haimanko & Zapechelnyuk, *Strategic Complements and Substitutes, and
Potential Games* (2006), Remark 1. -/
theorem IsPseudoPotential.isBestResponsePotential [LE U] [LinearOrder V]
    [∀ i, Finite (G.strategy i)] (hΦ : G.IsPseudoPotential Φ)
    (huniq : ∀ σ i (a b : G.strategy i),
      G.IsBestResponse σ i a → G.IsBestResponse σ i b → a = b) :
    G.IsBestResponsePotential Φ := by
  intro σ i a
  refine ⟨fun ha => ?_, hΦ σ i a⟩
  have : Nonempty (G.strategy i) := ⟨a⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => Φ (deviate σ i b)
  rwa [huniq σ i a b ha (hΦ σ i b hb)]

/-- In a finite game with a pseudo-potential, play stops if every mover leaves an action
that is not a best response for a maximizer of the pseudo-potential.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.8, restricted to
these best responses. -/
theorem IsPseudoPotential.no_infinite_path [LE U] [LinearOrder V] [Finite G.Profile]
    (hΦ : G.IsPseudoPotential Φ) :
    ¬ ∃ p : ℕ → G.Profile, ∀ n, ∃ (i : N) (a : G.strategy i), p (n + 1) = deviate (p n) i a ∧
      (∀ b, Φ (deviate (p n) i b) ≤ Φ (deviate (p n) i a)) ∧
        ¬ G.IsBestResponse (p n) i (p n i) := by
  rintro ⟨p, hp⟩
  have hmono : StrictMono (Φ ∘ p) := strictMono_nat_of_lt_succ fun n => by
    obtain ⟨i, a, hstep, ha, hn⟩ := hp n
    simp only [Function.comp_apply, hstep]
    by_contra! h
    refine hn (hΦ _ i _ fun b => ?_)
    rw [deviate_eq_self]
    exact (ha b).trans h
  exact not_injective_infinite_finite p hmono.injective.of_comp

/-- In a finite game with a best-response potential, best-response play stops.

Reference: Voorneveld, *Best-Response Potential Games* (2000), a consequence of
Theorem 3.1, which excludes best-response cycles. The converse in that theorem is not proved
here. It needs the assumption that best responses exist, see
`Examples/NormalForm/NoBestReply.lean`. -/
theorem IsBestResponsePotential.no_infinite_best_response_path [LE U] [LinearOrder V]
    [Finite G.Profile] (hΦ : G.IsBestResponsePotential Φ) :
    ¬ ∃ p : ℕ → G.Profile, ∀ n, G.BestResponds (p n) (p (n + 1)) := by
  rintro ⟨p, hp⟩
  refine hΦ.isPseudoPotential.no_infinite_path ⟨p, fun n => ?_⟩
  obtain ⟨i, a, hstep, ha, hn⟩ := hp n
  exact ⟨i, a, hstep, (hΦ _ i a).mp ha, hn⟩

/-- In a finite game without a best-response cycle, the number of profiles from which
best-response play arrives is a pseudo-potential.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.13, with the
assumption that best-response play has no cycle. -/
theorem isPseudoPotential_ncard [LinearOrder U] [Finite G.Profile]
    (hG : ∀ σ, ¬ Relation.TransGen G.BestResponds σ σ) :
    G.IsPseudoPotential fun σ => {ρ | Relation.ReflTransGen G.BestResponds ρ σ}.ncard := by
  intro σ i a ha
  by_contra hn
  have : Finite (G.strategy i) := .of_injective _ (Function.update_injective σ i)
  have : Nonempty (G.strategy i) := ⟨a⟩
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => G.payoff (deviate σ i b) i
  have hstep : G.BestResponds (deviate σ i a) (deviate σ i b) := by
    refine ⟨i, b, ?_, (isBestResponse_deviate a b).mpr hb, ?_⟩
    · rw [deviate, deviate, deviate, Function.update_idem]
    · rwa [deviate_self, isBestResponse_deviate]
  refine (ha b).not_gt (Set.ncard_lt_ncard ⟨fun ρ hρ => hρ.tail hstep, fun hsub => ?_⟩)
  have hback : Relation.ReflTransGen G.BestResponds (deviate σ i b) (deviate σ i a) :=
    hsub (.refl : Relation.ReflTransGen G.BestResponds _ _)
  exact hG _ (Relation.TransGen.head' hstep hback)

end

end GameTheoryLib.StrategicGame
