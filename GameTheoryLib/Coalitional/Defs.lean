module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Empty

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Coalitional games

A coalitional game with transferable utility assigns a worth to every finite set of
players, and the members of a coalition can share its worth in any way. A higher
worth is better. A game of costs is modelled by its negative.

Players can form an infinite type. Games on the same players can be added and scaled,
and they inherit the module structure of their payoffs.
-/

namespace GameTheoryLib

@[expose] public section

/-- A game with transferable utility, in coalitional (characteristic function) form.
Coalitions are finite sets of players from `N`, and payoffs lie in `U`. Some authors, such as
Bondareva (1963), also ask that every worth lies between `0` and the worth of all players. No
such condition is assumed here.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 17.1. -/
structure CoalitionalGame (N U : Type*) [Zero U] where
  /-- What the members of a coalition can obtain together. Higher is better. -/
  worth : Finset N → U
  /-- The empty coalition is worth nothing. -/
  worth_empty : worth ∅ = 0

namespace CoalitionalGame

variable {N U R : Type*}

attribute [simp] worth_empty

/-- Two coalitional games are equal if every coalition has the same worth in both. -/
@[ext (iff := false)]
theorem ext [Zero U] {G H : CoalitionalGame N U} (h : ∀ S, G.worth S = H.worth S) : G = H := by
  cases G; cases H; cases funext h; rfl

/-- A coalitional game is determined by the worths of its coalitions. -/
theorem worth_injective [Zero U] :
    Function.Injective (worth : CoalitionalGame N U → Finset N → U) :=
  fun _ _ h => ext (congrFun h)

instance [Zero U] : Zero (CoalitionalGame N U) := ⟨⟨0, rfl⟩⟩

instance [AddZeroClass U] : Add (CoalitionalGame N U) :=
  ⟨fun G H => ⟨G.worth + H.worth, by simp⟩⟩

instance [Zero U] [SMulZeroClass R U] : SMul R (CoalitionalGame N U) :=
  ⟨fun c G => ⟨c • G.worth, by simp⟩⟩

instance [SubtractionMonoid U] : Neg (CoalitionalGame N U) :=
  ⟨fun G => ⟨-G.worth, by simp⟩⟩

instance [SubtractionMonoid U] : Sub (CoalitionalGame N U) :=
  ⟨fun G H => ⟨G.worth - H.worth, by simp⟩⟩

@[simp]
theorem worth_zero [Zero U] (S : Finset N) : (0 : CoalitionalGame N U).worth S = 0 := rfl

@[simp]
theorem worth_add [AddZeroClass U] (G H : CoalitionalGame N U) (S : Finset N) :
    (G + H).worth S = G.worth S + H.worth S := rfl

@[simp]
theorem worth_smul [Zero U] [SMulZeroClass R U] (c : R) (G : CoalitionalGame N U)
    (S : Finset N) : (c • G).worth S = c • G.worth S := rfl

@[simp]
theorem worth_neg [SubtractionMonoid U] (G : CoalitionalGame N U) (S : Finset N) :
    (-G).worth S = -G.worth S := rfl

@[simp]
theorem worth_sub [SubtractionMonoid U] (G H : CoalitionalGame N U) (S : Finset N) :
    (G - H).worth S = G.worth S - H.worth S := rfl

instance [AddCommMonoid U] : AddCommMonoid (CoalitionalGame N U) :=
  worth_injective.addCommMonoid worth rfl (fun _ _ => rfl) fun _ _ => rfl

@[simp]
theorem worth_sum [AddCommMonoid U] {ι : Type*} (s : Finset ι) (G : ι → CoalitionalGame N U)
    (S : Finset N) : (∑ k ∈ s, G k).worth S = ∑ k ∈ s, (G k).worth S :=
  map_sum (⟨⟨fun G => G.worth S, rfl⟩, fun _ _ => rfl⟩ : CoalitionalGame N U →+ U) G s

instance [AddCommGroup U] : AddCommGroup (CoalitionalGame N U) :=
  worth_injective.addCommGroup worth rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

instance [Semiring R] [AddCommMonoid U] [Module R U] : Module R (CoalitionalGame N U) :=
  worth_injective.module R ⟨⟨worth, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

end CoalitionalGame

end

end GameTheoryLib
