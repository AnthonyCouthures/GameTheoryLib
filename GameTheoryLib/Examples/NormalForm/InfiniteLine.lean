module

public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Algebra.Group.Int.Defs

import GameTheoryLib.NormalForm.Potential.Interaction
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Players on an infinite line

There is one player for every integer, and each pair of neighbours receives a common payoff that
depends on their two actions. If all players choose the same action, infinitely many pairs can
contribute, so the sum over all pairs does not exist. But each player belongs to two pairs, and the
game has an exact potential.

Ui, *A Shapley Value Representation of Potential Games* (February 1999 version), p. 15, says that
games with countably many players and local interactions do not have a potential. See
`plans/Ui00-errata.md`.
-/

namespace GameTheoryLib.Examples.InfiniteLine

public section

variable {A U : Type*} [AddCommGroup U]

/-- Player `i` receives `w` from the pair with the right neighbour `i + 1` and from the pair with
the left neighbour `i - 1`. -/
@[expose]
def game (w : A → A → U) : StrategicGame ℤ U where
  strategy _ := A
  payoff σ i := w (σ i) (σ (i + 1)) + w (σ (i - 1)) (σ i)

/-- The payoff of the set `S` if it is a pair of neighbours, and zero otherwise. -/
@[expose]
def pairTerm (w : A → A → U) (S : Finset ℤ) (σ : ℤ → A) : U :=
  ∑ k ∈ S, if S = {k, k + 1} then w (σ k) (σ (k + 1)) else 0

private theorem pair_inj {j k : ℤ} (h : ({j, j + 1} : Finset ℤ) = {k, k + 1}) : j = k := by
  have h₁ : j ∈ ({k, k + 1} : Finset ℤ) := h ▸ by simp
  have h₂ : k ∈ ({j, j + 1} : Finset ℤ) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  omega

/-- A pair of neighbours contributes its common payoff. -/
theorem pairTerm_pair (w : A → A → U) (k : ℤ) (σ : ℤ → A) :
    pairTerm w {k, k + 1} σ = w (σ k) (σ (k + 1)) := by
  rw [pairTerm, Finset.sum_eq_single_of_mem k (by simp)]
  · simp
  · exact fun j _ hj => ite_eq_right fun h => hj (pair_inj h).symm

/-- If all players choose an action `a` with `w a a ≠ 0`, infinitely many pairs contribute. -/
theorem infinite_pairTerm_ne_zero {w : A → A → U} {a : A} (ha : w a a ≠ 0) :
    {S | pairTerm w S (fun _ => a) ≠ 0}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℤ => ({k, k + 1} : Finset ℤ))
    (fun _ _ => pair_inj) fun k => by simpa [pairTerm_pair] using ha

/-- The game has an exact potential, although there are infinitely many players. -/
theorem isExactPotentialGame (w : A → A → U) : (game w).IsExactPotentialGame := by
  refine StrategicGame.isExactPotentialGame_of_interaction (G := game w) (Φ := pairTerm w)
    (I := fun i => {{i, i + 1}, {i - 1, i - 1 + 1}}) (fun S σ τ h => ?_) (fun i S hi hS => ?_)
    fun σ i => ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [h k (by simp [hk]), h (k + 1) (by simp [hk])]
    · rfl
  · refine funext fun σ => Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => hS ?_
    rw [hk, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [hk]
    · simp [hk]
  · rw [Finset.sum_pair fun h => by have := pair_inj h; omega]
    refine Eq.symm ((congrArg₂ (· + ·) (pairTerm_pair w i σ) (pairTerm_pair w (i - 1) σ)).trans ?_)
    rw [sub_add_cancel]
    rfl

end

end GameTheoryLib.Examples.InfiniteLine
