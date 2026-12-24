module

public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.Order.Module.Defs

import Mathlib.Algebra.GroupWithZero.Action.Units
import Mathlib.Algebra.Order.Group.Defs

/-!
# Weighted potentials

A weighted potential reproduces each player's payoff changes up to a factor that
depends on the player. Dividing each player's payoff by their weight turns it into an
exact potential. With positive weights it is an ordinal potential.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U R : Type*} [DecidableEq N]

/-- Every unilateral payoff change of player `i` equals `w i` times the change in the
potential.

Reference: Monderer & Shapley, *Potential Games* (1996), §2, equation (2.2), where the weights
are positive. -/
def IsWeightedPotential [AddGroup U] [SMul R U] (G : StrategicGame N U) (w : N → R)
    (Φ : G.Profile → U) : Prop :=
  ∀ (σ : G.Profile) (i : N) (a : G.strategy i),
    G.payoff (deviate σ i a) i - G.payoff σ i = w i • (Φ (deviate σ i a) - Φ σ)

variable {G : StrategicGame N U} {w : N → R} {Φ : G.Profile → U}

/-- Weighted potentials with unit weights are exact potentials. -/
theorem isWeightedPotential_one_iff [AddGroup U] [Monoid R] [MulAction R U] :
    G.IsWeightedPotential (fun _ => (1 : R)) Φ ↔ G.IsExactPotential Φ := by
  simp only [IsWeightedPotential, IsExactPotential, one_smul, eq_comm]

/-- For nonzero weights, a weighted potential is the same as an exact potential of the
game in which each player's payoff is divided by their weight.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Lemma 2.1. -/
theorem isWeightedPotential_iff_isExactPotential [AddGroup U] [GroupWithZero R]
    [DistribMulAction R U] (hw : ∀ i, w i ≠ 0) :
    G.IsWeightedPotential w Φ ↔
      (StrategicGame.mk G.strategy fun σ i => (w i)⁻¹ • G.payoff σ i).IsExactPotential Φ := by
  refine forall_congr' fun σ => forall_congr' fun i => forall_congr' fun a => ?_
  rw [← smul_sub, eq_comm, eq_inv_smul_iff₀ (hw i)]

/-- With positive weights, a weighted potential is an ordinal potential. -/
theorem IsWeightedPotential.isOrdinalPotential [AddCommGroup U] [PartialOrder U]
    [IsOrderedAddMonoid U] [Ring R] [PartialOrder R] [Module R U] [PosSMulStrictMono R U]
    [PosSMulReflectLT R U] (hΦ : G.IsWeightedPotential w Φ) (hw : ∀ i, 0 < w i) :
    G.IsOrdinalPotential Φ := by
  intro σ i a
  rw [← sub_pos, hΦ σ i a, smul_pos_iff_of_pos_left (hw i), sub_pos]

end

end GameTheoryLib.StrategicGame
