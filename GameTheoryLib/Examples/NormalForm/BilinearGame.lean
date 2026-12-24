module

public import GameTheoryLib.NormalForm.Potential.CrossDerivative

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Ring

/-!
# Bilinear payoffs and symmetric influence

Every player picks a real number, and the payoff of player `i` is their number times a
weighted sum of all numbers. The cross-derivative of players `i` and `j` is the weight
between them. So the game has an exact potential exactly when the weights are symmetric.
-/

namespace GameTheoryLib.Examples.BilinearGame

@[expose] public section

open ContinuousLinearMap

variable {N : Type*} [Fintype N]

/-- Player `i` receives `x i * ∑ j, A i j * x j`. Every real number is allowed. -/
def game (A : N → N → ℝ) : ConstrainedGame N (fun _ => ℝ) ℝ where
  actions _ := Set.univ
  payoff x i := x i * ∑ j, A i j * x j

/-- The weighted sum in player `i`'s payoff, as a continuous linear map. -/
private noncomputable def influence (A : N → N → ℝ) (i : N) : (N → ℝ) →L[ℝ] ℝ :=
  ∑ j, A i j • proj j

private theorem influence_apply (A : N → N → ℝ) (i : N) (x : N → ℝ) :
    influence A i x = ∑ j, A i j * x j := by
  simp [influence]

private theorem payoff_eq (A : N → N → ℝ) (i : N) :
    (fun x => (game A).payoff x i) = fun x => x i * influence A i x := by
  funext x
  rw [influence_apply]
  rfl

private theorem fderiv_payoff (A : N → N → ℝ) (i : N) :
    (fderiv ℝ fun x => (game A).payoff x i) =
      fun x => x i • influence A i + influence A i x • proj (φ := fun _ : N => ℝ) i := by
  funext x
  rw [payoff_eq]
  exact ((proj (R := ℝ) (φ := fun _ : N => ℝ) i).hasFDerivAt.mul
    (influence A i).hasFDerivAt).fderiv

private theorem fderiv_fderiv_payoff [DecidableEq N] (A : N → N → ℝ) (i j : N) (x : N → ℝ)
    (a b : ℝ) : fderiv ℝ (fderiv ℝ fun x => (game A).payoff x i) x (Pi.single j b)
      (Pi.single i a) = (Pi.single j b : N → ℝ) i * (A i i * a) + A i j * b * a := by
  have h : HasFDerivAt
      (fun x : N → ℝ => x i • influence A i + influence A i x • proj (φ := fun _ : N => ℝ) i)
      ((proj (φ := fun _ : N => ℝ) i).smulRight (influence A i) +
        (influence A i).smulRight (proj (φ := fun _ : N => ℝ) i)) x :=
    ((proj (φ := fun _ : N => ℝ) i).smulRight (influence A i) +
      (influence A i).smulRight (proj (φ := fun _ : N => ℝ) i)).hasFDerivAt
  rw [fderiv_payoff, h.fderiv]
  rcases eq_or_ne i j with rfl | hij
  · simp [influence_apply, Pi.single_apply]
  · simp [influence_apply, Pi.single_apply, hij]

/-- A bilinear game has an exact potential if and only if any two players weigh each
other equally. -/
theorem isExactPotentialGame_iff [DecidableEq N] (A : N → N → ℝ) :
    (game A).toStrategicGame.IsExactPotentialGame ↔ ∀ i j, A i j = A j i := by
  rw [ConstrainedGame.isExactPotentialGame_iff_cross_derivatives (fun _ => convex_univ)
    (fun _ => isOpen_univ) fun i => by
      rw [payoff_eq]
      exact ((proj (R := ℝ) (φ := fun _ : N => ℝ) i).contDiff.mul
        (influence A i).contDiff).contDiffOn]
  simp only [fderiv_fderiv_payoff]
  constructor
  · intro h i j
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simpa [hij, hij.symm] using h 0 (fun _ _ => trivial) i j 1 1
  · intro h x _ i j a b
    rcases eq_or_ne i j with rfl | hij
    · simp only [Pi.single_eq_same]
      ring
    · rw [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, h i j]
      ring

end

end GameTheoryLib.Examples.BilinearGame
