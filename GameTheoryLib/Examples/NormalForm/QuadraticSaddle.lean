module

public import GameTheoryLib.NormalForm.ZeroSum.StateQuadratic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar quadratic game with cross term and unboundedness threshold

Unconstrained scalar zero-sum game on `ℝ × ℝ` with cost
`c_γ(u, w) = (x + u + w)² + ρ u² - γ² w²` for fixed `ρ > 0` and state `x ∈ ℝ`.

For `γ² > 1`, the game is strictly convex–concave and `StateQuadraticGame`
yields the unique linear-feedback saddle point and quadratic value. At the
singular boundary `γ² = 1`, the disturbance quadratic term vanishes so the cost
is affine in `w`, yet `(-x, ρ x)` remains the unique saddle point with value
`ρ x²`. For `γ² < 1`, the cost is unbounded above in `w` for every fixed `u`,
ruling out every saddle point (compare `Examples.QuadraticMinimax` on the
compact box `[-1, 1]²`).
-/

namespace GameTheoryLib.Examples.QuadraticSaddle

@[expose] public section

open Matrix ZeroSumGame

/-- The unconstrained scalar zero-sum game with cost `(x + u + w)² + ρ u² - γ² w²`. -/
def game (ρ γ x : ℝ) : ZeroSumGame ℝ ℝ ℝ where
  cost u w := (x + u + w) ^ 2 + ρ * u ^ 2 - γ ^ 2 * w ^ 2

/-- The 1×1 state-parameterized quadratic representation of `game ρ γ x` on `Unit → ℝ`. -/
def stateGame (ρ γ : ℝ) : StateQuadraticGame Unit Unit Unit where
  rowQuad := diagonal fun _ => 1 + ρ
  colQuad := diagonal fun _ => γ ^ 2 - 1
  cross := diagonal fun _ => 1
  rowState := diagonal fun _ => 1
  colState := diagonal fun _ => 1
  stateQuad := diagonal fun _ => 1

/-- Minimizer's closed-form saddle action `u⋆ = -γ² / (γ² (1 + ρ) - ρ) * x` for `γ² > 1`. -/
noncomputable def uStar (ρ γ x : ℝ) : ℝ :=
  -(γ ^ 2) / (γ ^ 2 * (1 + ρ) - ρ) * x

/-- Maximizer's closed-form saddle action `w⋆ = ρ / (γ² (1 + ρ) - ρ) * x` for `γ² > 1`. -/
noncomputable def wStar (ρ γ x : ℝ) : ℝ :=
  ρ / (γ ^ 2 * (1 + ρ) - ρ) * x

/-- The `1 × 1` `StateQuadraticGame` cost agrees with the scalar game cost. -/
theorem stateGame_cost (ρ γ x u w : ℝ) :
    ((stateGame ρ γ).atState (fun _ => x)).cost (fun _ => u) (fun _ => w) =
      (game ρ γ x).cost u w := by
  simp only [StateQuadraticGame.atState, QuadraticGame.cost, stateGame, game,
    dotProduct, mulVec, diagonal_apply, Fintype.sum_unique, ↓reduceIte]
  ring

/-- Saddle points of the scalar game coincide with saddle points of its `1 × 1`
matrix representation. -/
theorem isSaddlePoint_iff_stateGame (ρ γ x u w : ℝ) :
    (game ρ γ x).IsSaddlePoint u w ↔
      ((stateGame ρ γ).atState (fun _ => x)).toZeroSumGame.IsSaddlePoint
        (fun _ => u) (fun _ => w) := by
  constructor
  · intro h u' w'
    have hu' : u' = fun _ => u' () := funext fun () => rfl
    have hw' : w' = fun _ => w' () := funext fun () => rfl
    rw [QuadraticGame.toZeroSumGame_cost, hu', hw', stateGame_cost, stateGame_cost]
    exact h (u' ()) (w' ())
  · intro h u' w'
    have h' := h (fun _ => u') (fun _ => w')
    simpa only [QuadraticGame.toZeroSumGame_cost, stateGame_cost] using h'

private theorem denom_pos {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ ^ 2) :
    0 < γ ^ 2 * (1 + ρ) - ρ := by
  nlinarith

private theorem posDef_unit {a : ℝ} (ha : 0 < a) :
    (diagonal fun _ : Unit => a).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (isSymm_diagonal _))
    fun v hv => ?_
  have hv0 : v () ≠ 0 := fun h => hv (funext fun () => h)
  simp only [star_trivial, dotProduct, mulVec, diagonal_apply, Fintype.sum_unique, ↓reduceIte]
  nlinarith [sq_pos_of_ne_zero hv0]

private theorem posSemidef_unit {a : ℝ} (ha : 0 ≤ a) :
    (diagonal fun _ : Unit => a).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_diagonal _)) fun v => ?_
  simp only [star_trivial, dotProduct, mulVec, diagonal_apply, Fintype.sum_unique, ↓reduceIte]
  nlinarith [sq_nonneg (v ())]

private theorem rowQuad_posDef {ρ γ : ℝ} (hρ : 0 < ρ) :
    (stateGame ρ γ).rowQuad.PosDef :=
  posDef_unit (by linarith)

private theorem colQuad_posDef {ρ γ : ℝ} (hγ : 1 < γ ^ 2) :
    (stateGame ρ γ).colQuad.PosDef :=
  posDef_unit (by linarith)

private theorem stationarity_uStar_wStar {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ ^ 2) (x : ℝ) :
    ((stateGame ρ γ).atState (fun _ => x)).rowQuad *ᵥ (fun _ => uStar ρ γ x) +
        ((stateGame ρ γ).atState (fun _ => x)).cross *ᵥ (fun _ => wStar ρ γ x) +
        ((stateGame ρ γ).atState (fun _ => x)).rowLin = 0 ∧
      ((stateGame ρ γ).atState (fun _ => x)).crossᵀ *ᵥ (fun _ => uStar ρ γ x) -
        ((stateGame ρ γ).atState (fun _ => x)).colQuad *ᵥ (fun _ => wStar ρ γ x) +
        ((stateGame ρ γ).atState (fun _ => x)).colLin = 0 := by
  have hd : γ ^ 2 * (1 + ρ) - ρ ≠ 0 := (denom_pos hρ hγ).ne'
  constructor <;> ext ⟨⟩ <;>
    simp only [StateQuadraticGame.atState, stateGame, uStar, wStar, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply, mulVec, dotProduct, transpose_apply, diagonal_apply, Fintype.sum_unique,
      ↓reduceIte]
  · set D := γ ^ 2 * (1 + ρ) - ρ
    have hD : D ≠ 0 := hd
    field_simp [hD]
    simp only [D]
    ring
  · set D := γ ^ 2 * (1 + ρ) - ρ
    have hD : D ≠ 0 := hd
    field_simp [hD]
    simp only [D]
    ring

/-- For `ρ > 0` and `γ² > 1`, `(uStar ρ γ x, wStar ρ γ x)` is the unique pure
saddle point of `game ρ γ x`, obtained from `StateQuadraticGame`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem isSaddlePoint_iff_of_one_lt_sq {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ ^ 2)
    (x u w : ℝ) :
    (game ρ γ x).IsSaddlePoint u w ↔ u = uStar ρ γ x ∧ w = wStar ρ γ x := by
  have hR := rowQuad_posDef (γ := γ) hρ
  have hS := colQuad_posDef (ρ := ρ) hγ
  have hsol := (((stateGame ρ γ).atState (fun _ => x)).stationarity_iff hR hS
    (fun _ => uStar ρ γ x) (fun _ => wStar ρ γ x)).mp (stationarity_uStar_wStar hρ hγ x)
  rw [isSaddlePoint_iff_stateGame,
    ((stateGame ρ γ).atState (fun _ => x)).isSaddlePoint_iff hR hS, ← hsol.1, ← hsol.2]
  simp [funext_iff]

/-- For `ρ > 0` and `γ² > 1`, the scalar game has a unique pure saddle point. -/
theorem existsUnique_saddle_of_one_lt_sq {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ ^ 2) (x : ℝ) :
    ∃! p : ℝ × ℝ, (game ρ γ x).IsSaddlePoint p.1 p.2 := by
  refine ⟨(uStar ρ γ x, wStar ρ γ x),
    (isSaddlePoint_iff_of_one_lt_sq hρ hγ x _ _).mpr ⟨rfl, rfl⟩, ?_⟩
  rintro ⟨u, w⟩ h
  obtain ⟨rfl, rfl⟩ := (isSaddlePoint_iff_of_one_lt_sq hρ hγ x u w).mp h
  rfl

/-- For `ρ > 0` and `γ² > 1`, the saddle value equals `ρ γ² / (γ² (1 + ρ) - ρ) * x²`,
matching the quadratic value form of `StateQuadraticGame`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), ch. 2. -/
theorem cost_saddle_of_one_lt_sq {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ ^ 2) (x : ℝ) :
    (game ρ γ x).cost (uStar ρ γ x) (wStar ρ γ x) =
      ρ * γ ^ 2 / (γ ^ 2 * (1 + ρ) - ρ) * x ^ 2 := by
  have hd : γ ^ 2 * (1 + ρ) - ρ ≠ 0 := (denom_pos hρ hγ).ne'
  obtain ⟨hu, hw⟩ := stationarity_uStar_wStar hρ hγ x
  rw [← stateGame_cost, ((stateGame ρ γ).atState (fun _ => x)).cost_eq_of_stationarity hu hw]
  simp only [StateQuadraticGame.atState, stateGame, uStar, wStar, dotProduct, mulVec,
    diagonal_apply, Fintype.sum_unique, ↓reduceIte]
  set D := γ ^ 2 * (1 + ρ) - ρ
  have hD : D ≠ 0 := hd
  field_simp [hD]
  simp only [D]
  ring

/-- For `ρ > 0` and `γ² > 1`, the `1 × 1` `StateQuadraticGame` value matrix has
entry `ρ γ² / (γ² (1 + ρ) - ρ)`. -/
theorem valueMatrix_apply_of_one_lt_sq {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 1 < γ ^ 2) :
    (stateGame ρ γ).valueMatrix () () = ρ * γ ^ 2 / (γ ^ 2 * (1 + ρ) - ρ) := by
  have hR := rowQuad_posDef (γ := γ) hρ
  have hS := colQuad_posDef (ρ := ρ) hγ
  have hsol := (((stateGame ρ γ).atState (fun _ => 1)).stationarity_iff hR hS
    (fun _ => uStar ρ γ 1) (fun _ => wStar ρ γ 1)).mp (stationarity_uStar_wStar hρ hγ 1)
  have hval := (stateGame ρ γ).cost_gains_eq_dotProduct_valueMatrix hR hS (fun _ => 1)
  rw [← (stateGame ρ γ).atState_saddleRow, ← (stateGame ρ γ).atState_saddleCol,
    ← hsol.1, ← hsol.2, stateGame_cost, cost_saddle_of_one_lt_sq hρ hγ 1] at hval
  simpa only [dotProduct, mulVec, Fintype.sum_unique, one_pow, mul_one, one_mul] using hval.symm

/-- At the singular boundary `γ² = 1`, the cost is affine in `w`. -/
theorem cost_boundary_eq_affine {ρ γ : ℝ} (hγ : γ ^ 2 = 1) (x u w : ℝ) :
    (game ρ γ x).cost u w = (1 + ρ) * u ^ 2 + 2 * x * u + x ^ 2 + 2 * (x + u) * w := by
  simp only [game, hγ]
  ring

/-- At the singular boundary `γ² = 1`, `(-x, ρ x)` is the unique pure saddle point,
certified by the positive semidefinite stationarity characterization. -/
theorem isSaddlePoint_iff_of_sq_eq_one {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : γ ^ 2 = 1)
    (x u w : ℝ) :
    (game ρ γ x).IsSaddlePoint u w ↔ u = -x ∧ w = ρ * x := by
  have hR : ((stateGame ρ γ).atState (fun _ => x)).rowQuad.PosSemidef :=
    (rowQuad_posDef (γ := γ) hρ).posSemidef
  have hS : ((stateGame ρ γ).atState (fun _ => x)).colQuad.PosSemidef :=
    posSemidef_unit (by linarith)
  rw [isSaddlePoint_iff_stateGame,
    ((stateGame ρ γ).atState (fun _ => x)).isSaddlePoint_iff_stationarity hR hS]
  simp only [StateQuadraticGame.atState, stateGame, hγ, sub_self, funext_iff, Pi.add_apply,
    Pi.sub_apply, Pi.zero_apply, mulVec, dotProduct, transpose_apply, diagonal_apply,
    Fintype.sum_unique, ↓reduceIte]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := h1 ()
    have h2' := h2 ()
    have hu : u = -x := by linarith
    refine ⟨hu, ?_⟩
    rw [hu] at h1'
    linarith
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun _ => by ring, fun _ => by ring⟩

/-- At the singular boundary `γ² = 1`, `(-x, ρ x)` is a saddle point with value `ρ x²`. -/
theorem isSaddlePoint_boundary {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : γ ^ 2 = 1) (x : ℝ) :
    (game ρ γ x).IsSaddlePoint (-x) (ρ * x) :=
  (isSaddlePoint_iff_of_sq_eq_one hρ hγ x (-x) (ρ * x)).mpr ⟨rfl, rfl⟩

/-- At the singular boundary `γ² = 1`, the saddle value at `(-x, ρ x)` equals `ρ x²`. -/
theorem cost_boundary {ρ γ : ℝ} (hγ : γ ^ 2 = 1) (x : ℝ) :
    (game ρ γ x).cost (-x) (ρ * x) = ρ * x ^ 2 := by
  simp only [game, hγ]
  ring

/-- Below the threshold (`γ² < 1`), every row is unbounded above in `w`. -/
theorem not_bddAbove_of_sq_lt_one {ρ γ : ℝ} (hγ : γ ^ 2 < 1) (x u : ℝ) :
    ¬ BddAbove (Set.range ((game ρ γ x).cost u)) := by
  have hv : (fun _ : Unit => (1 : ℝ)) ⬝ᵥ
      ((stateGame ρ γ).atState (fun _ => x)).colQuad *ᵥ (fun _ : Unit => (1 : ℝ)) < 0 := by
    simp only [StateQuadraticGame.atState, stateGame, dotProduct, mulVec, diagonal_apply,
      Fintype.sum_unique, ↓reduceIte]
    linarith
  have hnb := ((stateGame ρ γ).atState (fun _ => x)).not_bddAbove_cost_of_colQuad_neg hv
    (fun _ => u)
  intro hbdd
  apply hnb
  rcases hbdd with ⟨B, hB⟩
  refine ⟨B, ?_⟩
  rintro _ ⟨w, rfl⟩
  have hw : w = fun _ => w () := funext fun () => rfl
  rw [hw, stateGame_cost]
  exact hB ⟨w (), rfl⟩

/-- Below the threshold (`γ² < 1`), the unconstrained scalar game has no pure saddle point. -/
theorem no_saddle_of_sq_lt_one {ρ γ : ℝ} (hγ : γ ^ 2 < 1) (x : ℝ) :
    ¬ ∃ u w, (game ρ γ x).IsSaddlePoint u w := by
  have hv : (fun _ : Unit => (1 : ℝ)) ⬝ᵥ
      ((stateGame ρ γ).atState (fun _ => x)).colQuad *ᵥ (fun _ : Unit => (1 : ℝ)) < 0 := by
    simp only [StateQuadraticGame.atState, stateGame, dotProduct, mulVec, diagonal_apply,
      Fintype.sum_unique, ↓reduceIte]
    linarith
  rintro ⟨u, w, h⟩
  exact ((stateGame ρ γ).atState (fun _ => x)).not_exists_isSaddlePoint_of_colQuad_neg hv
    ⟨fun _ => u, fun _ => w, (isSaddlePoint_iff_stateGame ρ γ x u w).mp h⟩

/-- For `ρ > 0` and any state `x`, the unconstrained scalar quadratic game admits a
pure saddle point if and only if `1 ≤ γ²`. -/
theorem exists_saddle_iff {ρ γ : ℝ} (hρ : 0 < ρ) (x : ℝ) :
    (∃ u w, (game ρ γ x).IsSaddlePoint u w) ↔ 1 ≤ γ ^ 2 := by
  constructor
  · intro hex
    by_contra hlt
    exact no_saddle_of_sq_lt_one (not_le.mp hlt) x hex
  · intro hge
    rcases eq_or_lt_of_le hge with heq | hlt
    · exact ⟨-x, ρ * x, isSaddlePoint_boundary hρ heq.symm x⟩
    · exact ⟨uStar ρ γ x, wStar ρ γ x,
        (isSaddlePoint_iff_of_one_lt_sq hρ hlt x _ _).mpr ⟨rfl, rfl⟩⟩

end

end GameTheoryLib.Examples.QuadraticSaddle
