module

public import GameTheoryLib.Dynamic.Defs
public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Two-player linear-quadratic games

Two controllers act simultaneously on a common state. Each minimizes its own
cost, which may charge both controls. The row and column actions can have
different dimensions. We store the gains with the sign convention `uᵢ = -Kᵢ x`.
-/

namespace GameTheoryLib

public section

open Matrix TwoPlayer

universe u

/-- Linear dynamics and separate quadratic costs. The player argument of
each weight specifies who pays. The subscript on an effort weight specifies
whose action is charged.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Corollary 6.1 (homogeneous two-player case). -/
structure NashLQGame (T : ℕ) (n m p : Type*) where
  /-- Uncontrolled transition. -/
  A : Fin T → Matrix n n ℝ
  /-- Input matrix of the row player. -/
  B₁ : Fin T → Matrix n m ℝ
  /-- Input matrix of the column player. -/
  B₂ : Fin T → Matrix n p ℝ
  /-- State penalties, including the terminal weights. -/
  Q : Fin (T + 1) → TwoPlayer → Matrix n n ℝ
  /-- Weights on the row player's effort. -/
  R₁ : Fin T → TwoPlayer → Matrix m m ℝ
  /-- Weights on the column player's effort. -/
  R₂ : Fin T → TwoPlayer → Matrix p p ℝ

namespace NashLQGame

/-- Joint controls indexed by player, as required by the feedback Nash game. -/
abbrev Actions (m p : Type u) := ∀ i, TwoPlayerGame.action (m → ℝ) (p → ℝ) i

variable {T : ℕ} {n : Type*} {m p : Type u} (G : NashLQGame T n m p)
  [Fintype n] [Fintype m] [Fintype p]

/-- Simultaneous controls with a separate running and terminal cost for each player. -/
@[expose] def toDynamicGame : DynamicGame T (n → ℝ) (Actions m p) (TwoPlayer → ℝ) where
  transition t x a := G.A t *ᵥ x + G.B₁ t *ᵥ a row + G.B₂ t *ᵥ a col
  stageCost t x a i := x ⬝ᵥ G.Q t.castSucc i *ᵥ x +
    a row ⬝ᵥ G.R₁ t i *ᵥ a row + a col ⬝ᵥ G.R₂ t i *ᵥ a col
  terminalCost x i := x ⬝ᵥ G.Q (Fin.last T) i *ᵥ x

variable [DecidableEq m] [DecidableEq p] (t : Fin T) (P : TwoPlayer → Matrix n n ℝ)

/-- Own-action quadratic coefficient for the row player. -/
@[expose] def rowCurvature : Matrix m m ℝ := G.R₁ t row + (G.B₁ t)ᵀ * P row * G.B₁ t

/-- Own-action quadratic coefficient for the column player. -/
@[expose] def colCurvature : Matrix p p ℝ := G.R₂ t col + (G.B₂ t)ᵀ * P col * G.B₂ t

/-- Joint best-response matrix `Φ`. Its two off-diagonal blocks use different
continuation weights, so it need not be symmetric.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Remark 6.5. -/
@[expose] def responseMatrix : Matrix (m ⊕ p) (m ⊕ p) ℝ :=
  fromBlocks (G.rowCurvature t P) ((G.B₁ t)ᵀ * P row * G.B₂ t)
    ((G.B₂ t)ᵀ * P col * G.B₁ t) (G.colCurvature t P)

/-- State coefficients in the two first-order equations, stacked in player order. -/
@[expose] def stateLin : Matrix (m ⊕ p) n ℝ :=
  fromRows ((G.B₁ t)ᵀ * P row * G.A t) ((G.B₂ t)ᵀ * P col * G.A t)

/-- Both gain matrices stacked vertically. The inverse is total in Lean.
`WellPosed` requires it to be genuine along the recursion. -/
@[expose] noncomputable def gain : Matrix (m ⊕ p) n ℝ :=
  (G.responseMatrix t P)⁻¹ * G.stateLin t P

/-- State transition when both players apply the negative gains. -/
@[expose] noncomputable def closedLoop : Matrix n n ℝ :=
  G.A t - G.B₁ t * (G.gain t P).toRows₁ - G.B₂ t * (G.gain t P).toRows₂

/-- One step of the coupled Riccati recursion. Each player accounts for
both efforts and the same closed-loop transition.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, (6.17b–c). -/
@[expose] noncomputable def riccatiStep (i : TwoPlayer) : Matrix n n ℝ :=
  let K := G.gain t P
  let F := G.closedLoop t P
  G.Q t.castSucc i + K.toRows₁ᵀ * G.R₁ t i * K.toRows₁ +
    K.toRows₂ᵀ * G.R₂ t i * K.toRows₂ + Fᵀ * P i * F

/-- Backward recursion from the two terminal penalties. -/
noncomputable def riccati (s : Fin (T + 1)) : TwoPlayer → Matrix n n ℝ :=
  Fin.reverseInduction (motive := fun _ => TwoPlayer → Matrix n n ℝ)
    (G.Q (Fin.last T)) (fun t P => G.riccatiStep t P) s

@[simp]
theorem riccati_last : G.riccati (Fin.last T) = G.Q (Fin.last T) := by
  rw [riccati, Fin.reverseInduction_last]

/-- Both updates use the same pair of next-stage matrices. -/
theorem riccati_castSucc : G.riccati t.castSucc = G.riccatiStep t (G.riccati t.succ) := by
  rw [riccati, Fin.reverseInduction_castSucc]
  rfl

/-- Linear state-feedback profile obtained from the coupled gains. -/
@[expose] noncomputable def feedback (x : n → ℝ) : Actions m p
  | .row => -((G.gain t (G.riccati t.succ)).toRows₁ *ᵥ x)
  | .col => -((G.gain t (G.riccati t.succ)).toRows₂ *ᵥ x)

/-- Proposed cost to go from a state, indexed by player. -/
@[expose] noncomputable def costToGo (s : Fin (T + 1)) (x : n → ℝ) (i : TwoPlayer) : ℝ :=
  x ⬝ᵥ G.riccati s i *ᵥ x

/-- Symmetric weights, strict convexity in each player's own action and
a separate joint invertibility test at every step. The state and opponent
weights may be indefinite.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Remarks 6.4–6.5. -/
structure WellPosed : Prop where
  /-- Symmetric state weights at all times. -/
  state : ∀ s i, (G.Q s i).IsSymm
  /-- Symmetric penalties on the row action. -/
  rowWeight : ∀ t i, (G.R₁ t i).IsSymm
  /-- Symmetric penalties on the column action. -/
  colWeight : ∀ t i, (G.R₂ t i).IsSymm
  /-- Strict row curvature including continuation. -/
  rowPos : ∀ t, (G.rowCurvature t (G.riccati t.succ)).PosDef
  /-- Strict column curvature including continuation. -/
  colPos : ∀ t, (G.colCurvature t (G.riccati t.succ)).PosDef
  /-- Unique solvability of the simultaneous equations. -/
  joint : ∀ t, IsUnit (G.responseMatrix t (G.riccati t.succ))

end NashLQGame

end

end GameTheoryLib
