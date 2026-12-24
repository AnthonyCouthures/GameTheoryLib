module

public import GameTheoryLib.Dynamic.Minimax
public import GameTheoryLib.NormalForm.ZeroSum.StateQuadratic

/-!
# Finite-horizon zero-sum linear-quadratic games

Both players observe the state before moving simultaneously. The controller
minimizes output energy plus terminal cost less the weighted disturbance
energy. The disturbance maximizes the same cost. The attenuation level is a
parameter so that one system can be tested at several levels.
-/

namespace GameTheoryLib

public section

open Matrix ZeroSumGame

/-- Time-varying linear dynamics and quadratic weights. The last state weight
is the terminal penalty. Definiteness is imposed separately in `WellPosed`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.1, (3.1)–(3.2). -/
structure ZeroSumLQGame (T : ℕ) (n m p : Type*) where
  /-- State transition matrix. -/
  A : Fin T → Matrix n n ℝ
  /-- Control input matrix. -/
  B : Fin T → Matrix n m ℝ
  /-- Disturbance input matrix. -/
  D : Fin T → Matrix n p ℝ
  /-- State weights, including the terminal weight. -/
  Q : Fin (T + 1) → Matrix n n ℝ
  /-- Control effort weights. -/
  R : Fin T → Matrix m m ℝ

namespace ZeroSumLQGame

variable {T : ℕ} {n m p : Type*} (G : ZeroSumLQGame T n m p) (γ : ℝ)
  [Fintype n] [Fintype m] [Fintype p]

/-- Squared regulated output at one decision time. -/
@[expose] def outputSq (t : Fin T) (x : n → ℝ) (u : m → ℝ) : ℝ :=
  x ⬝ᵥ G.Q t.castSucc *ᵥ x + u ⬝ᵥ G.R t *ᵥ u

/-- The soft-constrained dynamic game at attenuation level `γ`. -/
@[expose] def toDynamicGame : DynamicGame T (n → ℝ) ((m → ℝ) × (p → ℝ)) ℝ where
  transition t x a := G.A t *ᵥ x + G.B t *ᵥ a.1 + G.D t *ᵥ a.2
  stageCost t x a := G.outputSq t x a.1 - γ ^ 2 * (a.2 ⬝ᵥ a.2)
  terminalCost x := x ⬝ᵥ G.Q (Fin.last T) *ᵥ x

/-- The negative of the disturbance quadratic coefficient after adding the
continuation cost with weight `P`. -/
@[expose] def curvature [DecidableEq p] (t : Fin T) (P : Matrix n n ℝ) : Matrix p p ℝ :=
  γ ^ 2 • (1 : Matrix p p ℝ) - (G.D t)ᵀ * P * G.D t

/-- Coefficients of the state-parameterized continuation game. -/
@[expose] def stageGame [DecidableEq p] (t : Fin T) (P : Matrix n n ℝ) :
    StateQuadraticGame n m p where
  rowQuad := G.R t + (G.B t)ᵀ * P * G.B t
  colQuad := G.curvature γ t P
  cross := (G.B t)ᵀ * P * G.D t
  rowState := (G.B t)ᵀ * P * G.A t
  colState := (G.D t)ᵀ * P * G.A t
  stateQuad := G.Q t.castSucc + (G.A t)ᵀ * P * G.A t

variable [DecidableEq n] [DecidableEq m]

/-- The matrix `Λ` relating the saddle next state to the uncontrolled
transition, with a general positive definite control weight.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.2, (3.4b). -/
@[expose] noncomputable def lambda (t : Fin T) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  1 + (G.B t * (G.R t)⁻¹ * (G.B t)ᵀ - (γ ^ 2)⁻¹ • (G.D t * (G.D t)ᵀ)) * P

/-- Generalized difference Riccati recursion. The inverse is total in Lean.
`WellPosed` ensures it is a genuine inverse at each step.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.2, (3.4a). -/
noncomputable def riccati (s : Fin (T + 1)) : Matrix n n ℝ :=
  Fin.reverseInduction (motive := fun _ => Matrix n n ℝ) (G.Q (Fin.last T))
    (fun t P => G.Q t.castSucc + (G.A t)ᵀ * P * (G.lambda γ t P)⁻¹ * G.A t) s

@[simp]
theorem riccati_last : G.riccati γ (Fin.last T) = G.Q (Fin.last T) := by
  rw [riccati, Fin.reverseInduction_last]

/-- One backward step with the next Riccati matrix. -/
theorem riccati_castSucc (t : Fin T) :
    G.riccati γ t.castSucc = G.Q t.castSucc +
      (G.A t)ᵀ * G.riccati γ t.succ * (G.lambda γ t (G.riccati γ t.succ))⁻¹ * G.A t := by
  rw [riccati, Fin.reverseInduction_castSucc]
  rfl

/-- Proposed quadratic cost to go at every state and time. -/
@[expose] noncomputable def costToGo (s : Fin (T + 1)) (x : n → ℝ) : ℝ :=
  x ⬝ᵥ G.riccati γ s *ᵥ x

variable [DecidableEq p]

/-- Strict solvability test. Positivity of the control block and invertibility
of `Λ` will follow from these conditions.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2, (3.7). -/
structure WellPosed : Prop where
  /-- Positive attenuation level. -/
  level : 0 < γ
  /-- Nonnegative state and terminal costs. -/
  state : ∀ s, (G.Q s).PosSemidef
  /-- Strictly positive control weights. -/
  control : ∀ t, (G.R t).PosDef
  /-- Strict disturbance concavity at every backward step. -/
  disturbance : ∀ t, (G.curvature γ t (G.riccati γ t.succ)).PosDef

/-- Linear control gain from the continuation saddle. -/
@[expose] noncomputable def controlGain (t : Fin T) : Matrix m n ℝ :=
  (G.stageGame γ t (G.riccati γ t.succ)).rowGain

/-- Linear disturbance gain from the continuation saddle. -/
@[expose] noncomputable def disturbanceGain (t : Fin T) : Matrix p n ℝ :=
  (G.stageGame γ t (G.riccati γ t.succ)).colGain

/-- The minimizing state-feedback law. -/
@[expose] noncomputable def controller (t : Fin T) (x : n → ℝ) : m → ℝ :=
  G.controlGain γ t *ᵥ x

/-- The maximizing state-feedback law. -/
@[expose] noncomputable def disturbance (t : Fin T) (x : n → ℝ) : p → ℝ :=
  G.disturbanceGain γ t *ᵥ x

end ZeroSumLQGame

end

end GameTheoryLib
