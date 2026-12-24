module

public import GameTheoryLib.Dynamic.LQ.Nash.CoupledRiccati

/-!
# Feedback Nash verification for linear-quadratic games

Substitution of the feedback laws into the dynamics and costs gives the
quadratic cost to go. The stage Nash theorem then rules out arbitrary
history-dependent unilateral deviations after every history.
-/

namespace GameTheoryLib.NashLQGame

@[expose] public section

open DynamicGame Matrix TwoPlayer

universe u

variable {T : ℕ} {n : Type*} {m p : Type u} [Fintype n] [Fintype m] [Fintype p]
  [DecidableEq m] [DecidableEq p] (G : NashLQGame T n m p)

@[simp]
theorem costToGo_last : G.costToGo (Fin.last T) = G.toDynamicGame.terminalCost := by
  funext x i
  rw [NashLQGame.costToGo, riccati_last]
  rfl

/-- Under feedback the state evolves by the closed-loop matrix. -/
theorem transition_feedback (t : Fin T) (x : n → ℝ) :
    G.toDynamicGame.transition t x (G.feedback t x) =
      G.closedLoop t (G.riccati t.succ) *ᵥ x := by
  simp only [toDynamicGame, feedback, closedLoop, sub_mulVec, ← mulVec_mulVec, mulVec_neg]
  simp only [sub_eq_add_neg]

/-- The coupled Riccati update charges both efforts and the continuation
cost at the closed-loop next state, for each player separately.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, (6.17b–c). -/
theorem stageCost_eq (t : Fin T) (x : n → ℝ) :
    G.toDynamicGame.stageCost t x (G.feedback t x) +
      G.costToGo t.succ (G.toDynamicGame.transition t x (G.feedback t x)) =
        G.costToGo t.castSucc x := by
  rw [transition_feedback]
  funext i
  simp only [Pi.add_apply, toDynamicGame, feedback, NashLQGame.costToGo, riccati_castSucc,
    riccatiStep, add_mulVec, ← mulVec_mulVec, dotProduct_add, mulVec_neg, neg_dotProduct,
    dotProduct_neg, neg_neg, dotProduct_mulVec _ (transpose _), vecMul_transpose]

/-- Following the gains realizes both quadratic costs from any history.
The identity itself requires no equilibrium hypotheses. -/
theorem costToGo_eq (s : Fin (T + 1)) (k : History (n → ℝ) (Actions m p) s) :
    G.toDynamicGame.costToGo (fun t h => G.feedback t h.state) s k =
      G.costToGo s k.state :=
  G.toDynamicGame.costToGo_eq_of_feedback (p := G.feedback) G.costToGo_last G.stageCost_eq s k

namespace WellPosed

variable {G} (h : G.WellPosed)
include h

/-- A deviator with the full history cannot pay less than the quadratic
cost, even if the deviation changes all subsequent states.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Theorem 6.6. -/
theorem le_costToGo (i : TwoPlayer)
    (d : (t : Fin T) → History (n → ℝ) (Actions m p) t →
      TwoPlayerGame.action (m → ℝ) (p → ℝ) i)
    (s : Fin (T + 1)) (k : History (n → ℝ) (Actions m p) s) :
    G.costToGo s k.state i ≤
      G.toDynamicGame.costToGo
        (fun t l => Function.update (G.feedback t l.state) i (d t l)) s k i :=
  G.toDynamicGame.le_costToGo_of_stageNash G.costToGo_last h.stageNash G.stageCost_eq i d s k

/-- The coupled Riccati gains form a feedback Nash equilibrium against
history-dependent unilateral deviations from every history.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Theorem 6.6 and Corollary 6.1. -/
theorem isFeedbackNash : G.toDynamicGame.IsFeedbackNash G.feedback :=
  G.toDynamicGame.isFeedbackNash_of_stageNash G.costToGo_last h.stageNash G.stageCost_eq

end WellPosed

end

end GameTheoryLib.NashLQGame
