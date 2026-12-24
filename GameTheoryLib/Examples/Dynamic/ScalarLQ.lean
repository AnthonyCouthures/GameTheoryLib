module

public import GameTheoryLib.Dynamic.LQ.ZeroSum.Verification
public import GameTheoryLib.Examples.NormalForm.QuadraticSaddle
public import Mathlib.Analysis.Real.Sqrt

import GameTheoryLib.MathlibExtras.QuadraticOptimization
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharp two-stage scalar disturbance attenuation

For `x⁺ = x + u + w`, charge the two next states and both controls.
The first disturbance curvature vanishes at the critical squared gain.
The resulting affine game still has a saddle. Below that level even an
arbitrary history-dependent controller faces unbounded total cost.
-/

namespace GameTheoryLib.Examples.ScalarLQ

@[expose] public section

open DynamicGame MathlibExtras Matrix ZeroSumLQGame

/-- Two moves with unit dynamics, effort and next-state weights.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.2.4, (3.21). -/
def system : ZeroSumLQGame 2 Unit Unit Unit where
  A _ := 1
  B _ := 1
  D _ := 1
  Q s := if s = 0 then 0 else 1
  R _ := 1

/-- Square of the optimal attenuation level when terminal energy is counted.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.3.2, (3.37). -/
noncomputable def criticalSq : ℝ := 1 + Real.sqrt 2 / 2

/-- The first decision requires a strictly larger level than the last. -/
theorem one_lt_criticalSq : 1 < criticalSq :=
  lt_add_of_pos_right _ (half_pos (Real.sqrt_pos.2 (by norm_num)))

private theorem critical_root : 2 * criticalSq ^ 2 - 4 * criticalSq + 1 = 0 := by
  unfold criticalSq
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

variable {γ : ℝ}

private theorem curvature_iff (t : Fin 2) (P : Matrix Unit Unit ℝ) :
    (system.curvature γ t P).PosDef ↔ P () () < γ ^ 2 := by
  have he : system.curvature γ t P = diagonal (fun _ : Unit => γ ^ 2 - P () ()) := by
    ext ⟨⟩ ⟨⟩
    simp [curvature, system]
  rw [he, posDef_diagonal_iff]
  simp [sub_pos]

/-- At the last decision strict concavity requires only `γ² > 1`. -/
theorem last_curvature_iff :
    (system.curvature γ 1 (system.riccati γ (Fin.last 2))).PosDef ↔ 1 < γ ^ 2 := by
  rw [curvature_iff, riccati_last]
  simp [system]

private theorem add_fraction {r : ℝ} (h : 1 < r) :
    1 + r / (2 * r - 1) = (3 * r - 1) / (2 * r - 1) := by
  have hd : 2 * r - 1 ≠ 0 := by linarith
  rw [eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]
  ring

/-- The second-stage Riccati weight, including the cost of the current state. -/
theorem riccati_one (h : 1 < γ ^ 2) :
    system.riccati γ 1 () () = (3 * γ ^ 2 - 1) / (2 * γ ^ 2 - 1) := by
  rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl, riccati_castSucc,
    show (1 : Fin 2).succ = Fin.last 2 from rfl, riccati_last]
  have hγ : γ ≠ 0 := by rintro rfl; norm_num at h
  have he : 1 + (1 - (γ ^ 2)⁻¹) = (2 * γ ^ 2 - 1) / γ ^ 2 := by
    field_simp
    ring
  simpa [lambda, system, Matrix.inv_subsingleton, Ring.inverse_eq_inv, he] using add_fraction h

private theorem compare_weight (h : 1 < γ ^ 2) :
    (3 * γ ^ 2 - 1) / (2 * γ ^ 2 - 1) < γ ^ 2 ↔ criticalSq < γ ^ 2 := by
  rw [div_lt_iff₀ (by linarith : 0 < 2 * γ ^ 2 - 1)]
  have hp : 0 < 2 * (γ ^ 2 + criticalSq - 2) := by linarith [one_lt_criticalSq]
  rw [← sub_pos (a := γ ^ 2) (b := criticalSq), ← mul_pos_iff_of_pos_left hp]
  constructor <;> intro hx <;> nlinarith only [hx, critical_root]

/-- The strict Riccati test holds exactly above the critical squared gain.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §§3.2.4, 3.3.2. -/
theorem wellPosed_iff (hγ : 0 < γ) : system.WellPosed γ ↔ criticalSq < γ ^ 2 := by
  constructor
  · intro h
    have h1 := last_curvature_iff.mp (h.disturbance 1)
    have h0 := (curvature_iff 0 (system.riccati γ 1)).mp (h.disturbance 0)
    rwa [riccati_one h1, compare_weight h1] at h0
  · intro h
    have h1 := one_lt_criticalSq.trans h
    refine ⟨hγ, ?_, fun _ => PosDef.one, ?_⟩
    · intro s
      change (if s = 0 then (0 : Matrix Unit Unit ℝ) else 1).PosSemidef
      split
      · exact PosSemidef.zero
      · exact PosSemidef.one
    · intro t
      fin_cases t
      · apply (curvature_iff 0 (system.riccati γ 1)).mpr
        rwa [riccati_one h1, compare_weight h1]
      · exact last_curvature_iff.mpr h1

/-- Above the threshold the Riccati controller bounds output energy for
every history-dependent disturbance. -/
theorem hinf_bound (hγ : 0 < γ) (h : criticalSq < γ ^ 2)
    (q : (t : Fin 2) → History (Unit → ℝ) ((Unit → ℝ) × (Unit → ℝ)) t → Unit → ℝ) :
    let play := jointAction stateFeedback (simultaneous fullHistory) (system.controller γ) q
    let k := (system.toDynamicGame γ).trajectory 0 play (Fin.last 2)
    system.outputEnergy k ≤ γ ^ 2 * disturbanceEnergy k :=
  ((wellPosed_iff hγ).mpr h).hinf_bound (simultaneous fullHistory) q

/-- Critical attenuation level for the two-stage cost including the terminal state.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.3.2, (3.37). -/
noncomputable def critical : ℝ := Real.sqrt criticalSq

@[simp]
theorem critical_sq : critical ^ 2 = criticalSq :=
  Real.sq_sqrt (zero_le_one.trans one_lt_criticalSq.le)

private theorem last_strict : 1 < critical ^ 2 := by
  rw [critical_sq]
  exact one_lt_criticalSq

/-- At the threshold the next weight exactly cancels the disturbance penalty. -/
theorem riccati_one_boundary : system.riccati critical 1 () () = criticalSq := by
  rw [riccati_one last_strict, critical_sq, div_eq_iff (by linarith [one_lt_criticalSq] :
    2 * criticalSq - 1 ≠ 0)]
  linarith [critical_root]

/-- At the boundary the first curvature matrix vanishes. -/
theorem curvature_boundary : system.curvature critical 0 (system.riccati critical 1) = 0 := by
  ext ⟨⟩ ⟨⟩
  simp [curvature, show system.D 0 = 1 from rfl, riccati_one_boundary]

/-- Although the disturbance curvature is zero, the initial Riccati weight is one. -/
theorem riccati_zero_boundary : system.riccati critical 0 () () = 1 := by
  rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, riccati_castSucc,
    show (0 : Fin 2).succ = 1 from rfl]
  have hc : criticalSq ≠ 0 := by linarith [one_lt_criticalSq]
  have he : 1 + (1 - criticalSq⁻¹) * criticalSq = criticalSq := by
    field_simp
    ring
  have hP := riccati_one_boundary
  simp only [lambda, show system.A 0 = 1 from rfl, show system.B 0 = 1 from rfl,
    show system.D 0 = 1 from rfl, show system.R 0 = 1 from rfl,
    show system.Q (0 : Fin 2).castSucc = 0 by simp [system],
    transpose_one, Matrix.one_mul, Matrix.mul_one, zero_add, inv_one, critical_sq]
  simp [Matrix.inv_subsingleton, Ring.inverse_eq_inv, Matrix.mul_apply, hP, he, hc]

/-- At stage zero the controller cancels the current state. At stage one it
uses the strict scalar feedback law. -/
noncomputable def boundaryController (t : Fin 2) (x : Unit → ℝ) : Unit → ℝ :=
  fun _ => if t = 0 then -x () else QuadraticSaddle.uStar 1 critical (x ())

/-- The matching boundary disturbance has first gain `1 / criticalSq`. -/
noncomputable def boundaryDisturbance (t : Fin 2) (x : Unit → ℝ) : Unit → ℝ :=
  fun _ => if t = 0 then x () / criticalSq else QuadraticSaddle.wStar 1 critical (x ())

/-- At the singular first step the continuation cost is affine in the disturbance. -/
theorem boundary_affine (x u w : Unit → ℝ) :
    ((system.toDynamicGame critical).continuationGame 0 x (system.costToGo critical 1)).cost u w =
      u () ^ 2 + criticalSq * (x () + u ()) ^ 2 + 2 * criticalSq * (x () + u ()) * w () := by
  simp only [continuationGame, toDynamicGame, outputSq, ZeroSumLQGame.costToGo,
    show system.A 0 = 1 from rfl, show system.B 0 = 1 from rfl, show system.D 0 = 1 from rfl,
    show system.R 0 = 1 from rfl, show system.Q (0 : Fin 2).castSucc = 0 by simp [system],
    one_mulVec, zero_mulVec, dotProduct_zero, critical_sq]
  simp [dotProduct, mulVec, riccati_one_boundary]
  ring

private theorem last_cost (x u w : Unit → ℝ) :
    ((system.toDynamicGame critical).continuationGame 1 x
      (system.toDynamicGame critical).terminalCost).cost u w =
      x () ^ 2 + (QuadraticSaddle.game 1 critical (x ())).cost (u ()) (w ()) := by
  simp [continuationGame, toDynamicGame, outputSq, system, dotProduct, QuadraticSaddle.game]
  ring

private theorem last_value (x : ℝ) :
    x ^ 2 + (QuadraticSaddle.game 1 critical x).cost (QuadraticSaddle.uStar 1 critical x)
      (QuadraticSaddle.wStar 1 critical x) = criticalSq * x ^ 2 := by
  rw [QuadraticSaddle.cost_saddle_of_one_lt_sq zero_lt_one last_strict, critical_sq]
  have he := riccati_one last_strict
  rw [critical_sq, riccati_one_boundary] at he
  have ha : 1 + 1 * criticalSq / (criticalSq * (1 + 1) - 1) = criticalSq := by
    rw [one_mul, show criticalSq * (1 + 1) = 2 * criticalSq by ring,
      add_fraction one_lt_criticalSq]
    exact he.symm
  conv => rhs; rw [← ha]
  ring

private theorem boundary_step (t : Fin 2) (x : Unit → ℝ) :
    let C := (system.toDynamicGame critical).continuationGame t x (system.costToGo critical t.succ)
    C.IsSaddlePoint (boundaryController t x) (boundaryDisturbance t x) ∧
      C.cost (boundaryController t x) (boundaryDisturbance t x) =
        system.costToGo critical t.castSucc x := by
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) t with rfl | rfl
  · have hc : criticalSq ≠ 0 := by linarith [one_lt_criticalSq]
    dsimp only
    change ((system.toDynamicGame critical).continuationGame 0 x
      (system.costToGo critical 1)).IsSaddlePoint (boundaryController 0 x)
        (boundaryDisturbance 0 x) ∧
      ((system.toDynamicGame critical).continuationGame 0 x (system.costToGo critical 1)).cost
        (boundaryController 0 x) (boundaryDisturbance 0 x) = system.costToGo critical 0 x
    constructor
    · intro u w
      rw [boundary_affine, boundary_affine]
      simp only [boundaryController, boundaryDisturbance, ↓reduceIte]
      have hp := mul_nonneg (show 0 ≤ criticalSq by linarith [one_lt_criticalSq])
        (sq_nonneg (x () + u ()))
      rw [show 2 * criticalSq * (x () + u ()) * (x () / criticalSq) =
        2 * (x () + u ()) * x () by field_simp]
      nlinarith [sq_nonneg (x () + u ())]
    · rw [boundary_affine]
      simp [boundaryController, ZeroSumLQGame.costToGo, dotProduct, mulVec,
        riccati_zero_boundary, sq]
  · have hs := (QuadraticSaddle.isSaddlePoint_iff_of_one_lt_sq zero_lt_one last_strict
      (x ()) _ _).mpr ⟨rfl, rfl⟩
    dsimp only
    rw [show (1 : Fin 2).succ = Fin.last 2 from rfl, system.costToGo_last]
    constructor
    · intro u w
      rw [last_cost, last_cost]
      exact add_le_add_right (hs (u ()) (w ())) _
    · rw [last_cost]
      refine (last_value (x ())).trans ?_
      change criticalSq * x () ^ 2 = system.costToGo critical 1 x
      simp [ZeroSumLQGame.costToGo, mulVec, dotProduct, riccati_one_boundary]
      ring

/-- The affine boundary still gives a feedback saddle from every history. -/
theorem boundary_saddle :
    (system.toDynamicGame critical).IsFeedbackSaddle boundaryController boundaryDisturbance :=
  (system.toDynamicGame critical).isFeedbackSaddle_of_stageSaddle (system.costToGo_last critical)
    (fun t x => (boundary_step t x).1) (fun t x => (boundary_step t x).2)

private theorem last_lower (hγ : γ ^ 2 ≤ criticalSq) (x u : Unit → ℝ) :
    criticalSq * x () ^ 2 ≤
      ((system.toDynamicGame γ).continuationGame 1 x (system.toDynamicGame γ).terminalCost).cost
        u (boundaryDisturbance 1 x) := by
  have hs := (boundary_step 1 x).1 u (boundaryDisturbance 1 x)
  rw [(boundary_step 1 x).2, show (1 : Fin 2).succ = Fin.last 2 from rfl,
    system.costToGo_last] at hs
  have he : system.costToGo critical (1 : Fin 2).castSucc x = criticalSq * x () ^ 2 := by
    change system.costToGo critical 1 x = _
    simp [ZeroSumLQGame.costToGo, dotProduct, mulVec, riccati_one_boundary]
    ring
  rw [he] at hs
  refine hs.trans ?_
  simp only [continuationGame, toDynamicGame, critical_sq]
  exact add_le_add_left (sub_le_sub_left (mul_le_mul_of_nonneg_right hγ
    (by simp [dotProduct, mul_self_nonneg])) _) _

/-- Below the threshold, against each history-dependent controller even
state-feedback disturbances can drive the total cost arbitrarily high.
The critical last-stage law works also when `γ² ≤ 1`.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), Theorem 3.2(iii) and §3.2.4. -/
theorem not_bddAbove_of_lt (hγ : γ ^ 2 < criticalSq) (x : Unit → ℝ)
    (p : (t : Fin 2) → History (Unit → ℝ) ((Unit → ℝ) × (Unit → ℝ)) t → Unit → ℝ) :
    ¬ BddAbove (Set.range (((system.toDynamicGame γ).policyGame x fullHistory
      (simultaneous stateFeedback)).cost p)) := by
  rintro ⟨M, hM⟩
  let u := p 0 ⟨Fin.elim0, x⟩
  let S := diagonal (fun _ : Unit => γ ^ 2 - criticalSq)
  have hS : (fun _ : Unit => (1 : ℝ)) ⬝ᵥ S *ᵥ (fun _ => 1) < 0 := by
    simp [S, dotProduct, mulVec, sub_neg.mpr hγ]
  apply not_bddAbove_neg_quadratic_of_exists_neg hS
    (fun _ => criticalSq * (x () + u ())) (u () ^ 2 + criticalSq * (x () + u ()) ^ 2)
  refine ⟨M, ?_⟩
  rintro _ ⟨w, rfl⟩
  let q : Fin 2 → (Unit → ℝ) → Unit → ℝ := fun t y =>
    if t = 0 then w else boundaryDisturbance t y
  let game := system.toDynamicGame γ
  let k := game.nextHistory 0 ⟨Fin.elim0, x⟩ (u, w)
  let play := jointAction fullHistory (simultaneous stateFeedback) p q
  have hb : game.totalCost x play ≤ M := hM ⟨q, rfl⟩
  rw [← DynamicGame.costToGo_zero] at hb
  change game.costToGo play (0 : Fin 2).castSucc ⟨Fin.elim0, x⟩ ≤ M at hb
  rw [DynamicGame.costToGo_castSucc] at hb
  change game.stageCost 0 x (u, w) + game.costToGo play (1 : Fin 2).castSucc k ≤ M at hb
  rw [DynamicGame.costToGo_castSucc] at hb
  have ht := game.costToGo_last play (game.nextHistory 1 k (play 1 k))
  change game.costToGo play (1 : Fin 2).succ _ = _ at ht
  rw [ht] at hb
  change game.stageCost 0 x (u, w) +
    (game.continuationGame 1 k.state game.terminalCost).cost
      (p 1 k) (boundaryDisturbance 1 k.state) ≤ M at hb
  have hle := (add_le_add_right (last_lower hγ.le k.state (p 1 k))
    (game.stageCost 0 x (u, w))).trans hb
  have hk : k.state = x + u + w := by simp [k, game, nextHistory, toDynamicGame, system]
  rw [hk] at hle
  simp [game, toDynamicGame, system, outputSq, S, dotProduct, mulVec] at hle ⊢
  linarith only [hle]

/-- With the terminal energy included, a controller starting from rest can
guarantee nonpositive soft-constrained cost exactly at and above the
critical level. The opposing disturbance may use the full history.

Reference: Başar & Bernhard, *$H_\infty$-Optimal Control and Related Minimax
Design Problems* (2nd ed.), §3.3.2, (3.37). -/
theorem canGuarantee_iff (hγ : 0 < γ) :
    (system.toDynamicGame γ).CanGuarantee 0 stateFeedback (simultaneous fullHistory) 0 ↔
      critical ≤ γ := by
  have hc : 0 ≤ critical := Real.sqrt_nonneg _
  constructor
  · rintro ⟨p, hp⟩
    by_contra! h
    have hs := (sq_lt_sq₀ hγ.le hc).mpr h
    rw [critical_sq] at hs
    apply not_bddAbove_of_lt hs 0 (fun t k => p t k.state)
    refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    exact hp (fun t k => q t k.state)
  · intro h
    have step : ∃ p : Fin 2 → (Unit → ℝ) → Unit → ℝ, ∀ t x w,
        ((system.toDynamicGame γ).continuationGame t x (system.costToGo γ t.succ)).cost
          (p t x) w ≤ system.costToGo γ t.castSucc x := by
      rcases h.eq_or_lt with he | hl
      · subst γ
        exact ⟨boundaryController, fun t x w =>
          ((boundary_step t x).1 (boundaryController t x) w).trans_eq (boundary_step t x).2⟩
      · have hs := (sq_lt_sq₀ hc hγ.le).mpr hl
        rw [critical_sq] at hs
        have hw := (wellPosed_iff hγ).mpr hs
        exact ⟨system.controller γ, fun t x w =>
          (hw.stageSaddle t x (system.controller γ t x) w).trans_eq (hw.stageCost_eq t x)⟩
    obtain ⟨p, hp⟩ := step
    refine ⟨p, fun q => ?_⟩
    have hb := (system.toDynamicGame γ).costToGo_le_of_control p (V := system.costToGo γ)
      (fun x => (congrFun (system.costToGo_last γ) x).ge) hp (simultaneous fullHistory)
      q 0 ⟨Fin.elim0, 0⟩
    rw [DynamicGame.costToGo_zero] at hb
    simpa only [ZeroSumLQGame.costToGo, zero_dotProduct] using hb

end

end GameTheoryLib.Examples.ScalarLQ
