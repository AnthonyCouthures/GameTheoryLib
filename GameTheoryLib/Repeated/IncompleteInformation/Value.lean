module

public import GameTheoryLib.Repeated.IncompleteInformation.Informed
public import GameTheoryLib.Repeated.IncompleteInformation.Uninformed

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The theorem of Aumann and Maschler

The lower and upper values of the repeated game with `n` stages lie between the concave envelope of
the value of the average game and the same number plus a constant divided by `√n`. They therefore
converge to the concave envelope. Both players can also guarantee this limit, up to any `ε`, in all
long games at once, with a strategy that does not depend on the number of stages.
-/

namespace GameTheoryLib.IncompleteInfoGame

public section

open Convexity Filter MathlibExtras MeasureTheory VectorGame
open scoped Topology

variable {S U W : Type*} [Finite U] [Finite W] (G : IncompleteInfoGame S U W)

private theorem exists_abs_cost_le [Finite S] : ∃ C, 0 ≤ C ∧ ∀ s u w, |G.cost s u w| ≤ C := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun t : S × U × W => |G.cost t.1 t.2.1 t.2.2|).bddAbove
  exact ⟨max C 0, le_max_right _ _, fun s u w => (hC ⟨(s, u, w), rfl⟩).trans (le_max_left _ _)⟩

private theorem exists_sum_sq_le [Fintype S] : ∃ M : ℝ, 0 ≤ M ∧
    ∀ u w u' w', ∑ s, (G.cost s u w - G.cost s u' w') ^ 2 ≤ M ^ 2 := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun t : (U × W) × U × W =>
    ∑ s, (G.cost s t.1.1 t.1.2 - G.cost s t.2.1 t.2.2) ^ 2).bddAbove
  refine ⟨√(max M 0), Real.sqrt_nonneg _, fun u w u' w' => ?_⟩
  rw [Real.sq_sqrt (le_max_right _ _)]
  exact (hM ⟨((u, w), u', w'), rfl⟩).trans (le_max_left _ _)

variable [MeasurableSpace U] [MeasurableSpace W] [MeasurableSingletonClass U]
  [MeasurableSingletonClass W]

/-- The infimum of the expected average costs of `n` stages that the uninformed player can
guarantee. -/
@[expose]
noncomputable def upperValue (p : StdSimplex ℝ S) (n : ℕ) : ℝ :=
  ⨅ σ : Strategy U W U, ⨆ τ : S → Strategy U W W, G.expectedCost p σ τ n

/-- The supremum of the expected average costs of `n` stages that the informed player can
guarantee. -/
@[expose]
noncomputable def lowerValue (p : StdSimplex ℝ S) (n : ℕ) : ℝ :=
  ⨆ τ : S → Strategy U W W, ⨅ σ : Strategy U W U, G.expectedCost p σ τ n

/-- The number `v` is the uniform value if, for every `ε`, each player has one strategy that
guarantees `v` up to `ε` in all games that are long enough.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 14.28. -/
@[expose]
def IsUniformValue (p : StdSimplex ℝ S) (v : ℝ) : Prop :=
  ∀ ε > (0 : ℝ),
    (∃ (σ : Strategy U W U) (N : ℕ), ∀ (τ : S → Strategy U W W), ∀ n ≥ N,
      G.expectedCost p σ τ n ≤ v + ε) ∧
    ∃ (τ : S → Strategy U W W) (N : ℕ), ∀ (σ : Strategy U W U), ∀ n ≥ N,
      v - ε ≤ G.expectedCost p σ τ n

variable {G} in
/-- There is at most one uniform value. -/
theorem IsUniformValue.unique {p : StdSimplex ℝ S} {v v' : ℝ} (h : G.IsUniformValue p v)
    (h' : G.IsUniformValue p v') : v = v' := by
  have key {v v' : ℝ} (h : G.IsUniformValue p v) (h' : G.IsUniformValue p v') : v ≤ v' := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨-, τ, N, hτ⟩ := h (ε / 2) (half_pos hε)
    obtain ⟨⟨σ, N', hσ⟩, -⟩ := h' (ε / 2) (half_pos hε)
    linarith [hτ σ (max N N') (le_max_left _ _), hσ τ (max N N') (le_max_right _ _)]
  exact le_antisymm (key h h') (key h' h)

/-- Average costs are bounded by a bound on the costs. -/
private theorem abs_expectedCost_le {C : ℝ} (hC : ∀ s u w, |G.cost s u w| ≤ C)
    (hC₀ : 0 ≤ C) (p : StdSimplex ℝ S) (σ : Strategy U W U) (τ : S → Strategy U W W) (n : ℕ) :
    |G.expectedCost p σ τ n| ≤ C := by
  have havg (s : S) (h : Fin n → U × W) : |(G.stateGame s).average h| ≤ C := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa [average] using hC₀
    · simpa using norm_average_sub_le (G := G.stateGame s) (z := 0) (M := C)
        (fun u w => by simpa [stateGame] using hC s u w) hn h
  have hint (s : S) :
      |∫ x, (G.stateGame s).average (Trajectory.past n x) ∂pathLaw σ (τ s)| ≤ C := by
    have h := norm_integral_le_of_norm_le_const (μ := pathLaw σ (τ s)) (C := C)
      (f := fun x => (G.stateGame s).average (Trajectory.past n x)) (.of_forall fun x => havg s _)
    simpa using h
  rw [abs_le]
  constructor
  · exact (iConvexComb_const p (-C)).ge.trans (iConvexComb_mono fun s _ => (abs_le.mp (hint s)).1)
  · exact (iConvexComb_mono fun s _ => (abs_le.mp (hint s)).2).trans_eq (iConvexComb_const p C)

variable [Finite S] [Nonempty U] [Nonempty W]

/-- What the informed player can guarantee is at most what the uninformed player can guarantee. -/
theorem lowerValue_le_upperValue (p : StdSimplex ℝ S) (n : ℕ) :
    G.lowerValue p n ≤ G.upperValue p n := by
  obtain ⟨C, hC₀, hC⟩ := G.exists_abs_cost_le
  have hb := G.abs_expectedCost_le hC hC₀ p (n := n)
  have : Nonempty (Strategy U W U) := ⟨fun _ _ => .single (Classical.arbitrary U)⟩
  have : Nonempty (S → Strategy U W W) := ⟨fun _ _ _ => .single (Classical.arbitrary W)⟩
  refine ciSup_le fun τ => le_ciInf fun σ => ?_
  exact (ciInf_le ⟨-C, by rintro _ ⟨σ, rfl⟩; exact (abs_le.mp (hb σ τ)).1⟩ σ).trans
    (le_ciSup (f := fun τ => G.expectedCost p σ τ n)
      ⟨C, by rintro _ ⟨τ, rfl⟩; exact (abs_le.mp (hb σ τ)).2⟩ τ)

/-- The informed player can guarantee the concave envelope of the value of the average game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33 (d). -/
theorem concaveEnvelope_le_lowerValue (p : StdSimplex ℝ S) {n : ℕ} (hn : 0 < n) :
    concaveEnvelope G.averageGameValue p ≤ G.lowerValue p n := by
  obtain ⟨C, hC₀, hC⟩ := G.exists_abs_cost_le
  have hb := G.abs_expectedCost_le hC hC₀ p (n := n)
  have : Nonempty (Strategy U W U) := ⟨fun _ _ => .single (Classical.arbitrary U)⟩
  obtain ⟨τ, hτ⟩ := G.exists_forall_concaveEnvelope_le_expectedCost p
  have hbdd (τ : S → Strategy U W W) : BddBelow (Set.range fun σ => G.expectedCost p σ τ n) :=
    ⟨-C, by rintro _ ⟨σ, rfl⟩; exact (abs_le.mp (hb σ τ)).1⟩
  refine (le_ciInf fun σ => hτ σ n hn).trans (le_ciSup (f := fun τ => ⨅ σ, G.expectedCost p σ τ n)
    ⟨C, ?_⟩ τ)
  rintro _ ⟨τ, rfl⟩
  exact (ciInf_le (hbdd τ) (Classical.arbitrary _)).trans (abs_le.mp (hb _ τ)).2

omit [Finite S] in
/-- The upper value of the game with `n` stages is at most the concave envelope of the value of the
average game plus `2 * M / √n`, where `M` bounds the distances between the vectors of costs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33, without a rate. -/
theorem upperValue_le [Fintype S] (p : StdSimplex ℝ S) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u w u' w', ∑ s, (G.cost s u w - G.cost s u' w') ^ 2 ≤ M ^ 2) {n : ℕ} (hn : 0 < n) :
    G.upperValue p n ≤ concaveEnvelope G.averageGameValue p + 2 * M / √n := by
  obtain ⟨C, hC₀, hC⟩ := G.exists_abs_cost_le
  have hb := G.abs_expectedCost_le hC hC₀ p (n := n)
  have : Nonempty (S → Strategy U W W) := ⟨fun _ _ _ => .single (Classical.arbitrary W)⟩
  have hbdd (σ : Strategy U W U) : BddAbove (Set.range fun τ => G.expectedCost p σ τ n) :=
    ⟨C, by rintro _ ⟨τ, rfl⟩; exact (abs_le.mp (hb σ τ)).2⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨σ, hσ⟩ := G.exists_forall_expectedCost_le
    (lt_add_of_pos_right (concaveEnvelope G.averageGameValue p) hε) hM₀ hM
  have hinf : G.upperValue p n ≤ ⨆ τ, G.expectedCost p σ τ n := by
    refine ciInf_le (f := fun σ => ⨆ τ, G.expectedCost p σ τ n) ⟨-C, ?_⟩ σ
    rintro _ ⟨σ, rfl⟩
    exact (abs_le.mp (hb σ (Classical.arbitrary _))).1.trans (le_ciSup (hbdd σ) _)
  linarith [hinf.trans (ciSup_le fun τ => hσ τ n hn)]

private theorem tendsto_add_div_sqrt (v c : ℝ) :
    Tendsto (fun n : ℕ => v + c / √n) atTop (𝓝 v) := by
  have h : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add (h.const_div_atTop c)

/-- What the uninformed player can guarantee in `n` stages converges to the concave envelope of the
value of the average game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 14.33 and Exercise 14.33. -/
theorem tendsto_upperValue (p : StdSimplex ℝ S) :
    Tendsto (G.upperValue p) atTop (𝓝 (concaveEnvelope G.averageGameValue p)) := by
  let := Fintype.ofFinite S
  obtain ⟨M, hM₀, hM⟩ := G.exists_sum_sq_le
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_add_div_sqrt _ (2 * M)) ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (G.concaveEnvelope_le_lowerValue p hn).trans (G.lowerValue_le_upperValue p n)
  · filter_upwards [eventually_gt_atTop 0] with n hn using G.upperValue_le p hM₀ hM hn

/-- What the informed player can guarantee in `n` stages converges to the concave envelope of the
value of the average game.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 14.33 and Exercise 14.33. -/
theorem tendsto_lowerValue (p : StdSimplex ℝ S) :
    Tendsto (G.lowerValue p) atTop (𝓝 (concaveEnvelope G.averageGameValue p)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (G.tendsto_upperValue p) ?_ (.of_forall fun n => G.lowerValue_le_upperValue p n)
  filter_upwards [eventually_gt_atTop 0] with n hn using G.concaveEnvelope_le_lowerValue p hn

/-- The theorem of Aumann and Maschler: the repeated game has a uniform value, and it is the
concave envelope of the value of the average game, at the distribution of the state.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33. -/
theorem isUniformValue_concaveEnvelope (p : StdSimplex ℝ S) :
    G.IsUniformValue p (concaveEnvelope G.averageGameValue p) := by
  let := Fintype.ofFinite S
  intro ε hε
  constructor
  · obtain ⟨M, hM₀, hM⟩ := G.exists_sum_sq_le
    obtain ⟨σ, hσ⟩ := G.exists_forall_expectedCost_le
      (lt_add_of_pos_right (concaveEnvelope G.averageGameValue p) (half_pos hε)) hM₀ hM
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (((tendsto_add_div_sqrt 0 (2 * M)).eventually (gt_mem_nhds (half_pos hε))).and
        (eventually_gt_atTop 0))
    refine ⟨σ, N, fun τ n hn => (hσ τ n (hN n hn).2).trans ?_⟩
    linarith [(hN n hn).1]
  · obtain ⟨τ, hτ⟩ := G.exists_forall_concaveEnvelope_le_expectedCost p
    exact ⟨τ, 1, fun σ n hn => (sub_le_self _ hε.le).trans (hτ σ n hn)⟩

end

end GameTheoryLib.IncompleteInfoGame
