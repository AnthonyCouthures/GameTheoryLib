module

public import GameTheoryLib.NormalForm.Decomposition.BimatrixCE
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Cardinality

/-!
# Generalized rock-paper-scissors and a rectangular harmonic game

Rows and columns are indexed by rock, paper and scissors in that order.
The three edge stakes are `3x`, `3y` and `3z`. The harmonic component
depends on their average, while differences between the stakes determine
the other two components. These are all four panels of [CMOP11], Table 2.
Table B.1 gives a two-parameter harmonic family with a continuum of
equilibria, including the zero game.
-/

namespace GameTheoryLib.Examples.CMOP11

@[expose] public section

open TwoPlayer TwoPlayerGame PayoffSpace

/-- Both players use the three actions rock, paper and scissors. -/
abbrev Actions := action (Fin 3) (Fin 3)

/-- A zero-sum cycle with payoffs `s` for paper over rock, `t` for rock
over scissors and `v` for scissors over paper. -/
noncomputable def cycleGame (s t v : ℝ) : TwoPlayerGame (Fin 3) (Fin 3) ℝ :=
  let M : Fin 3 → Fin 3 → ℝ := ![![0, -s, t], ![s, 0, -v], ![-t, v, 0]]
  ⟨M, fun a b => -M a b⟩

/-- Generalized rock-paper-scissors with real parameters.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1, Table 2(a). -/
noncomputable def generalizedRPS (x y z : ℝ) := cycleGame (3 * x) (3 * y) (3 * z)

/-- The three own-action averages in the order rock, paper, scissors. -/
noncomputable def meanPayoff (x y z : ℝ) : Fin 3 → ℝ := ![x - y, z - x, y - z]

/-- Each player receives the average indexed by the opponent's action.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Table 2(b). -/
noncomputable def rpsNonStrategic (x y z : ℝ) : TwoPlayerGame (Fin 3) (Fin 3) ℝ :=
  ⟨fun _ b => meanPayoff x y z b, fun a _ => meanPayoff x y z a⟩

/-- Each player receives the negative average indexed by their own action.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Table 2(c). -/
noncomputable def rpsPotential (x y z : ℝ) : TwoPlayerGame (Fin 3) (Fin 3) ℝ :=
  ⟨fun a _ => -meanPayoff x y z a, fun _ b => -meanPayoff x y z b⟩

/-- The remaining game has the common stake `x + y + z`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Table 2(d). -/
noncomputable def rpsHarmonic (x y z : ℝ) : TwoPlayerGame (Fin 3) (Fin 3) ℝ :=
  cycleGame (x + y + z) (x + y + z) (x + y + z)

variable (x y z : ℝ)

private theorem nonStrategic_mem :
    (rpsNonStrategic x y z).toPayoffSpace ∈ nonStrategicSubspace Actions := by
  rw [mem_nonStrategicSubspace_iff]
  intro a i b
  cases i <;> rfl

private theorem potential_mem :
    (rpsPotential x y z).toPayoffSpace ∈ normalizedPotentialSubspace Actions := by
  rw [normalizedPotentialSubspace, Submodule.mem_inf, toPayoffSpace_mem_orthogonal_iff,
    mem_potentialSubspace_iff_isExactPotentialGame, ofPayoff_toPayoffSpace]
  constructor
  · constructor <;> intro i <;> simp [rpsPotential, Fin.sum_univ_three, meanPayoff]
  · refine ⟨fun p => -meanPayoff x y z (p row) - meanPayoff x y z (p col), ?_⟩
    intro p i b
    cases i
    · change -meanPayoff x y z b - meanPayoff x y z (p col) -
        (-meanPayoff x y z (p row) - meanPayoff x y z (p col)) = _
      change _ = -meanPayoff x y z b - -meanPayoff x y z (p row)
      ring
    · change -meanPayoff x y z (p row) - meanPayoff x y z b -
        (-meanPayoff x y z (p row) - meanPayoff x y z (p col)) = _
      change _ = -meanPayoff x y z b - -meanPayoff x y z (p col)
      ring

/-- Equal stakes give a normalized harmonic game. -/
theorem cycleGame_mem_normalizedHarmonic (s : ℝ) :
    (cycleGame s s s).toPayoffSpace ∈ normalizedHarmonicSubspace Actions := by
  rw [toPayoffSpace_mem_normalizedHarmonic_iff _ rfl, toPayoffSpace_mem_orthogonal_iff]
  refine ⟨⟨?_, ?_⟩, fun a b => add_neg_cancel _⟩
  · intro b
    fin_cases b <;> simp [cycleGame, Fin.sum_univ_three]
  · intro a
    fin_cases a <;> simp [cycleGame, Fin.sum_univ_three]

private theorem table_add :
    (rpsPotential x y z).toPayoffSpace + (rpsHarmonic x y z).toPayoffSpace +
      (rpsNonStrategic x y z).toPayoffSpace = (generalizedRPS x y z).toPayoffSpace := by
  have he (a b : Fin 3) : -meanPayoff x y z a + (rpsHarmonic x y z).payoff₁ a b +
      meanPayoff x y z b = (generalizedRPS x y z).payoff₁ a b := by
    fin_cases a <;> fin_cases b <;>
      simp [meanPayoff, rpsHarmonic, generalizedRPS, cycleGame] <;> ring
  ext p i
  cases i
  · exact he (p row) (p col)
  · change -meanPayoff x y z (p col) + -(rpsHarmonic x y z).payoff₁ (p row) (p col) +
      meanPayoff x y z (p row) = -(generalizedRPS x y z).payoff₁ (p row) (p col)
    rw [← he (p row) (p col)]
    ring

/-- The non-strategic component of generalized rock-paper-scissors.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1, Table 2(b). -/
theorem generalizedRPS_nonStrategicComponent :
    nonStrategicComponent Actions (generalizedRPS x y z).toPayoffSpace =
      (rpsNonStrategic x y z).toPayoffSpace :=
  nonStrategicComponent_eq_of_hodge Actions (potential_mem x y z)
    (cycleGame_mem_normalizedHarmonic (x + y + z)) (nonStrategic_mem x y z) (table_add x y z)

/-- The potential component of generalized rock-paper-scissors.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1, Table 2(c). -/
theorem generalizedRPS_potentialComponent :
    potentialComponent Actions (generalizedRPS x y z).toPayoffSpace =
      (rpsPotential x y z).toPayoffSpace :=
  potentialComponent_eq_of_hodge Actions (potential_mem x y z)
    (cycleGame_mem_normalizedHarmonic (x + y + z)) (nonStrategic_mem x y z) (table_add x y z)

/-- The harmonic component of generalized rock-paper-scissors.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1, Table 2(d). -/
theorem generalizedRPS_harmonicComponent :
    harmonicComponent Actions (generalizedRPS x y z).toPayoffSpace =
      (rpsHarmonic x y z).toPayoffSpace :=
  harmonicComponent_eq_of_hodge Actions (potential_mem x y z)
    (cycleGame_mem_normalizedHarmonic (x + y + z)) (nonStrategic_mem x y z) (table_add x y z)

/-- The specialization at one third is ordinary rock-paper-scissors with unit stakes.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1. -/
theorem generalizedRPS_one_third :
    generalizedRPS (1 / 3) (1 / 3) (1 / 3) = cycleGame 1 1 1 := by
  norm_num [generalizedRPS]

/-- Ordinary rock-paper-scissors has no potential component.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.3, Example 4.1. -/
theorem rockPaperScissors_potentialComponent :
    potentialComponent Actions (generalizedRPS (1 / 3) (1 / 3) (1 / 3)).toPayoffSpace = 0 := by
  rw [generalizedRPS_one_third, potentialComponent_eq_zero_iff]
  exact (cycleGame_mem_normalizedHarmonic 1).2

section Rectangular

open MathlibExtras Convexity Module

/-- The two rows and three columns of Table B.1. -/
abbrev RectActions := action (Fin 2) (Fin 3)

/-- The payoff pairs in panel (c), with columns ordered `a,b,c`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Example B.1. -/
noncomputable def tableB (α β : ℝ) : TwoPlayerGame (Fin 2) (Fin 3) ℝ where
  payoff₁ := ![![3 * α, -3 * α + 3 * β, -3 * β], ![-3 * α, 3 * α - 3 * β, 3 * β]]
  payoff₂ := ![![-2 * α, 2 * α - 2 * β, 2 * β], ![2 * α, -2 * α + 2 * β, -2 * β]]

/-- The two panels (a) and (b) are precisely the two adjacent basis games.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Table B.1. -/
theorem tableB_basis (j : Fin 2) :
    (harmonicBasis 1 2 (0, j)).val =
      (tableB (if j = 0 then 1 else 0) (if j = 1 then 1 else 0)).toPayoffSpace := by
  rw [harmonicBasis_apply]
  apply congrArg TwoPlayerGame.toPayoffSpace
  ext a b <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [tableB, adjacentGame, adjacent, Nat.cast_one, show (0 : Fin 1).castSucc = 0 by rfl,
      show (0 : Fin 2).castSucc = 0 by rfl, show (1 : Fin 2).castSucc = 1 by rfl]

/-- Panel (c) has basis coefficients `α` and `β`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Table B.1. -/
theorem tableB_expansion (α β : ℝ) :
    (tableB α β).toPayoffSpace =
      α • (harmonicBasis 1 2 (0, 0)).val + β • (harmonicBasis 1 2 (0, 1)).val := by
  rw [tableB_basis, tableB_basis]
  ext s i
  obtain ⟨⟨a, b⟩, rfl⟩ := (profileEquiv (Fin 2) (Fin 3)).surjective s
  cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [PayoffSpace.add_apply, PayoffSpace.smul_apply, tableB, profileEquiv] <;> ring

/-- The table is normalized harmonic for every parameter pair. -/
theorem tableB_mem (α β : ℝ) :
    (tableB α β).toPayoffSpace ∈ normalizedHarmonicSubspace RectActions := by
  rw [tableB_expansion]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (harmonicBasis 1 2 (0, 0)).property)
    (Submodule.smul_mem _ _ (harmonicBasis 1 2 (0, 1)).property)

/-- The equilibrium condition of Example B.1, including the zero-game
exception to the claim that the row strategy must be uniform.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Example B.1. -/
theorem tableB_mixed_iff (α β : ℝ) (p : MixedStrategy (Fin 2)) (q : MixedStrategy (Fin 3)) :
    (tableB α β).toStrategicGame.mixedExtension.IsNashEquilibrium (mixedPair p q) ↔
      (p = .barycenter ∨ (α = 0 ∧ β = 0)) ∧
        q.weights 0 * (6 * α) + q.weights 1 * (-6 * α + 6 * β) + q.weights 2 * (-6 * β) = 0 := by
  refine (mixedPair_isNashEquilibrium_iff (tableB_mem α β) p q).trans ?_
  have he : p.weights 0 = p.weights 1 ↔ p = .barycenter := by
    constructor
    · intro h
      ext i
      fin_cases i <;> norm_num [StdSimplex.weights_barycenter_apply] <;>
        linarith [p.total_fin_two]
    · rintro rfl
      simp [StdSimplex.weights_barycenter_apply]
  rw [← he, LinearMap.mem_ker, LinearMap.mem_ker]
  change ((fun a => ∑ b, (tableB α β).payoff₁ a b * q.weights b) = (0 : Fin 2 → ℝ) ∧
    (fun b => ∑ a, (tableB α β).payoff₂ a b * p.weights a) = (0 : Fin 3 → ℝ)) ↔ _
  constructor
  · rintro ⟨h₁, h₂⟩
    have hr := congrFun h₁ 0
    have ha := congrFun h₂ 0
    have hb := congrFun h₂ 2
    norm_num [Fin.sum_univ_succ, tableB] at hr ha hb
    refine ⟨or_iff_not_imp_left.mpr fun h => ?_, by linarith⟩
    have hn := sub_ne_zero.mpr h
    exact ⟨(mul_eq_zero.mp (show α * (p.weights 0 - p.weights 1) = 0 by linarith)).resolve_right hn,
      (mul_eq_zero.mp (show β * (p.weights 0 - p.weights 1) = 0 by linarith)).resolve_right hn⟩
  · rintro ⟨hp, hq⟩
    constructor
    · funext i
      fin_cases i <;> norm_num [Fin.sum_univ_succ, tableB] <;> linarith
    · funext i
      rcases hp with hp | ⟨rfl, rfl⟩
      · fin_cases i <;> norm_num [Fin.sum_univ_succ, tableB, hp]
        ring
      · fin_cases i <;> norm_num [Fin.sum_univ_succ, tableB]

/-- Even after an arbitrary nonstrategic shift, every two-by-three harmonic
game admits a continuum of mixed Nash equilibria. The injective parameter
ranges over the real line.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Example B.1. -/
theorem rectangular_continuum {u : PayoffSpace RectActions ℝ}
    (hu : u ∈ harmonicSubspace RectActions) :
    ∃ f : ℝ → MixedStrategy (Fin 3), Function.Injective f ∧
      ∀ t, (StrategicGame.ofPayoff _ u).mixedExtension.IsNashEquilibrium
        (mixedPair .barycenter (f t)) := by
  obtain ⟨ε, hε, f, hf, he⟩ := exists_interval_mixedEquilibria hu (by decide)
  have hc : Cardinal.mk ℝ = Cardinal.mk (Set.Ioo (-ε) ε) := by
    rw [Cardinal.mk_real, Cardinal.mk_Ioo_real (by linarith : -ε < ε)]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  exact ⟨f ∘ e, hf.comp e.injective, fun t => he (e t)⟩

/-- At the origin, restricting the row player to the uniform strategy
misses even pure equilibria. -/
theorem tableB_zero_all_mixed (p : MixedStrategy (Fin 2)) (q : MixedStrategy (Fin 3)) :
    (tableB 0 0).toStrategicGame.mixedExtension.IsNashEquilibrium (mixedPair p q) := by
  simp [tableB_mixed_iff]

/-- Both players in the counterexample have two actions. -/
abbrev BinaryActions := action (Fin 2) (Fin 2)

/-- The diagonal law of the zero game refutes an unconditional reading of
the two-player summary in Table 3. It satisfies obedience but is not a
product of independent strategies.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5, Table 3 and Theorem B.2. -/
theorem zeroGame_nonproduct :
    ∃ μ : StdSimplex ℝ (∀ i, BinaryActions i),
      (StrategicGame.ofPayoff BinaryActions 0).IsCorrelatedEquilibrium μ ∧
        ∀ p : ∀ i, MixedStrategy (BinaryActions i), μ ≠ independentProduct p := by
  let d (a b : Fin 2) : ℝ := if a = b then 1 / 2 else 0
  let x (s : ∀ i, BinaryActions i) : ℝ := d (s row) (s col)
  have ht : ∑ s, x s = 1 := by
    rw [← (profileEquiv (Fin 2) (Fin 2)).sum_comp, Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two, x, d, profileEquiv]
  obtain ⟨μ, hμ⟩ := exists_weights_eq (x := x) (by intro s; unfold x d; split <;> norm_num) ht
  refine ⟨μ, ?_, fun p h => ?_⟩
  · rw [isCorrelatedEquilibrium_iff_switchLoss_nonneg]
    simp [switchLoss]
  · let r : MixedStrategy (Fin 2) := p row
    let c : MixedStrategy (Fin 2) := p col
    have he : mixedPair r c = p := funext fun i => by cases i <;> rfl
    rw [h, ← he] at hμ
    have hw (a b : Fin 2) : r.weights a * c.weights b = d a b :=
      (independentProduct_mixedPair r c (profileEquiv _ _ (a, b))).symm.trans
        (congrFun hμ (profileEquiv _ _ (a, b)))
    have hdet : r.weights 0 * c.weights 0 * (r.weights 1 * c.weights 1) =
        r.weights 0 * c.weights 1 * (r.weights 1 * c.weights 0) := by
      ring
    rw [hw, hw, hw, hw] at hdet
    norm_num [d] at hdet

end Rectangular

end

end GameTheoryLib.Examples.CMOP11
