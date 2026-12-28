module

public import GameTheoryLib.Examples.NormalForm.MatchingPennies
public import GameTheoryLib.NormalForm.Decomposition.BimatrixCE
public import GameTheoryLib.NormalForm.Decomposition.Efficiency
public import GameTheoryLib.NormalForm.Decomposition.ZeroSum
public import Mathlib.Data.Fin.VecNotation

import GameTheoryLib.NormalForm.Decomposition.NearPotential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Real.Cardinality

/-!
# Games and flows from Candogan et al.

Figures 1 and 2 give the signed gains for road sharing and Battle of the
Sexes. The road-sharing cube has a nonzero gradient and a six-edge circulation.

Rows and columns are indexed by rock, paper and scissors in that order.
The three edge stakes are `3x`, `3y` and `3z`. The harmonic component
depends on their average, while differences between the stakes determine
the other two components. These are all four panels of [CMOP11], Table 2.
Table B.1 gives a two-parameter harmonic family with a continuum of
equilibria, including the zero game. Tables 5 and 6 separate the
zero-sum and identical-interest split from the Hodge projections.
Matching pennies tests the pure-equilibrium hypothesis in arXiv §5.3.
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

/-! ### Zero-sum and identical-interest comparisons -/

/-- The first action earns one unit and the second earns zero. -/
noncomputable def bonus : Fin 2 → ℝ := ![1, 0]

/-- Row receives the difference of the bonuses and column its negative.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Table 5(a). -/
noncomputable def table5 : TwoPlayerGame (Fin 2) (Fin 2) ℝ where
  payoff₁ a b := bonus a - bonus b
  payoff₂ a b := bonus b - bonus a

/-- The payoffs sum to zero at every profile. -/
theorem table5_zeroSum : table5.toPayoffSpace ∈ zeroSumSubspace BinaryActions := by
  rw [mem_zeroSumSubspace_iff]
  intro p
  simp [table5]

/-- The printed potential has rows `(2,1)` and `(1,0)`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Table 5(b). -/
theorem table5_potential :
    table5.toStrategicGame.IsExactPotential (fun p => bonus (p row) + bonus (p col)) := by
  intro p i a
  cases i
  · change bonus a + bonus (p col) - (bonus (p row) + bonus (p col)) =
      bonus a - bonus (p col) - (bonus (p row) - bonus (p col))
    ring
  · change bonus (p row) + bonus a - (bonus (p row) + bonus (p col)) =
      bonus a - bonus (p row) - (bonus (p col) - bonus (p row))
    ring

/-- The first profile has a positive sum of deviation losses. -/
theorem table5_not_harmonic : table5.toPayoffSpace ∉ harmonicSubspace BinaryActions := by
  intro h
  have he := (mem_harmonicSubspace_iff_sum_sub_eq_zero BinaryActions).mp h (table5.profile 0 0)
  rw [TwoPlayer.sum_eq] at he
  let loss (a : Fin 2) := bonus 0 - bonus 0 - (bonus a - bonus 0)
  change (∑ a, loss a) + (∑ a, loss a) = 0 at he
  norm_num [Fin.sum_univ_two, loss, bonus] at he

/-- Both payoffs are `1` for the first own action and `-1` for the second.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Table 6(a). -/
noncomputable def table6 : TwoPlayerGame (Fin 2) (Fin 2) ℝ where
  payoff₁ a _ := 2 * bonus a - 1
  payoff₂ _ b := 2 * bonus b - 1

/-- The printed potential has rows `(4,2)` and `(2,0)`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Table 6(b). -/
theorem table6_potential :
    table6.toStrategicGame.IsExactPotential (fun p => 2 * (bonus (p row) + bonus (p col))) := by
  intro p i a
  cases i
  · change 2 * (bonus a + bonus (p col)) - 2 * (bonus (p row) + bonus (p col)) =
      2 * bonus a - 1 - (2 * bonus (p row) - 1)
    ring
  · change 2 * (bonus (p row) + bonus a) - 2 * (bonus (p row) + bonus (p col)) =
      2 * bonus a - 1 - (2 * bonus (p col) - 1)
    ring

/-- The zero-sum component reproduces Table 5.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Table 6(c). -/
theorem table6_zeroSumComponent :
    zeroSumComponent BinaryActions table6.toPayoffSpace = table5.toPayoffSpace := by
  ext p i
  cases i <;> simp [table5, table6] <;> ring

/-- The common mean has rows `(1,0)` and `(0,-1)`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Table 6(d). -/
theorem table6_identicalInterestComponent (p : ∀ i, BinaryActions i) (i : TwoPlayer) :
    identicalInterestComponent BinaryActions table6.toPayoffSpace p i =
      bonus (p row) + bonus (p col) - 1 := by
  simp [table6]
  ring

/-- The nearest potential game is the game itself. Its identical-interest
component lies strictly farther away.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.3, Table 6. -/
theorem table6_strict_distance :
    ‖table6.toPayoffSpace - (potentialSubspace BinaryActions).starProjection
      table6.toPayoffSpace‖ <
    ‖table6.toPayoffSpace - identicalInterestComponent BinaryActions table6.toPayoffSpace‖ := by
  have hp : table6.toPayoffSpace ∈ potentialSubspace BinaryActions :=
    (mem_potentialSubspace_iff_isExactPotentialGame _).mpr ⟨_, table6_potential⟩
  rw [starProjection_potentialSubspace, (harmonicComponent_eq_zero_iff _ _).mpr hp,
    sub_zero, sub_self, norm_zero, norm_pos_iff]
  change zeroSumComponent BinaryActions table6.toPayoffSpace ≠ 0
  rw [table6_zeroSumComponent]
  exact fun h => table5_not_harmonic (h.symm ▸ (harmonicSubspace BinaryActions).zero_mem)

/-- Matching pennies rules out the unqualified coincidence assertion.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (arXiv v2, 2010), Theorem 5.9. -/
theorem matchingPennies_no_pareto_alignment :
    let F := action Bool Bool
    let u := (MatchingPennies.game ℝ).toTwoPlayerGame.toPayoffSpace
    ¬ ∃ v, payoffDiff F v = payoffDiff F u ∧ ∀ p,
      (StrategicGame.ofPayoff F v).IsParetoOptimal p ↔
        (StrategicGame.ofPayoff F v).IsNashEquilibrium p := by
  intro F u
  rw [exists_pareto_iff_nash_iff]
  rintro ⟨p, hp⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (profileEquiv Bool Bool).surjective p
  exact MatchingPennies.no_pure_saddle ℝ
    ⟨a, b, ((MatchingPennies.game ℝ).isSaddlePoint_iff_isNashEquilibrium a b).mpr hp⟩

/-! ### The road-sharing cube -/

/-- The coordinates of a vertex in Figure 1 are `s`, `d₁`, `d₂`, in that order. -/
abbrev Roads : Fin 3 → Type := fun _ => Bool

/-- Player `s` loses two per companion. Driver `d₁` loses one when the two
drivers meet, and `d₂` receives the opposite payoff.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Example 1.1. -/
noncomputable def roadSharing : PayoffSpace Roads ℝ :=
  ofFun fun p =>
    let loss (i : Fin 3) : ℝ := if p 0 = p i then 2 else 0
    let win : ℝ := if p 1 = p 2 then 1 else 0
    ![-loss 1 - loss 2, -win, win]

/-- Signed labels of the three outgoing edges at a vertex. -/
noncomputable def roadGains (u : PayoffSpace Roads ℝ) (p : Fin 3 → Bool) : Fin 3 → ℝ :=
  fun i => payoffDiff Roads u p i (!p i)

/-- The gradient in panel (b) comes from minus the number of companions of `s`. -/
noncomputable def roadPotential : PotentialSpace Roads :=
  WithLp.toLp 2 fun p =>
    -(if p 0 = p 1 then 1 else 0) - (if p 0 = p 2 then 1 else 0)

private theorem road_gradient :
    payoffDiff Roads (potentialComponent Roads roadSharing) = coboundary Roads roadPotential := by
  let v := identicalInterest Roads roadPotential
  have hp : v ∈ potentialSubspace Roads := ⟨roadPotential, by ext; rfl⟩
  have hh : roadSharing - v ∈ harmonicSubspace Roads := by
    rw [mem_harmonicSubspace_iff_sum_sub_eq_zero]
    intro p
    simp only [Fin.sum_univ_three, Roads, Fintype.sum_bool]
    simp [v, roadSharing, roadPotential]
    cases h₀ : p 0 <;> cases h₁ : p 1 <;> cases h₂ : p 2 <;> norm_num
  rw [← potentialComponent_eq_zero_iff, map_sub, sub_eq_zero] at hh
  have h := payoffDiff_strategic_eq Roads v
  rw [(harmonicComponent_eq_zero_iff Roads v).mpr hp, add_zero] at h
  rw [hh, h]
  ext
  rfl

/-- Every arrow in Figure 1, including the omitted edges of weight zero.
The three signs record agreement of the pairs `s,d₁`, `s,d₂` and `d₁,d₂`.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Example 1.1, Figure 1(a)–(c). -/
theorem roadSharing_flows (p : Fin 3 → Bool) :
    let x : ℝ := if p 0 = p 1 then 1 else -1
    let y : ℝ := if p 0 = p 2 then 1 else -1
    let z : ℝ := if p 1 = p 2 then 1 else -1
    (roadGains roadSharing p, roadGains (potentialComponent Roads roadSharing) p,
        roadGains (harmonicComponent Roads roadSharing) p) =
      (![2 * (x + y), z, -z], ![x + y, x, y], ![x + y, z - x, -z - y]) := by
  have h := payoffDiff_strategic_eq Roads roadSharing
  rw [map_add, road_gradient, add_comm, ← eq_sub_iff_add_eq] at h
  simp only [roadGains, road_gradient, h, Prod.mk.injEq, funext_iff, FlowSpace.sub_apply]
  refine ⟨?_, ?_, ?_⟩ <;> intro i <;> fin_cases i <;>
    simp [roadSharing, roadPotential] <;>
    cases h₀ : p 0 <;> cases h₁ : p 1 <;> cases h₂ : p 2 <;> norm_num

/-- The full road flow is locally consistent but has both a nonzero
gradient and a nonzero harmonic part. This distinguishes the description
before Theorem 3.1 from the kernel in the theorem itself. -/
theorem roadSharing_mixed_flow :
    roadSharing ∉ potentialSubspace Roads ∧ roadSharing ∉ harmonicSubspace Roads := by
  have h := roadSharing_flows (fun _ => false)
  simp only [Prod.mk.injEq] at h
  constructor
  · intro hp
    rw [(harmonicComponent_eq_zero_iff Roads _).mpr hp] at h
    have := congrFun h.2.2 0
    norm_num [roadGains] at this
  · intro hh
    rw [(potentialComponent_eq_zero_iff Roads _).mpr hh] at h
    have := congrFun h.2.1 0
    norm_num [roadGains] at this

/-! ### Battle of the Sexes -/

/-- Journal Figure 2, with `0` for O and `1` for F. This is the modified
matrix in Table 1(b) of the preprint.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Example 2.1. -/
noncomputable def battle : TwoPlayerGame (Fin 2) (Fin 2) ℝ :=
  ⟨![![4, 0], ![1, 2]], ![![2, 0], ![0, 3]]⟩

/-- The four improvements from the off-diagonal vertices of the square,
in the order top, left, right, bottom.

Reference: Candogan et al., *Flows and Decompositions of Games: Harmonic and
Potential Games* (2011), Example 2.1, Figure 2. -/
theorem battle_flows :
    let X := payoffDiff BinaryActions battle.toPayoffSpace
    (X (battle.profile 0 1) col (0 : Fin 2), X (battle.profile 1 0) row (0 : Fin 2),
      X (battle.profile 0 1) row (1 : Fin 2), X (battle.profile 1 0) col (1 : Fin 2)) =
      (2, 3, 2, 3) := by
  change ((2 : ℝ) - 0, (4 : ℝ) - 1, (2 : ℝ) - 0, (3 : ℝ) - 0) = _
  norm_num

/-- The sinks OO and FF are precisely the pure Nash equilibria. -/
theorem battle_nash_iff (a b : Fin 2) :
    battle.toStrategicGame.IsNashEquilibrium (battle.profile a b) ↔ a = b := by
  rw [TwoPlayerGame.isNashEquilibrium_iff]
  fin_cases a <;> fin_cases b <;> norm_num [Fin.forall_fin_two, battle]

end

end GameTheoryLib.Examples.CMOP11
