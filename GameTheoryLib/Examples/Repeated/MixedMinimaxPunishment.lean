module

public import GameTheoryLib.Repeated.Discounted.MixedFolk

import GameTheoryLib.Examples.NormalForm.MixedMatchingPennies
import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Mixed punishments can sustain payoffs below pure minmax

The row player earns one for matching. The column player earns one only
for a match on `true`. Mixing makes a match uncertain. The payoff giving
both players three quarters can be sustained in behavioral equilibrium
for patient players, but never in pure equilibrium. A second game shows
the role of independence when two opponents can punish one player.
-/

namespace GameTheoryLib.Examples.MixedMinimaxPunishment

@[expose] public section

open RepeatedGame StrategicGame Convexity

/-- Player `false` wants to match, player `true` wants both actions to be `true`. -/
noncomputable abbrev game : StrategicGame Bool ℝ where
  strategy _ := Bool
  payoff a i := if i then (if a false && a true then 1 else 0)
    else (if a true = a false then 1 else 0)

/-- Against any known pure action the row player can match for sure. -/
theorem row_pureMinmax : game.pureMinmax false = 1 := by
  apply le_antisymm
  · apply pureMinmax_le (game.boundedPayoff_of_finite false) (fun _ => false)
    intro x
    change Bool at x
    cases x <;> simp [game]
  · apply le_pureMinmax (game.boundedPayoff_of_finite false)
    intro a
    exact ⟨a true, by simp [game]⟩

/-- The fair-coin saddle of matching pennies gives the exact mixed minmax. -/
theorem row_mixedMinmax : game.mixedMinmax false = 1 / 2 := by
  have he : game.securityGame (fun _ => false) false true = MatchingPennies.game ℝ := by
    ext x y
    rfl
  have h := game.mixedMinmax_eq_maxmin (fun _ => false) (i := false) (j := true)
    (fun k => by cases k <;> simp)
  rw [h, he]
  exact MatchingPennies.mixed_maximin_eq_half

/-- The row player can deny the column player a match on `true`. -/
theorem col_mixedMinmax : game.mixedMinmax true = 0 := by
  apply le_antisymm
  · refine (game.mixedMinmax_le_pureMinmax true).trans ?_
    apply pureMinmax_le (game.boundedPayoff_of_finite true) (fun _ => false)
    intro x
    simp [game]
  · apply game.le_mixedMinmax
    intro α
    refine ⟨false, ?_⟩
    rw [← iConvexComb_independentProduct_deviate]
    simp [game]

private theorem triangle {v : Bool → ℝ} (h₀ : 0 ≤ v true) (hle : v true ≤ v false)
    (h₁ : v false ≤ 1) : v ∈ game.feasiblePayoffs := by
  let a : Fin 3 → game.Profile := ![id, fun _ => false, fun _ => true]
  let w := ![1 - v false, v false - v true, v true]
  refine mem_convexHull_of_exists_fintype w (fun j => game.payoff (a j)) ?_ ?_
    (fun j => ⟨_, rfl⟩) ?_
  · intro j
    fin_cases j <;> simp [w, h₀, hle, h₁]
  · simp [w, Fin.sum_univ_three]
  · funext i
    cases i <;> simp [w, a, Fin.sum_univ_three, game]

/-- The three distinct stage payoff vectors span a triangle with interior. -/
theorem interior_nonempty : (interior game.feasiblePayoffs).Nonempty := by
  let U := {v : Bool → ℝ | 0 < v true ∧ v true < v false ∧ v false < 1}
  have ho : IsOpen U := (isOpen_lt continuous_const (continuous_apply true)).inter
    ((isOpen_lt (continuous_apply true) (continuous_apply false)).inter
      (isOpen_lt (continuous_apply false) continuous_const))
  have hs : U ⊆ game.feasiblePayoffs := fun _ h => triangle h.1.le h.2.1.le h.2.2.le
  exact ⟨fun i => if i then 1 / 4 else 3 / 4, interior_maximal hs ho (by norm_num [U])⟩

/-- The target lies strictly above both independent mixed minmax values. -/
theorem target_mem : (fun _ => (3 / 4 : ℝ)) ∈ game.mixedIR := by
  refine ⟨triangle (by norm_num) le_rfl (by norm_num), ?_⟩
  intro i
  cases i <;> norm_num [row_mixedMinmax, col_mixedMinmax]

/-- Exact behavioral implementation for every sufficiently high discount. -/
theorem target_patient : game.IsPatientBehavioralSPEPayoff (fun _ => 3 / 4) :=
  mixedFolk_of_interior interior_nonempty target_mem

/-- The same target is impossible in pure SPE at any discount. -/
theorem target_not_pure {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1) :
    (fun _ => (3 / 4 : ℝ)) ∉ (game.repeated δ h₀ h₁).spePayoffs := by
  intro hv
  have h := pureMinmax_le_of_mem_spePayoffs (G := game.repeated δ h₀ h₁)
    game.boundedPayoff_of_finite hv false
  change game.pureMinmax false ≤ (3 / 4 : ℝ) at h
  norm_num [row_pureMinmax] at h

open MathlibExtras

/-- Player zero earns one unless the other two players both guess their
action. Each opponent chooses a guess without seeing the other guess. -/
noncomputable abbrev guessing : StrategicGame (Fin 3) ℝ where
  strategy _ := Bool
  payoff a i := if i = 0 then 1 - (if a 1 = a 0 ∧ a 2 = a 0 then 1 else 0) else 0

private theorem guess_return (α : guessing.mixedExtension.Profile) (x : Bool) :
    guessing.expectedPayoff (deviate α 0 (.single x)) 0 =
      1 - (α 1).weights x * (α 2).weights x := by
  rw [← iConvexComb_independentProduct_deviate]
  have he (a : guessing.Profile) : guessing.payoff (deviate a 0 x) 0 =
      1 - (if a 1 = x ∧ a 2 = x then 1 else 0) := by
    simp [guessing]
  rw [funext he, iConvexComb_sub, iConvexComb_const, iConvexComb_independentProduct_pair α
    (i := 1) (j := 2) (by decide) (fun u v => if u = x ∧ v = x then 1 else 0)]
  simp only [iConvexComb_eq_univ_sum]
  cases x <;> simp

/-- Independent guesses hold the player to three quarters, and no less. -/
theorem guessing_mixedMinmax : guessing.mixedMinmax 0 = 3 / 4 := by
  apply le_antisymm
  · apply guessing.mixedMinmax_le (fun _ => (.barycenter : MixedStrategy Bool))
    intro x
    rw [guess_return]
    change 1 - (.barycenter : MixedStrategy Bool).weights x *
      (.barycenter : MixedStrategy Bool).weights x ≤ 3 / 4
    norm_num [StdSimplex.weights_barycenter_apply]
  · apply guessing.le_mixedMinmax
    intro α
    have mass (i : Fin 3) : (α i).weights true + (α i).weights false = 1 := by
      simpa only [Fintype.sum_bool] using (α i).total_of_fintype
    have aux (x : Bool) (hx : (α 1).weights x + (α 2).weights x ≤ 1) :
        3 / 4 ≤ guessing.expectedPayoff (deviate α 0 (.single x)) 0 := by
      rw [guess_return]
      have h₀ := add_nonneg ((α 1).weights_nonneg x) ((α 2).weights_nonneg x)
      nlinarith only [sq_nonneg ((α 1).weights x - (α 2).weights x),
        mul_self_le_mul_self h₀ hx]
    by_cases h : (α 1).weights true + (α 2).weights true ≤ 1
    · exact ⟨true, aux true h⟩
    · exact ⟨false, aux false (by linarith only [h, mass 1, mass 2])⟩

/-- If the two opponents can privately share one fair coin, every pure
reply earns only one half, strictly below independent minmax.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §3.8, footnote 20. -/
theorem shared_guess :
    ∃ μ : MixedStrategy guessing.Profile, ∀ x : guessing.strategy 0,
      (μ.iConvexComb fun a => guessing.payoff (deviate a 0 x) 0) = 1 / 2 := by
  refine ⟨(.barycenter : MixedStrategy Bool).map (fun b _ => b), ?_⟩
  intro x
  rw [iConvexComb_map, iConvexComb_eq_univ_sum]
  change Bool at x
  cases x <;> norm_num [guessing, StdSimplex.weights_barycenter_apply, Fintype.sum_bool]

end

end GameTheoryLib.Examples.MixedMinimaxPunishment
