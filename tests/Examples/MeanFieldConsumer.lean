import GameTheoryLib.MeanField
import GameTheoryLib.Population
import GameTheoryLib.Examples.MeanField
import Mathlib.Tactic.NormNum

open GameTheoryLib GameTheoryLib.MathlibExtras GameTheoryLib.Examples

-- Keep sections sorted alphabetically by topic.

section OwnersAndIntruders

open GameTheoryLib.Examples.OwnersAndIntruders GameTheoryLib.Examples.HawkDove

-- It is stable that owners fight and intruders give way, and also the opposite.
example (b : Bool) : game.toPopulationGame.IsEvolutionarilyStable
    (.single fun role => if role = b then 1 else 0) :=
  isEvolutionarilyStable_of_ne (by cases b <;> simp)

-- If animals know their role, the average payoff more than doubles.
example : 2 * (PopulationGame.matching descendants).groupPayoff balance balance <
    game.toPopulationGame.groupPayoff (.single fun role => if role then 1 else 0)
      (.single fun role => if role then 1 else 0) := by
  rw [groupPayoff_balance, groupPayoff_of_ne (by simp)]
  norm_num

-- Without roles, a population of hawks is not an equilibrium.
example : ¬ (PopulationGame.matching descendants).toMeanFieldGame.IsEquilibrium
    fun _ _ => .single 1 := by
  rw [isEquilibrium_without_roles_iff]
  intro h
  have := congrArg (fun x => x.weights 0) h
  simp [balance, Convexity.StdSimplex.duple] at this

end OwnersAndIntruders

section PushingCost

open GameTheoryLib.Examples.PushingCost

-- The transitions depend on the population. Otherwise the maximizer would be an equilibrium.
example : ¬ game.IsDecoupled := fun h =>
  not_isEquilibrium (isPotential.isEquilibrium_of_forall_le h sum_potential_le)

end PushingCost

section TwoSites

open GameTheoryLib.Examples.TwoSites MeanFieldGame Convexity

-- With moving cost one half and crowding cost one, a quarter of the population moves.
example (π : Policy 1 Bool Bool) : (game (1 / 2) 1).IsEquilibrium π ↔ share π = 1 / 4 := by
  rw [isEquilibrium_iff (by norm_num) (by norm_num) one_pos]
  norm_num

-- If moving costs as much as full crowding, staying is the equilibrium.
example : (game 1 1).IsEquilibrium fun _ _ => .single false := by
  rw [isEquilibrium_iff zero_le_one le_rfl one_pos]
  simp [share]

-- The same share solves the variational inequality over the flows.
example (π : Policy 1 Bool Bool) :
    SolvesVI (game 1 2).flowSet (game 1 2).costField ((game 1 2).flowPoint π) ↔
      share π = 1 / 4 := by
  rw [← isDecoupled.isEquilibrium_iff_solvesVI, isEquilibrium_iff (by norm_num) (by norm_num)
    two_pos]
  norm_num

-- All equilibria put the same share of people at each site.
example {π π' : Policy 1 Bool Bool} (h : (game 0 1).IsEquilibrium π)
    (h' : (game 0 1).IsEquilibrium π') :
    stateLaw ((game 0 1).flow π 1) = stateLaw ((game 0 1).flow π' 1) :=
  eq_of_isStrictAt isDecoupled (isMonotone zero_le_one) h h' (isStrictAt_one one_pos)

-- If players like company, the game cannot be monotone.
example : ¬ (game 0 (-1)).IsMonotone := by
  intro h
  have := h 1 (.single (true, true)) (.single (false, true))
  rw [crossGain_one] at this
  norm_num [stateLaw] at this

-- Even without monotone payoffs, a maximizer of the potential is an equilibrium.
example {π : Policy 1 Bool Bool}
    (h : ∀ π', ∑ t, potential 0 (-1) t ((game 0 (-1)).flow π' t) ≤
      ∑ t, potential 0 (-1) t ((game 0 (-1)).flow π t)) : (game 0 (-1)).IsEquilibrium π :=
  isPotential.isEquilibrium_of_forall_le isDecoupled h

-- With 10,000 players, no own-history deviation gains more than 0.0404. The bound uses the two
-- sites, not the four pairs of a site and an action.
example {π : Policy 1 Bool Bool} (h : (game 0 1).IsEquilibrium π) :
    ((game 0 1).withHistory.finiteGame (Fin 10000)).IsApproxNashEquilibrium (404 / 10000)
      fun _ => π.ignoreHistory := by
  have hN := (isPayoffLipschitz zero_le_one).isApproxNashEquilibrium (ι := Fin 10000)
    zero_le_one isDecoupled (isApproxEquilibrium_zero_iff.mpr h)
  have hsqrt : √(((Fintype.card Bool : ℝ) - 1) / Fintype.card (Fin 10000)) = 1 / 100 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  rw [hsqrt] at hN
  norm_num at hN ⊢
  exact hN

-- With moving cost one half, the best deviation gains exactly one over eight times `N`.
example {π : Policy 1 Bool Bool} (h : (game (1 / 2) 1).IsEquilibrium π) (N : ℕ) [NeZero N]
    {ε : ℝ} : ((game (1 / 2) 1).withHistory.finiteGame (Fin N)).IsApproxNashEquilibrium ε
      (fun _ => π.ignoreHistory) ↔ 1 / (8 * N) ≤ ε := by
  rw [isApproxNashEquilibrium_iff (by norm_num) (by norm_num) one_pos h, Fintype.card_fin,
    ← div_div]
  norm_num

-- After 98 rounds, 10,000 players gain at most 1.6404 by deviating. The guarantee is cautious: two
-- rounds already leave a gain below 0.056.
example {γ : ℕ → ℝ} {π β : ℕ → Policy 1 Bool Bool} (h : (game (1 / 2) 1).IsBestReplyRun γ π β)
    (hγ : ∀ k, γ k = 2 / (k + 2)) (h0 : share (π 0) = 0) :
    ((game (1 / 2) 1).withHistory.finiteGame (Fin 10000)).IsApproxNashEquilibrium (16404 / 10000)
      (fun _ => (π 98).ignoreHistory) ∧
    ((game (1 / 2) 1).withHistory.finiteGame (Fin 10000)).IsApproxNashEquilibrium (56 / 1000)
      (fun _ => (π 2).ignoreHistory) := by
  constructor
  · have hN := h.isApproxNashEquilibrium_last (ι := Fin 10000) isDecoupled isPotential
      (isPayoffLipschitz zero_le_one) zero_le_one (isConcaveOnSimplex_potential zero_le_one) hγ
      (K := 98) (by norm_num)
    have h1 : √((98 : ℕ) + 2 : ℝ) = 10 :=
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
    have h2 : √(((Fintype.card Bool : ℝ) - 1) / Fintype.card (Fin 10000)) = 1 / 100 := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
      norm_num
    rw [h1, h2] at hN
    norm_num at hN ⊢
    exact hN
  · rw [isApproxNashEquilibrium_two_rounds_iff h hγ h0]
    norm_num

end TwoSites
