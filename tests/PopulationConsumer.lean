import GameTheoryLib.Population
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Convexity GameTheoryLib GameTheoryLib.PopulationGame Filter
open scoped Topology

variable {A : Type*} {x p : StdSimplex ℝ A}

section Equilibrium

-- If all actions always earn the same, then every state is a Nash equilibrium.
example (c : StdSimplex ℝ A → ℝ) : IsNashEquilibrium ⟨fun x _ => c x⟩ x :=
  isNashEquilibrium_iff_forall_mem_support.mpr fun _ _ _ => le_rfl

-- In random matching, a Nash equilibrium of the population gives one in mixed strategies.
example {u : A → A → ℝ} (h : (matching u).IsNashEquilibrium x) :
    ∃ μ, (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.IsNashEquilibrium μ :=
  ⟨_, isNashEquilibrium_matching_iff.mp h⟩

-- Every symmetric game with two players and finitely many actions has a symmetric equilibrium in mixed
-- strategies.
example [Finite A] [Nonempty A] (u : A → A → ℝ) : ∃ x : MixedStrategy A,
    (TwoPlayerGame.mk u fun a b => u b a).toStrategicGame.mixedExtension.IsNashEquilibrium
      (fun | .row => x | .col => x) := by
  obtain ⟨x, hx⟩ := (matching u).exists_isNashEquilibrium (continuous_payoff_matching u)
  exact ⟨x, isNashEquilibrium_matching_iff.mp hx⟩

end Equilibrium

section Logit

-- A game that ignores the state has exactly one logit equilibrium, also if all actions are tied.
example [Finite A] [Nonempty A] (c : A → ℝ) :
    ∃! x, IsLogitEquilibrium ⟨fun _ => c⟩ 1 x :=
  IsContractive.existsUnique_isLogitEquilibrium (fun _ _ => le_rfl) one_pos fun _ =>
    continuous_const

-- Random matching always has a logit equilibrium, and it uses all actions.
example [Finite A] [Nonempty A] (u : A → A → ℝ) :
    ∃ x, (matching u).IsLogitEquilibrium 2 x ∧ ∀ a, 0 < x.weights a :=
  (exists_isLogitEquilibrium two_pos (continuous_payoff_matching u)).imp fun _ h =>
    ⟨h, h.weights_pos two_pos⟩

-- Two actions with the same payoff are used equally often.
example [Fintype A] [Nonempty A] {G : PopulationGame A} (h : G.IsLogitEquilibrium 1 x) {a b : A}
    (hab : G.payoff x a = G.payoff x b) : x.weights a = x.weights b := by
  rw [(isLogitEquilibrium_iff one_pos).mp h]
  simp [hab]

-- With two actions and a small weight of the entropy, a change gains little.
example {G : PopulationGame Bool} {x : StdSimplex ℝ Bool} (h : G.IsLogitEquilibrium (1 / 10) x)
    (a : Bool) : G.groupPayoff (.single a) x ≤ G.groupPayoff x x + 1 / 10 * Real.log 2 := by
  simpa using h.groupPayoff_le (by norm_num) (.single a)

-- A state that is a logit equilibrium for the weights `1 / (n + 1)` is a Nash equilibrium.
example [Finite A] {G : PopulationGame A} (hG : ∀ a, Continuous fun x => G.payoff x a)
    (h : ∀ n : ℕ, G.IsLogitEquilibrium (1 / (n + 1)) x) : G.IsNashEquilibrium x :=
  isNashEquilibrium_of_tendsto_isLogitEquilibrium hG (fun _ => by positivity) h
    tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds

-- The case without an entropy reward needs no finiteness.
example {A : Type*} {G : PopulationGame A} {x : StdSimplex ℝ A} (h : G.IsNashEquilibrium x) :
    G.IsLogitEquilibrium 0 x :=
  isLogitEquilibrium_zero.mpr h

end Logit

section Stability

variable {u : A → A → ℝ}

-- A state that is the only best reply to itself is evolutionarily stable in random matching.
example [Finite A]
    (h : ∀ y, y ≠ x → (matching u).groupPayoff y x < (matching u).groupPayoff x x) :
    (matching u).IsEvolutionarilyStable x := by
  refine isEvolutionarilyStable_matching_iff.mpr (resistsMutants_matching_iff.mpr
    ⟨fun y => ?_, fun y hy heq => absurd heq (h y hy).ne⟩)
  by_cases hy : y = x
  · rw [hy]
  · exact (h y hy).le

-- A strictly contractive game has at most one Nash equilibrium.
example {G : PopulationGame A} (h : G.IsStrictlyContractive) (hx : G.IsNashEquilibrium x)
    (hp : G.IsNashEquilibrium p) : p = x :=
  (h.isGloballyEvolutionarilyStable hx).eq_of_isNashEquilibrium hp

-- A symmetric zero-sum game has a symmetric equilibrium in mixed strategies.
example [Fintype A] [Nonempty A] (hu : ∀ a b, u a b = -u b a) :
    ∃ x, (matching u).IsNashEquilibrium x := by
  have h (x y : StdSimplex ℝ A) :
      (matching u).groupPayoff x y = -(matching u).groupPayoff y x := by
    simp only [groupPayoff_eq_sum, matching, MathlibExtras.iConvexComb_eq_univ_sum,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hu b a]
    ring
  refine IsContractive.exists_isNashEquilibrium (fun x y => ?_) (continuous_payoff_matching u)
  linarith [h x x, h y y, h x y]

end Stability

section Replicator

variable [Fintype A] {G : PopulationGame A} {K : ℝ}

-- A path that starts at a Nash equilibrium stays there.
example (hK : G.IsLipschitz K) (hp : G.IsNashEquilibrium p) {x : ℝ → StdSimplex ℝ A}
    (hx : G.IsReplicatorSolution x) (h₀ : x 0 = p) {t : ℝ} (ht : 0 ≤ t) : x t = p :=
  hx.eqOn hK hp.isReplicatorSolution h₀ ht

-- In random matching, let a stable state use every action. A path leads there from every state that
-- uses every action.
example {u : A → A → ℝ} (hK : ∀ a b, |u a b| ≤ K) (h : (matching u).ResistsMutants p)
    (hp : ∀ a, 0 < p.weights a) (y : StdSimplex ℝ A) (hy : ∀ a, 0 < y.weights a) :
    ∃ x, (matching u).IsReplicatorSolution x ∧ x 0 = y ∧ Tendsto x atTop (𝓝 p) := by
  obtain ⟨x, hx, rfl⟩ := (isLipschitz_matching hK).exists_isReplicatorSolution y
  exact ⟨x, hx, rfl, (h.isGloballyEvolutionarilyStable hp).tendsto (continuous_payoff_matching u)
    hx fun a _ => hy a⟩

-- A strictly dominated action becomes rare.
example (hG : ∀ a, Continuous fun x => G.payoff x a) {x : ℝ → StdSimplex ℝ A}
    (hx : G.IsReplicatorSolution x) {a b : A} (hab : ∀ y, G.payoff y a < G.payoff y b)
    (hb : 0 < (x 0).weights b) : ∀ᶠ t in atTop, (x t).weights a < 1 / 100 := by
  refine (hx.tendsto_weights_zero (q := .single b) hG (fun c hc => ?_)
    fun y => ?_).eventually_lt_const
    (by norm_num)
  · by_cases hcb : b = c
    · exact hcb ▸ hb
    · simp [hcb] at hc
  · rw [groupPayoff_single]
    exact hab y

-- If `a` is the only best reply to itself, then paths that start close to it converge to it.
example (hK : G.IsLipschitz K) {a : A}
    (h : ∀ b, b ≠ a → G.payoff (.single a) b < G.payoff (.single a) a) :
    ∀ᶠ y in 𝓝 (.single a), ∀ x, G.IsReplicatorSolution x → x 0 = y →
      Tendsto x atTop (𝓝 (.single a)) :=
  (isEvolutionarilyStable_single hK.continuous_payoff h).eventually_tendsto hK.continuous_payoff

end Replicator
