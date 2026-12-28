module

public import GameTheoryLib.MathlibExtras.EmpiricalLaw
public import GameTheoryLib.MeanField.Flow
public import GameTheoryLib.NormalForm.Potential.Approximate

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean field equilibria with finitely many players

With finitely many players, the population law is replaced by the empirical law of the
states and actions of all players, including the player whose payoff is computed.
Transitions and payoffs may both depend on it.

If transitions do not depend on the population, the players move independently. Then an
approximate mean field equilibrium is an approximate Nash equilibrium. A deviating
player may use their whole own history of states and actions, but does not observe the
other players. For Lipschitz payoffs the error is of order `1 / √N`. For payoffs that
are affine in the population law it is of order `1 / N`.
-/

namespace GameTheoryLib.MeanFieldGame

public section

open Convexity MathlibExtras

variable {T : ℕ} {X A : Type*}

section Definitions

variable (G : MeanFieldGame T X A) {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- The joint law of the states and actions of all players at each time. Given the present,
the players' next states and actions are independent. -/
@[expose] noncomputable def playersLaw (σ : ι → Policy T X A) :
    Fin (T + 1) → StdSimplex ℝ (ι → X × A) :=
  Fin.induction (independentProduct fun i => joint G.initial (σ i 0)) fun t p =>
    p.iConvexComb fun z => independentProduct fun i =>
      joint (G.transition t (z i).1 (z i).2 (empiricalLaw z)) (σ i t.succ)

variable (ι) in
/-- The game with the players `ι`, in which strategies are policies that depend on the time
and the player's own state. -/
@[expose] noncomputable def finiteGame : StrategicGame ι ℝ where
  strategy _ := Policy T X A
  payoff σ i := ∑ t, (G.playersLaw σ t).iConvexComb fun z =>
    G.payoff t (z i).1 (z i).2 (empiricalLaw z)

/-- Forget the past in a state that contains the player's own history. -/
@[expose] def current (z : (X × List (X × A)) × A) : X × A := (z.1.1, z.2)

/-- The same game in which a state also contains the list of the player's own earlier states
and actions, the latest first. A policy of this game may use the player's whole own history. -/
@[expose] noncomputable def withHistory : MeanFieldGame T (X × List (X × A)) A where
  initial := G.initial.map fun x => (x, [])
  transition t s a ν := (G.transition t s.1 a (ν.map current)).map fun x => (x, (s.1, a) :: s.2)
  payoff t s a ν := G.payoff t s.1 a (ν.map current)

/-- A policy that ignores the history. -/
@[expose] def Policy.ignoreHistory (π : Policy T X A) : Policy T (X × List (X × A)) A :=
  fun t s => π t s.1

/-- The payoffs are Lipschitz in the law of the statistic `s` of states and actions, in the
`ℓ¹` distance. This is the sum of the absolute differences of the weights, which is twice the
total variation distance. Use the identity for the joint law, and `Prod.fst` if payoffs only
depend on the population through the state law. -/
@[expose] def IsPayoffLipschitz {Y : Type*} [Fintype Y] (s : X × A → Y) (L : ℝ) : Prop :=
  ∀ t x a ν ν', |G.payoff t x a ν - G.payoff t x a ν'| ≤ L * l1Dist (ν.map s) (ν'.map s)

end Definitions

variable {G : MeanFieldGame T X A} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {π : Policy T X A} {ε₀ : ℝ}

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
@[simp] theorem withHistory_payoff (t : Fin (T + 1)) (s : X × List (X × A)) (a : A)
    (ν : StdSimplex ℝ ((X × List (X × A)) × A)) :
    G.withHistory.payoff t s a ν = G.payoff t s.1 a (ν.map current) := rfl

/-- The payoff is the sum over time of the expected payoffs against the empirical law. -/
theorem finiteGame_payoff (σ : ι → Policy T X A) (i : ι) : (G.finiteGame ι).payoff σ i =
    ∑ t, (G.playersLaw σ t).iConvexComb fun z =>
      G.payoff t (z i).1 (z i).2 (empiricalLaw z) := rfl

/-- If transitions do not depend on the population, the players are independent, and each
moves as in the mean field game. -/
theorem IsDecoupled.playersLaw_eq (hG : G.IsDecoupled) (σ : ι → Policy T X A)
    (t : Fin (T + 1)) :
    G.playersLaw σ t = independentProduct fun i => G.flow (σ i) t := by
  induction t using Fin.induction with
  | zero => rfl
  | succ t ih =>
    refine (Fin.induction_succ ..).trans ?_
    change (G.playersLaw σ t.castSucc).iConvexComb _ = _
    rw [ih]
    have h (z : ι → X × A) (i : ι) : joint (G.transition t (z i).1 (z i).2 (empiricalLaw z))
        (σ i t.succ) = joint (G.transition t (z i).1 (z i).2 (G.flow (σ i) t.castSucc))
          (σ i t.succ) := by
      rw [hG]
    simp only [h]
    rw [iConvexComb_independentProduct_kernel (fun i => G.flow (σ i) t.castSucc) fun i w =>
      joint (G.transition t w.1 w.2 (G.flow (σ i) t.castSucc)) (σ i t.succ)]
    congr 1
    funext i
    rw [flow_succ, joint, nextState, ← iConvexComb_assoc]
    rfl

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- The next state still ignores the population if the state contains the history. -/
theorem IsDecoupled.withHistory (hG : G.IsDecoupled) : G.withHistory.IsDecoupled :=
  fun t s a ν ν' => by simp only [MeanFieldGame.withHistory, hG t s.1 a (ν.map current)
    (ν'.map current)]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private theorem stateLaw_map_current (m : StdSimplex ℝ ((X × List (X × A)) × A)) :
    stateLaw (m.map current) = (stateLaw m).map Prod.fst := by
  simp only [stateLaw, StdSimplex.map_map]
  rfl

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
private theorem map_fst_nextState (t : Fin T) (ν m : StdSimplex ℝ ((X × List (X × A)) × A)) :
    (G.withHistory.nextState t ν m).map Prod.fst =
      G.nextState t (ν.map current) (m.map current) := by
  simp only [nextState, withHistory, map_iConvexComb, iConvexComb_map]
  refine iConvexComb_congr fun _ _ => ?_
  simp only [Function.comp_apply, StdSimplex.map_map]
  exact StdSimplex.map_id _

/-- A policy that ignores the history has the same flow as in the original game. -/
theorem flow_ignoreHistory (t : Fin (T + 1)) :
    (G.withHistory.flow π.ignoreHistory t).map current = G.flow π t := by
  have h (μ : StdSimplex ℝ (X × List (X × A))) (κ : X → MixedStrategy A) :
      (joint μ fun s => κ s.1).map current = joint (μ.map Prod.fst) κ := by
    simp only [joint, map_iConvexComb, iConvexComb_map]
    refine iConvexComb_congr fun _ _ => ?_
    simp only [Function.comp_apply, StdSimplex.map_map]
    rfl
  induction t using Fin.induction with
  | zero =>
    refine (h _ (π 0)).trans ?_
    rw [withHistory, StdSimplex.map_map, flow_zero]
    exact congrArg (joint · (π 0)) (StdSimplex.map_id _)
  | succ t ih =>
    rw [flow_succ, flow_succ, ← ih, ← map_fst_nextState]
    exact h _ (π t.succ)

/-- The states and actions of a player who uses their own history form a feasible flow. -/
theorem IsDecoupled.map_current_mem_feasibleFlows (hG : G.IsDecoupled)
    (ρ : Policy T (X × List (X × A)) A) (ν : Flow T X A) :
    (fun t => (G.withHistory.flow ρ t).map current) ∈ G.feasibleFlows ν := by
  refine ⟨?_, fun t => ?_⟩
  · rw [stateLaw_map_current, flow_zero, stateLaw_joint, MeanFieldGame.withHistory,
      StdSimplex.map_map]
    exact StdSimplex.map_id _
  · dsimp only
    rw [stateLaw_map_current, flow_succ, stateLaw_joint, map_fst_nextState]
    simp only [nextState, hG t _ _ (ν t.castSucc)
      ((G.withHistory.flow ρ t.castSucc).map current)]

/-- A profile of policies that ignore the histories earns as much as in the game where
strategies only depend on the player's own state. -/
theorem IsDecoupled.payoff_ignoreHistory (hG : G.IsDecoupled) (σ : ι → Policy T X A) (i : ι) :
    (G.withHistory.finiteGame ι).payoff (fun j => (σ j).ignoreHistory) i =
      (G.finiteGame ι).payoff σ i := by
  rw [finiteGame_payoff, finiteGame_payoff]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hG.withHistory.playersLaw_eq, hG.playersLaw_eq]
  simp only [← flow_ignoreHistory (G := G) (π := σ _)]
  rw [← map_independentProduct _ fun _ => current, iConvexComb_map]
  refine iConvexComb_congr fun z _ => ?_
  rw [withHistory_payoff, map_empiricalLaw]
  rfl

/-- The expected payoff differs from the mean field payoff by the expected distance between
the empirical law and the population law. Nothing is assumed on how player `i` acts. -/
private theorem abs_payoff_sub_value_le {Y : Type*} [Fintype Y] {s : X × A → Y} {η L δ : ℝ}
    (hL : 0 ≤ L) (hr : ∀ t x a ν ν', |G.payoff t x a ν - G.payoff t x a ν'| ≤
      η + L * l1Dist (ν.map s) (ν'.map s)) (hG : G.IsDecoupled)
    (σ : ι → Policy T (X × List (X × A)) A) (m : Flow T X A) (i : ι)
    (hδ : ∀ t, ((independentProduct fun j => G.withHistory.flow (σ j) t).iConvexComb fun z =>
      l1Dist (empiricalLaw fun j => s (current (z j))) ((m t).map s)) ≤ δ) :
    |(G.withHistory.finiteGame ι).payoff σ i -
      G.value m fun t => (G.withHistory.flow (σ i) t).map current| ≤
        (T + 1) * (η + L * δ) := by
  have hterm (t : Fin (T + 1)) :
      |((G.withHistory.playersLaw σ t).iConvexComb fun z =>
          G.withHistory.payoff t (z i).1 (z i).2 (empiricalLaw z)) -
        ((G.withHistory.flow (σ i) t).map current).iConvexComb
          fun w => G.payoff t w.1 w.2 (m t)| ≤ η + L * δ := by
    rw [hG.withHistory.playersLaw_eq, iConvexComb_map,
      ← iConvexComb_independentProduct_apply (fun j => G.withHistory.flow (σ j) t) i,
      ← iConvexComb_sub]
    refine (abs_iConvexComb_le _ _).trans ((iConvexComb_mono fun z _ =>
      hr t _ _ _ _).trans ?_)
    simp only [map_empiricalLaw, add_comm η]
    rw [iConvexComb_add_const, iConvexComb_const_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hδ t) hL) η
  rw [finiteGame_payoff, value, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun t _ => hterm t).trans_eq ?_)
  simp [mul_add]

/-- The comparison behind the bounds: an error `δ₀` for the common policy and an error `δ₁`
for deviations add up. -/
private theorem isApproxNash_of_abs_le (hG : G.IsDecoupled) (hπ : G.IsApproxEquilibrium ε₀ π)
    {δ₀ δ₁ : ℝ}
    (h₀ : ∀ i, |(G.withHistory.finiteGame ι).payoff (fun _ => π.ignoreHistory) i -
      G.value (G.flow π) fun t => (G.withHistory.flow π.ignoreHistory t).map current| ≤ δ₀)
    (h₁ : ∀ i (σ : ι → Policy T (X × List (X × A)) A), (∀ j ≠ i, σ j = π.ignoreHistory) →
      |(G.withHistory.finiteGame ι).payoff σ i -
        G.value (G.flow π) fun t => (G.withHistory.flow (σ i) t).map current| ≤ δ₁) :
    (G.withHistory.finiteGame ι).IsApproxNashEquilibrium (ε₀ + (δ₀ + δ₁))
      fun _ => π.ignoreHistory := by
  intro i (ρ : Policy T (X × List (X × A)) A)
  have hdev := isApproxEquilibrium_iff_flow.mp hπ _ (hG.map_current_mem_feasibleFlows ρ _)
  have h1 := (abs_le.mp (h₁ i (Function.update (fun _ => π.ignoreHistory) i ρ)
    fun j hj => Function.update_of_ne hj _ _)).2
  rw [Function.update_self] at h1
  have h0 : -δ₀ ≤ (G.withHistory.finiteGame ι).payoff (fun _ => π.ignoreHistory) i -
      G.value (G.flow π) (G.flow π) := by
    simpa only [flow_ignoreHistory] using (abs_le.mp (h₀ i)).1
  have hle : δ₁ + G.value (G.flow π) (fun t => (G.withHistory.flow ρ t).map current) ≤
      (G.withHistory.finiteGame ι).payoff (fun _ => π.ignoreHistory) i + (ε₀ + (δ₀ + δ₁)) := by
    linarith
  exact (sub_le_iff_le_add.mp h1).trans hle

/-- The Lipschitz bound with an additional error `η` in the payoffs. -/
private theorem isApproxNash_of_add_mul_l1Dist {Y : Type*} [Fintype Y] {s : X × A → Y} {η L : ℝ}
    (hL : 0 ≤ L) (hr : ∀ t x a ν ν', |G.payoff t x a ν - G.payoff t x a ν'| ≤
      η + L * l1Dist (ν.map s) (ν'.map s)) (hG : G.IsDecoupled)
    (hπ : G.IsApproxEquilibrium ε₀ π) :
    (G.withHistory.finiteGame ι).IsApproxNashEquilibrium
      (ε₀ + ((T + 1) * (η + L * √(((Fintype.card Y : ℝ) - 1) / Fintype.card ι)) +
        (T + 1) * (η + L * (√(((Fintype.card Y : ℝ) - 1) / Fintype.card ι) +
          2 / Fintype.card ι)))) fun _ => π.ignoreHistory := by
  have hlaw (t : Fin (T + 1)) : (G.withHistory.flow π.ignoreHistory t).map
      (fun z => s (current z)) = (G.flow π t).map s := by
    rw [← flow_ignoreHistory (G := G) (π := π) t, StdSimplex.map_map]
  refine isApproxNash_of_abs_le hG hπ (fun i => ?_) fun i σ hσ => ?_
  · exact abs_payoff_sub_value_le hL hr hG _ _ i fun t =>
      iConvexComb_l1Dist_empiricalLaw_le (fun _ => G.withHistory.flow π.ignoreHistory t)
        (fun _ z => s (current z)) fun _ => hlaw t
  · exact abs_payoff_sub_value_le hL hr hG σ (G.flow π) i fun t =>
      iConvexComb_l1Dist_empiricalLaw_le_of_ne (fun j => G.withHistory.flow (σ j) t)
        (fun _ z => s (current z)) i fun j hj => by rw [hσ j hj]; exact hlaw t

/-- For Lipschitz payoffs and decoupled transitions, an approximate mean field equilibrium is
an approximate Nash equilibrium between `N` players. The deviating player may use their
whole own history of states and actions, but does not observe the other players.

The error is `ε₀ + (T + 1) L (2 √((d - 1) / N) + 2 / N)`. Here `L` is the Lipschitz constant in
the `ℓ¹` distance between laws of a statistic with `d` values. If payoffs depend on the
population through the state law only, `d` is the number of states.

The order `1 / √N` is known: Theorem 23 of Muller et al., *Learning Correlated Equilibria in
Mean-Field Games* (preprint, arXiv:2208.10138, 2022), has it for (coarse) correlated
equilibria and payoffs that are Lipschitz in the Euclidean norm. Its constant does not depend on
the number of states, while the factor `√(d - 1)` appears here. A published result for
discounted games, without a rate, is Theorem 4.1 of Saldi, Başar & Raginsky, *Markov–Nash
Equilibria in Mean-Field Games with Discounted Cost* (2018). There, transitions can also
depend on the law of the states.

Reference: Guo & Laurière, *Optimization Frameworks & Learning Algorithms for
Discrete-Time Mean Field Games* (preprint, arXiv:2611.01754, 2026), Theorem 2.1, for
continuous payoffs and without a rate. -/
theorem IsPayoffLipschitz.isApproxNashEquilibrium {Y : Type*} [Fintype Y] {s : X × A → Y}
    {L : ℝ} (hr : G.IsPayoffLipschitz s L) (hL : 0 ≤ L) (hG : G.IsDecoupled)
    (hπ : G.IsApproxEquilibrium ε₀ π) :
    (G.withHistory.finiteGame ι).IsApproxNashEquilibrium
      (ε₀ + (T + 1) * L * (2 * √(((Fintype.card Y : ℝ) - 1) / Fintype.card ι) +
        2 / Fintype.card ι)) fun _ => π.ignoreHistory := by
  have h := isApproxNash_of_add_mul_l1Dist (ι := ι) (η := 0) hL
    (fun t x a ν ν' => by simpa using hr t x a ν ν') hG hπ
  exact fun i ρ => (h i ρ).trans_eq (by ring)

/-- For continuous payoffs with finitely many states and actions and decoupled transitions,
the additional error vanishes as the number of players grows. The source allows deviations that
use the player's own state only. `isApproxNashEquilibrium_of_withHistory` covers this case.

Reference: Guo & Laurière, *Optimization Frameworks & Learning Algorithms for
Discrete-Time Mean Field Games* (preprint, arXiv:2611.01754, 2026), Theorem 2.1. -/
theorem IsDecoupled.exists_forall_isApproxNashEquilibrium [Finite X] [Finite A]
    (hG : G.IsDecoupled) (hc : ∀ t x a, Continuous (G.payoff t x a))
    (hπ : G.IsApproxEquilibrium ε₀ π) {ε : ℝ} (hε : ε₀ < ε) :
    ∃ N₀, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      (G.withHistory.finiteGame (Fin N)).IsApproxNashEquilibrium ε fun _ => π.ignoreHistory := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite A
  have hT : (0 : ℝ) < T + 1 := by positivity
  let η := (ε - ε₀) / (4 * (T + 1))
  have hη : 0 < η := div_pos (sub_pos.mpr hε) (by positivity)
  choose C hC0 hC using fun z : Fin (T + 1) × X × A =>
    exists_abs_sub_le_add_mul_l1Dist (hc z.1 z.2.1 z.2.2) hη
  let L := ∑ z, C z
  have hL : 0 ≤ L := Finset.sum_nonneg fun z _ => hC0 z
  have hr (t x a) (ν ν' : StdSimplex ℝ (X × A)) : |G.payoff t x a ν - G.payoff t x a ν'| ≤
      η + L * l1Dist (ν.map id) (ν'.map id) := by
    rw [StdSimplex.map_id, StdSimplex.map_id]
    refine (hC (t, x, a) ν ν').trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_
      (l1Dist_nonneg _ _)) η)
    exact Finset.single_le_sum (f := C) (fun z _ => hC0 z) (Finset.mem_univ (t, x, a))
  let d : ℝ := Fintype.card (X × A) - 1
  have hlim : Filter.Tendsto (fun N : ℕ => L * (2 * √(d / N) + 2 / N)) Filter.atTop (nhds 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat d)
    have h2 := ((h1.const_mul 2).add (tendsto_const_div_atTop_nhds_zero_nat 2)).const_mul L
    simpa using h2
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds
    (show 0 < 2 * η by positivity)))
  refine ⟨N₀, fun N _ hN i ρ => ?_⟩
  refine (isApproxNash_of_add_mul_l1Dist (ι := Fin N) hL hr hG hπ i ρ).trans
    (add_le_add_right ?_ _)
  have hsmall := mul_lt_mul_of_pos_left (hN₀ N hN) hT
  have hval : (T + 1) * (4 * η) = ε - ε₀ := by
    simp only [η]
    field_simp
  rw [Fintype.card_fin]
  linarith

/-- For payoffs that are affine in the population law, the `N`-player payoff against the
common policy is an exact average. With weight `1 / N` players meet themselves, and otherwise
they face the population flow. -/
theorem IsDecoupled.payoff_of_affine {C : Fin (T + 1) → X → A → X × A → ℝ}
    (hG : G.IsDecoupled) (hC : ∀ t x a ν, G.payoff t x a ν = ν.iConvexComb (C t x a))
    (σ : ι → Policy T (X × List (X × A)) A) (i : ι)
    (hσ : ∀ j ≠ i, σ j = π.ignoreHistory) :
    (G.withHistory.finiteGame ι).payoff σ i =
      (Fintype.card ι : ℝ)⁻¹ * (∑ t, ((G.withHistory.flow (σ i) t).map current).iConvexComb
        fun w => C t w.1 w.2 w) +
      (1 - (Fintype.card ι : ℝ)⁻¹) *
        G.value (G.flow π) fun t => (G.withHistory.flow (σ i) t).map current := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [finiteGame_payoff, value, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  let p (j : ι) := G.withHistory.flow (σ j) t
  let F (a b : (X × List (X × A)) × A) : ℝ := C t (current a).1 (current a).2 (current b)
  let V (a : (X × List (X × A)) × A) : ℝ := G.payoff t (current a).1 (current a).2 (G.flow π t)
  have hpay (z : ι → (X × List (X × A)) × A) :
      G.withHistory.payoff t (z i).1 (z i).2 (empiricalLaw z) =
        (Fintype.card ι : ℝ)⁻¹ * ∑ j, F (z i) (z j) := by
    rw [withHistory_payoff, hC, map_empiricalLaw, iConvexComb_empiricalLaw, div_eq_inv_mul]
    rfl
  have hother (j : ι) (hj : j ≠ i) :
      ((independentProduct p).iConvexComb fun z => F (z i) (z j)) = (p i).iConvexComb V := by
    rw [iConvexComb_independentProduct_pair p hj]
    refine iConvexComb_congr fun a _ => ?_
    simp only [V, p, hσ j hj]
    rw [hC, ← flow_ignoreHistory (G := G) (π := π) t, iConvexComb_map]
  have hsum : (∑ j, (independentProduct p).iConvexComb fun z => F (z i) (z j)) =
      ((p i).iConvexComb fun a => F a a) +
        ((Fintype.card ι : ℝ) - 1) * (p i).iConvexComb V := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      iConvexComb_independentProduct_apply p i fun a => F a a,
      Finset.sum_congr rfl fun j hj => hother j (Finset.ne_of_mem_erase hj),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hG.withHistory.playersLaw_eq, iConvexComb_map, iConvexComb_map]
  simp only [hpay]
  rw [iConvexComb_const_mul, iConvexComb_finsetSum, hsum]
  change _ = (Fintype.card ι : ℝ)⁻¹ * ((p i).iConvexComb fun a => F a a) +
    (1 - (Fintype.card ι : ℝ)⁻¹) * (p i).iConvexComb V
  field_simp

private theorem abs_payoff_sub_value_le_of_affine {C : Fin (T + 1) → X → A → X × A → ℝ} {D : ℝ}
    (hC : ∀ t x a ν, G.payoff t x a ν = ν.iConvexComb (C t x a))
    (hD : ∀ t x a z z', |C t x a z - C t x a z'| ≤ D) (hG : G.IsDecoupled)
    (σ : ι → Policy T (X × List (X × A)) A) (i : ι)
    (hσ : ∀ j ≠ i, σ j = π.ignoreHistory) :
    |(G.withHistory.finiteGame ι).payoff σ i -
      G.value (G.flow π) fun t => (G.withHistory.flow (σ i) t).map current| ≤
        (T + 1) * D / Fintype.card ι := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let m : Flow T X A := fun t => (G.withHistory.flow (σ i) t).map current
  have hdiag : |(∑ t, (m t).iConvexComb fun w => C t w.1 w.2 w) - G.value (G.flow π) m| ≤
      (T + 1) * D := by
    rw [value, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ => ?_).trans_eq
      (by simp : ∑ _ : Fin (T + 1), D = (T + 1) * D))
    rw [← iConvexComb_sub]
    refine (abs_iConvexComb_le _ _).trans
      ((iConvexComb_mono fun w _ => ?_).trans_eq (iConvexComb_const _ D))
    have hconst : C t w.1 w.2 w = (G.flow π t).iConvexComb fun _ => C t w.1 w.2 w :=
      (iConvexComb_const _ _).symm
    rw [hconst, hC, ← iConvexComb_sub]
    exact (abs_iConvexComb_le _ _).trans ((iConvexComb_mono fun w' _ =>
      hD t _ _ w w').trans_eq (iConvexComb_const _ D))
  rw [hG.payoff_of_affine hC σ i hσ]
  have hring (a b : ℝ) : (Fintype.card ι : ℝ)⁻¹ * a + (1 - (Fintype.card ι : ℝ)⁻¹) * b - b =
      (a - b) / Fintype.card ι := by ring
  rw [hring, abs_div, abs_of_pos hn]
  exact div_le_div_of_nonneg_right hdiag hn.le

/-- If payoffs are affine in the population law, the additional error is of order `1 / N`.
Here `D` bounds how much the payoff changes if the whole population moves from one state and
action to another. An additive constant can be included in the coefficients `C`. -/
theorem IsDecoupled.isApproxNashEquilibrium_of_affine {C : Fin (T + 1) → X → A → X × A → ℝ}
    {D : ℝ} (hG : G.IsDecoupled) (hC : ∀ t x a ν, G.payoff t x a ν = ν.iConvexComb (C t x a))
    (hD : ∀ t x a z z', |C t x a z - C t x a z'| ≤ D) (hπ : G.IsApproxEquilibrium ε₀ π) :
    (G.withHistory.finiteGame ι).IsApproxNashEquilibrium
      (ε₀ + 2 * (T + 1) * D / Fintype.card ι) fun _ => π.ignoreHistory := by
  have h := isApproxNash_of_abs_le (ι := ι) hG hπ
    (fun i => abs_payoff_sub_value_le_of_affine hC hD hG _ i fun _ _ => rfl)
    fun i σ hσ => abs_payoff_sub_value_le_of_affine hC hD hG σ i hσ
  exact fun i ρ => (h i ρ).trans_eq (by ring)

/-- If ignoring the history is an approximate Nash equilibrium against deviations that use the
player's whole own history, it is one against deviations that only use the own state. -/
theorem IsDecoupled.isApproxNashEquilibrium_of_withHistory (hG : G.IsDecoupled) {ε : ℝ}
    (h : (G.withHistory.finiteGame ι).IsApproxNashEquilibrium ε fun _ => π.ignoreHistory) :
    (G.finiteGame ι).IsApproxNashEquilibrium ε fun _ => π := by
  intro i (ρ : Policy T X A)
  have hdev := h i ρ.ignoreHistory
  have hupd : (fun j => (Function.update (fun _ : ι => π) i ρ j).ignoreHistory) =
      Function.update (fun _ => π.ignoreHistory) i ρ.ignoreHistory := by
    funext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  have hσ := hG.payoff_ignoreHistory (Function.update (fun _ : ι => π) i ρ) i
  rw [hupd] at hσ
  exact (hσ.symm.trans_le hdev).trans_eq
    (congrArg (· + ε) (hG.payoff_ignoreHistory (fun _ : ι => π) i))

end

end GameTheoryLib.MeanFieldGame
