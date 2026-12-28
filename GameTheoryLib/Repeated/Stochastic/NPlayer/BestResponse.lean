module

public import GameTheoryLib.NormalForm.Potential.Approximate
public import GameTheoryLib.Repeated.Stochastic.NPlayer.Paths

import GameTheoryLib.MathlibExtras.DiscountedTrajectory
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Best responses and Nash policies

In a Nash policy no player gains by changing their stationary policy, from any
first state. If an action improves a player's payoff in one step at some state,
then always playing it there improves the value from this state and lowers no
other value. So a deterministic policy with the largest sum of values cannot be
improved in one step. Such a policy is optimal against stationary opponents,
even among strategies that depend on the whole past.
-/

namespace GameTheoryLib.StochasticGame

public section

open Convexity Function MathlibExtras

variable {N S : Type*} {A : N → Type*} [Fintype N] [DecidableEq N]
  (G : StochasticGame N S A)

/-- Player `i`'s expected payoff from playing `a` at the first date in state `s`, when the
other players follow `π` and everyone follows `π` afterwards. -/
@[expose] noncomputable def actionValue (π : Policy S A) (i : N) (s : S) (a : A i) : ℝ :=
  (G.auxiliary (G.value π) s).expectedPayoff (update (fun j => π j s) i (.single a)) i

private theorem expectedPayoff_auxiliary_update (π : Policy S A) (i : N) (s : S)
    (p : MixedStrategy (A i)) :
    (G.auxiliary (G.value π) s).expectedPayoff (update (fun j => π j s) i p) i =
      p.iConvexComb (G.actionValue π i s) :=
  (G.auxiliary (G.value π) s).expectedPayoff_update (fun j => π j s) i p

omit [Fintype N] in
private theorem update_policy_apply (π : Policy S A) (i : N) (q : S → MixedStrategy (A i))
    (s : S) : (fun j => update π i q j s) = update (fun j => π j s) i (q s) := by
  funext j
  rcases eq_or_ne j i with rfl | h
  · rw [update_self, update_self]
  · rw [update_of_ne h, update_of_ne h]

private theorem iConvexComb_le {ι : Type*} (p : StdSimplex ℝ ι) {f : ι → ℝ} {c : ℝ}
    (h : ∀ i, f i ≤ c) : p.iConvexComb f ≤ c :=
  (iConvexComb_mono fun i _ => h i).trans_eq (iConvexComb_const p c)

section Value

variable [Finite S] {G} {π : Policy S A} {i : N}

/-- A value is the average of the action values under the player's own mixed action. -/
theorem value_eq_iConvexComb_actionValue (G : StochasticGame N S A) (π : Policy S A) (s : S)
    (i : N) : G.value π s i = (π i s).iConvexComb (G.actionValue π i s) := by
  rw [← expectedPayoff_auxiliary_update, G.value_eq]
  exact congrArg (fun μ => (G.auxiliary (G.value π) s).expectedPayoff μ i)
    (update_eq_self i fun j => π j s).symm

/-- When player `i` changes their policy from `π i` to `q`, their value changes by the
discounted sum of the one-step gains, along the chain of the new policy.

Reference: Zhang, Ren & Li, *Gradient Play in Stochastic Games: Stationary Points, Convergence,
and Sample Complexity* (arXiv:2106.00198v5), Lemma 2, with a normalized law of the visits. -/
theorem value_update_sub (G : StochasticGame N S A) (π : Policy S A) (i : N)
    (q : S → MixedStrategy (A i)) (s : S) :
    G.value (update π i q) s i - G.value π s i =
      discountedSum (G.nextState (update π i q)) G.discount
        (fun y => (q y).iConvexComb (G.actionValue π i y) - G.value π y i) s := by
  have h := congrFun (discountedSum_sub (P := G.nextState (update π i q)) G.abs_discount_lt_one
    (fun y => (G.stateGame y).expectedPayoff (fun j => update π i q j y) i)
    fun y => G.value π y i) s
  refine h.trans (congrArg (fun f => discountedSum _ _ f s) (funext fun y => ?_))
  rw [← G.expectedPayoff_auxiliary (update π i q) (G.value π) y i, update_policy_apply]
  exact congrArg (· - G.value π y i) (G.expectedPayoff_auxiliary_update π i y (q y))

/-- If no state has a one-step loss from `q`, then the value of `q` is at least the payoff
from playing `q` once and `π` afterwards. -/
theorem iConvexComb_actionValue_le_value {q : S → MixedStrategy (A i)}
    (h : ∀ y, G.value π y i ≤ (q y).iConvexComb (G.actionValue π i y)) (s : S) :
    (q s).iConvexComb (G.actionValue π i s) ≤ G.value (update π i q) s i := by
  have := le_discountedSum (P := G.nextState (update π i q)) G.discount_nonneg G.discount_lt_one
    (f := fun y => (q y).iConvexComb (G.actionValue π i y) - G.value π y i)
    (fun y => sub_nonneg.mpr (h y)) s
  rw [← G.value_update_sub π i q s] at this
  exact (sub_le_sub_iff_right _).mp this

/-- If `a` improves on `π` in one step at `s`, then always playing `a` at `s` strictly raises
the value from `s` and lowers no other value. -/
theorem value_lt_value_update_single [DecidableEq S] {s : S} {a : A i}
    (h : G.value π s i < G.actionValue π i s a) :
    (∀ y, G.value π y i ≤ G.value (update π i (update (π i) s (.single a))) y i) ∧
      G.value π s i < G.value (update π i (update (π i) s (.single a))) s i := by
  have hq (y : S) : G.value π y i ≤
      (update (π i) s (.single a) y).iConvexComb (G.actionValue π i y) := by
    rcases eq_or_ne y s with rfl | hy
    · rw [update_self, iConvexComb_single]
      exact h.le
    · rw [update_of_ne hy]
      exact (G.value_eq_iConvexComb_actionValue π y i).le
  refine ⟨fun y => (hq y).trans (iConvexComb_actionValue_le_value hq y), h.trans_le ?_⟩
  have := iConvexComb_actionValue_le_value hq s
  rwa [update_self, iConvexComb_single] at this

omit [Finite S] in
/-- If a deterministic policy of player `i` has the largest sum of values over all first
states, then no action improves on it in one step at any state. -/
theorem actionValue_le_of_sum_le [Fintype S] {d : S → A i} (hd : π i = fun s => .single (d s))
    (h : ∀ d' : S → A i, ∑ s, G.value (update π i fun s => .single (d' s)) s i ≤
      ∑ s, G.value π s i) (s : S) (a : A i) : G.actionValue π i s a ≤ G.value π s i := by
  classical
  by_contra! hlt
  obtain ⟨hle, hs⟩ := value_lt_value_update_single hlt
  have hsum := Finset.sum_lt_sum (fun y _ => hle y) ⟨s, Finset.mem_univ s, hs⟩
  have he : update (π i) s (.single a) = fun y => .single (update d s a y) := by
    rw [hd]
    exact (comp_update (StdSimplex.single (R := ℝ)) d s a).symm
  rw [he] at hsum
  exact (h _).not_gt hsum

end Value

section Strategies

variable [Finite S] [∀ i, Finite (A i)]

/-- If player `i`'s one-step payoff followed by `v` never exceeds `v` in the current state,
after any history, then `v` bounds their expected discounted payoff. -/
theorem discountedPayoff_le (σ : ∀ j, Strategy S A j) (i : N) (v : S → N → ℝ)
    (h : ∀ n (a : History S A n),
      (G.auxiliary v (current a)).expectedPayoff (fun j => σ j n a) i ≤ v (current a) i) (s : S) :
    G.discountedPayoff s σ i ≤ v s i := by
  obtain ⟨R, hR⟩ := (Set.finite_range fun z : S × ∀ j, A j => |G.payoff z.1 z.2 i|).bddAbove
  obtain ⟨B, hB⟩ := (Set.finite_range fun y => |v y i|).bddAbove
  refine Trajectory.integral_tsum_le _
    (r := fun n u (z : Step S A) => G.payoff (current (s, u)) z.action i)
    (W := fun n u => v (current (s, u)) i) G.discount_nonneg G.discount_lt_one
    (fun n u z => hR ⟨(current (s, u), z.action), rfl⟩) (fun n u => hB ⟨current (s, u), rfl⟩)
    fun n u => ?_
  refine le_trans (le_of_eq ?_) (h n (s, u))
  have hs (z : Step S A) :
      current ((s, Fin.snoc u z) : History S A (n + 1)) = z.next :=
    congrArg Step.next (Fin.snoc_last (α := fun _ => Step S A) z u)
  simp_rw [hs]
  rw [stepDist_average]
  refine Eq.trans ?_ (iConvexComb_independentProduct _ _)
  refine iConvexComb_congr fun a _ => ?_
  simp only [add_comm (G.payoff _ _ _), auxiliary]
  rw [iConvexComb_add_const, iConvexComb_const_mul]

variable {G} {π : Policy S A} {i : N}

/-- If no action improves on `π` in one step at any state, then player `i` cannot gain from
any strategy, even one that depends on the whole past. -/
theorem discountedPayoff_update_le (h : ∀ s a, G.actionValue π i s a ≤ G.value π s i)
    (τ : Strategy S A i) (s : S) :
    G.discountedPayoff s (update (fun j => stationary (π j)) i τ) i ≤ G.value π s i := by
  refine G.discountedPayoff_le _ i (G.value π) (fun n a => ?_) s
  have hu : (fun j => update (fun j => stationary (π j)) i τ j n a) =
      update (fun j => π j (current a)) i (τ n a) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj, stationary]
  rw [hu]
  exact (G.expectedPayoff_auxiliary_update π i _ _).trans_le (iConvexComb_le _ (h _))

/-- Against stationary opponents, one deterministic stationary policy is optimal from every
first state, among all strategies. The player can observe all past actions and states.

Reference: Shapley, *Stochastic Games* (1953), Theorem 2, for two players with opposite
payoffs. Leonardos, Overman, Panageas & Piliouras, *Global Convergence of Multi-Agent Policy
Gradient in Markov Potential Games* (arXiv:2106.01969v4), proof of Theorem 3.1, use this fact
without proof for stationary policies. -/
theorem exists_deterministic_bestResponse (G : StochasticGame N S A) (π : Policy S A) (i : N) :
    ∃ d : S → A i, ∀ s (τ : Strategy S A i),
      G.discountedPayoff s (update (fun j => stationary (π j)) i τ) i ≤
        G.value (update π i fun s => .single (d s)) s i := by
  let := Fintype.ofFinite S
  have : Nonempty (S → A i) := ⟨fun s => (π i s).nonempty.some⟩
  obtain ⟨d, hd⟩ := Finite.exists_max fun d : S → A i =>
    ∑ s, G.value (update π i fun s => .single (d s)) s i
  refine ⟨d, fun s τ => ?_⟩
  have h := discountedPayoff_update_le (π := update π i fun s => .single (d s))
    (actionValue_le_of_sum_le (d := d) (update_self ..) fun d' => by
      rw [update_idem]
      exact hd d') τ s
  have hu : update (fun j => stationary (update π i (fun s => .single (d s)) j)) i τ =
      update (fun j => stationary (π j)) i τ := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self, update_self]
    · rw [update_of_ne hj, update_of_ne hj, update_of_ne hj]
  rwa [hu] at h

end Strategies

section Nash

/-- The players choose stationary policies and the game starts at `s`. -/
@[expose] noncomputable def policyGame (s : S) : StrategicGame N ℝ where
  strategy i := S → MixedStrategy (A i)
  payoff π i := G.value π s i

/-- No player can gain more than `ε` by changing their stationary policy, from any first state.
By `isApproxNashPolicy_iff_forall_strategy`, strategies that depend on the past do not help.

The source adds that a random first state gives the same definition. This needs a law that is
positive at every state, and `ε` changes.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Definition 1. -/
@[expose] def IsApproxNashPolicy (ε : ℝ) (π : Policy S A) : Prop :=
  ∀ s, (G.policyGame s).IsApproxNashEquilibrium ε π

/-- No player can gain by changing their stationary policy, from any first state.

Reference: Leonardos, Overman, Panageas & Piliouras, *Global Convergence of
Multi-Agent Policy Gradient in Markov Potential Games* (arXiv:2106.01969v4), Definition 1. -/
@[expose] def IsNashPolicy (π : Policy S A) : Prop :=
  ∀ s, (G.policyGame s).IsNashEquilibrium π

variable {G} {π : Policy S A} {ε : ℝ}

/-- A Nash policy is a `0`-Nash policy. -/
@[simp]
theorem isApproxNashPolicy_zero_iff : G.IsApproxNashPolicy 0 π ↔ G.IsNashPolicy π :=
  forall_congr' fun _ => StrategicGame.isApproxNashEquilibrium_zero_iff

/-- An `ε`-Nash policy is an `ε'`-Nash policy for every larger `ε'`. -/
theorem IsApproxNashPolicy.mono {ε' : ℝ} (h : G.IsApproxNashPolicy ε π) (hε : ε ≤ ε') :
    G.IsApproxNashPolicy ε' π :=
  fun s i q => (h s i q).trans (add_le_add_right hε _)

/-- A policy is a Nash policy if and only if no action improves on it in one step, at any
state and for any player. -/
theorem isNashPolicy_iff_actionValue_le [Finite S] :
    G.IsNashPolicy π ↔ ∀ i s a, G.actionValue π i s a ≤ G.value π s i := by
  classical
  constructor
  · intro h i s a
    by_contra! hlt
    exact (h s i _).not_gt (value_lt_value_update_single hlt).2
  · intro h s i (q : S → MixedStrategy (A i))
    change G.value (update π i q) s i ≤ G.value π s i
    have hq := discountedSum_mono (P := G.nextState (update π i q)) G.discount_nonneg
      G.discount_lt_one (show (fun y => (q y).iConvexComb (G.actionValue π i y) -
        G.value π y i) ≤ fun _ => 0 from fun y => sub_nonpos.mpr (iConvexComb_le _ (h i y))) s
    rw [← G.value_update_sub, discountedSum_const G.abs_discount_lt_one, zero_div] at hq
    exact sub_nonpos.mp hq

/-- A policy is an `ε`-Nash policy if and only if no player gains more than `ε` from any
strategy, even one that depends on the whole past.

The source allows only stationary deviations and does not state this. -/
theorem isApproxNashPolicy_iff_forall_strategy [Finite S] [∀ i, Finite (A i)] :
    G.IsApproxNashPolicy ε π ↔ ∀ s i (τ : Strategy S A i),
      G.discountedPayoff s (update (fun j => stationary (π j)) i τ) i ≤ G.value π s i + ε := by
  constructor
  · intro h s i τ
    obtain ⟨d, hd⟩ := G.exists_deterministic_bestResponse π i
    exact (hd s τ).trans (h s i _)
  · intro h s i (q : S → MixedStrategy (A i))
    have hu : update (fun j => stationary (π j)) i (stationary q) =
        fun j => stationary (update π i q j) := by
      funext j
      rcases eq_or_ne j i with rfl | hj
      · rw [update_self, update_self]
      · rw [update_of_ne hj, update_of_ne hj]
    have hq := h s i (stationary q)
    rwa [hu, G.discountedPayoff_stationary] at hq

/-- In a Nash policy no player gains from any strategy, and conversely. -/
theorem isNashPolicy_iff_forall_strategy [Finite S] [∀ i, Finite (A i)] :
    G.IsNashPolicy π ↔ ∀ s i (τ : Strategy S A i),
      G.discountedPayoff s (update (fun j => stationary (π j)) i τ) i ≤ G.value π s i := by
  simp only [← isApproxNashPolicy_zero_iff, isApproxNashPolicy_iff_forall_strategy, add_zero]

end Nash

end

end GameTheoryLib.StochasticGame
