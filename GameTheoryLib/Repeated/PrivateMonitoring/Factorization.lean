module

public import GameTheoryLib.Repeated.PrivateMonitoring.SelfGeneration

/-!
# Recovering strong decompositions from belief-free equilibria

At each date collect the actions used in any state of the player. To test
one such action, vary that player's state while fixing the opponent's state.
This recovers indifference on the entire regime. With two players, the
other state alone determines the continuation payoff.
-/

namespace GameTheoryLib.PrivateGame

public section

variable {N : Type*} {Z : N → Type*} {W : ℕ → N → Type*} {G : PrivateGame N Z}

namespace Plan

/-- All actions used with positive probability in some local state at date `t`. -/
@[expose] def regime (A : G.Plan W) (t : ℕ) : G.Regime :=
  fun i => {x | ∃ s, x ∈ (A.play t i s).weights.support}

variable [Fintype N] [DecidableEq N] [Finite G.game.stage.Profile] [Finite (∀ i, Z i)]
  {A : G.Plan W}

/-- The projection of the set of continuation payoffs at a date. -/
@[expose] noncomputable def menu (A : G.Plan W) (t : ℕ) (i : N) : Set ℝ :=
  Set.range fun w => A.payoff t w i

/-- In a two-player belief-free plan each coordinate depends on just one
opponent, so the continuation payoff set at a date is a product.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 14.1.1. -/
theorem IsBeliefFree.range_payoff_eq (ha : A.IsBeliefFree) (two : Nat.card N = 2) (t : ℕ) :
    Set.range (A.payoff t) = {v | ∀ i, v i ∈ A.menu t i} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩ i
    exact ⟨w, rfl⟩
  · intro v hv
    choose w hw using show ∀ i, ∃ w, A.payoff t w i = v i from hv
    refine ⟨fun j => w (opponent two j) j, funext fun i => ?_⟩
    exact (ha.payoff_eq _ (w i) i fun j hj =>
      congrArg (fun k => w k j) (opponent_eq two hj.symm)).trans (hw i)

/-- The next date's menu strongly generates the current one. The promisor's
mixture and continuation rule work even for actions used only in other
states of the opponent.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 14.2.2. -/
theorem IsBeliefFree.stronglyGenerates (ha : A.IsBeliefFree) (two : Nat.card N = 2) (t : ℕ) :
    G.StronglyGenerates two (A.regime t) (A.menu (t + 1)) (A.menu t) := by
  rintro j _ ⟨w, rfl⟩
  obtain ⟨o⟩ := (G.draw (A.action t w)).nonempty
  -- Fill the irrelevant coordinate using any successor tuple.
  let b := A.step t w o
  let γ (z : G.Observation j) :=
    A.payoff (t + 1) (Function.update b j (A.next t j (w j) z)) (opponent two j)
  refine ⟨A.play t j (w j), γ, fun z => ⟨_, rfl⟩, fun y hy => ⟨w j, hy⟩, ?_⟩
  intro x
  have he (s : ∀ i, W t i) (hs : s j = w j) :
      G.game.pureReturn (A.action t s)
        (G.promise fun e => A.payoff (t + 1) (A.step t s e)) (opponent two j) x =
      G.response two j (A.play t j (w j)) γ x := by
    refine (G.pureReturn_eq_response two _ _ j γ (fun e => ?_) x).trans ?_
    · apply ha.payoff_eq
      intro k hk
      have hkj := (opponent_eq two hk).symm.trans (opponent_opponent two j)
      subst k
      simp only [step, Function.update_self, hs]
    · rw [action, hs]
  have hen := A.isBeliefFree_iff_enforces.mp ha
  refine ⟨(he w rfl).ge.trans ((hen t w).pureReturn_le _ x), ?_⟩
  rintro ⟨r, hr⟩
  let s := Function.update w (opponent two j) r
  have hs : s j = w j := Function.update_of_ne (opponent_ne two j).symm _ _
  rw [← he s hs, ((hen t s) _ x).1 (by simpa only [s, action, Function.update_self] using hr)]
  exact ha.payoff_eq s w _ fun _ hk => Function.update_of_ne hk _ _

end Plan

/-- A sequence of uniformly bounded menus with a deterministic regime at
each date and one-step decompositions into the next menu. -/
structure IsGeneratingSequence (G : PrivateGame N Z) (two : Nat.card N = 2)
    (R : ℕ → G.Regime) (V : ℕ → N → Set ℝ) : Prop where
  /-- One bound per player at every date. -/
  bounded : ∀ i, ∃ M : ℝ, ∀ t x, x ∈ V t i → |x| ≤ M
  /-- The next menu suffices for all promised continuations. -/
  generates : ∀ t, G.StronglyGenerates two (R t) (V (t + 1)) (V t)

variable [Fintype N] [DecidableEq N] [Finite G.game.stage.Profile] [Finite (∀ i, Z i)]

/-- A stationary plan has time-independent continuation values. -/
theorem stationary_payoff {S : N → Type*}
    (play : ∀ i, S i → MixedStrategy (G.game.stage.strategy i))
    (next : ∀ i, S i → G.Observation i → S i) (t : ℕ) :
    (G.stationary play next).payoff t = (G.stationary play next).payoff 0 := by
  let A := G.stationary play next
  have he (i : N) (n : ℕ) (h : G.History i n) (r s : ℕ) (u : S i) :
      A.strategy i r u n h = A.strategy i s u n h := by
    induction n generalizing r s u with
    | zero => rfl
    | succ n ih =>
      rw [Plan.strategy, Plan.strategy]
      exact ih _ _ _ _
  funext w
  exact congrArg G.payoff (funext fun i => funext fun n => funext fun h => he i n h t 0 (w i))

/-- The projections of the continuation set of an all-state stationary
belief-free plan are strongly self-generating under its union of supports.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 14.2.2. -/
theorem stronglySelfGenerating_of_stationary {S : N → Type*}
    {play : ∀ i, S i → MixedStrategy (G.game.stage.strategy i)}
    {next : ∀ i, S i → G.Observation i → S i}
    (ha : (G.stationary play next).IsBeliefFree) (two : Nat.card N = 2) :
    G.StronglySelfGenerating two ((G.stationary play next).regime 0)
      ((G.stationary play next).menu 0) := by
  have h := ha.stronglyGenerates two 0
  have hm : (G.stationary play next).menu (0 + 1) = (G.stationary play next).menu 0 := by
    funext i
    unfold Plan.menu
    rw [stationary_payoff play next (0 + 1)]
  rw [hm] at h
  exact h

/-- Exact payoff characterization for private behavioral strategies without
public lotteries. The regime and menus may vary with the date. -/
theorem mem_beliefFreePayoffs_iff (G : PrivateGame N Z) [Finite G.game.stage.Profile]
    (two : Nat.card N = 2) (v : N → ℝ) :
    v ∈ G.beliefFreePayoffs ↔
      ∃ R V, G.IsGeneratingSequence two R V ∧ ∀ i, v i ∈ V 0 i := by
  constructor
  · rintro ⟨σ, ha, rfl⟩
    let A := G.ofHistory σ
    change A.IsBeliefFree at ha
    refine ⟨A.regime, A.menu, ⟨?_, ha.stronglyGenerates two⟩, fun i => ?_⟩
    · intro i
      obtain ⟨M, hM⟩ := A.bounded_payoff i
      exact ⟨M, by rintro t _ ⟨w, rfl⟩; exact hM t w⟩
    · refine ⟨fun _ => Fin.elim0, ?_⟩
      simp only [A, Plan.payoff, profile_ofHistory_empty]
  · rintro ⟨R, V, h, hv⟩
    exact mem_beliefFreePayoffs_of_generates h.bounded h.generates hv

end

end GameTheoryLib.PrivateGame
