module

public import GameTheoryLib.Repeated.StochasticFolk.Limits

import Mathlib.Tactic.Linarith

/-!
# A stochastic-game folk theorem

Stationary target policies can be implemented without changing their
payoffs. For general feasible targets which can be approximated from
every state, remember the initial target and restart its implementation
at the current physical state. This controls even very poor tails.
-/

namespace GameTheoryLib.StochasticGame

public section

open MathlibExtras Convexity Filter
open scoped Topology

variable {N S : Type*} {A : N → Type*} (G : StochasticGame N S A)

/-- A state-contingent vector uniformly approximable by subgame-perfect
payoffs for every sufficiently high discount.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 5.7.5. -/
@[expose] def PatientPayoff [DecidableEq N] (v : S → N → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ d : Discount in atTop, ∃ u ∈ (G.withDiscount d).spePayoffs,
    ∀ s i, |u s i - v s i| < ε

variable {G} [Finite N] [Finite S] [Nonempty S] [DecidableEq N]
  [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
  {v : S → N → ℝ} {r : N → S → N → ℝ}

namespace PlayerSpecific

/-- A possibly discount-dependent family of pure stationary targets with
the given limits can be implemented exactly for all sufficiently patient
players. No communication assumption is required. -/
theorem eventually_stationary (p : G.PlayerSpecific v r)
    (a : Discount → S → ∀ i, A i)
    (hv : ∀ s i, Tendsto (fun d => (G.withDiscount d).pureValue (purePolicy (a d)) s i)
      atTop (𝓝 (v s i))) :
    ∀ᶠ d : Discount in atTop, (G.withDiscount d).pureValue (purePolicy (a d)) ∈
      (G.withDiscount d).spePayoffs := by
  obtain ⟨l, c, h, hh, he⟩ := p.eventually_punishments
    (fun s => G.feasible_of_pure (fun d => purePolicy (a d)) (hv s))
  obtain ⟨b, hb⟩ := he.exists
  have ht : ∀ᶠ d : Discount in atTop, ∀ s i,
      c i ≤ (G.withDiscount d).pureValue (purePolicy (a d)) s i :=
    eventually_all.mpr fun s => eventually_all.mpr fun i =>
      ((hv s i).eventually (lt_mem_nhds ((hb.above i).trans (hh s i)))).mono
        fun _ hu => le_of_lt hu
  filter_upwards [hb.eventually_policy, ht] with d hd hd'
  exact hd _ hd'

/-- The state-dependent stationary version of the stochastic folk theorem.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 5.7.5. -/
theorem stationary_folk (p : G.PlayerSpecific v r) (a : Discount → S → ∀ i, A i)
    (hv : ∀ s i, Tendsto (fun d => (G.withDiscount d).pureValue (purePolicy (a d)) s i)
      atTop (𝓝 (v s i))) : G.PatientPayoff v := by
  intro ε hε
  have he : ∀ᶠ d : Discount in atTop, ∀ s i,
      |(G.withDiscount d).pureValue (purePolicy (a d)) s i - v s i| < ε :=
    eventually_all.mpr fun s => eventually_all.mpr fun i => by
      simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hv s i) ε hε)
  filter_upwards [p.eventually_stationary a hv, he] with d hd hd'
  exact ⟨_, hd, hd'⟩

end PlayerSpecific

/-- Keep the initial state's target through subsequent public restarts.
The current state selects the new script for that target. -/
@[expose] noncomputable def restartPlan (μ : S → S → MixedStrategy (Pure S A)) (q : ℝ) :
    Plan S A (S × Pure S A) where
  play z := prescribe z.2
  next z s a y := mix ((μ z.1 y).map (Prod.mk z.1))
    (((purePlan S A).next z.2 s a y).map (Prod.mk z.1)) q

omit [Nonempty S] [DecidableEq N] [∀ i, Nonempty (A i)] in
/-- Each fixed initial state indexes a separate geometric renewal process. -/
theorem restartPlan_block (G : StochasticGame N S A) (C : Clock G.discount)
    (μ : S → S → MixedStrategy (Pure S A)) (t : S) (i : N) :
    (purePlan S A).BlockValue G C i
      (fun σ s => (restartPlan μ C.r).value G (t, σ) s i)
      (fun y => (μ t y).iConvexComb fun σ => (restartPlan μ C.r).value G (t, σ) y i) := by
  have h := Plan.blockValue_of_embed (G := G) (C := C) (P := purePlan S A)
    (restartPlan μ C.r) (Prod.mk t) (fun y => (μ t y).map (Prod.mk t))
    (fun _ _ => rfl) (fun _ _ _ => rfl) i
  simpa only [iConvexComb_map] using h

/-- If every desired payoff is feasible from every physical state, public
renewal supports all those targets simultaneously, even when the feasible
plans have history-dependent and nonstationary tails.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006),
Proposition 5.7.5 and p. 199, common feasibility. -/
theorem PlayerSpecific.folk_of_common (p : G.PlayerSpecific v r)
    (hv : ∀ t, v t ∈ G.commonFeasible) : G.PatientPayoff v := by
  obtain ⟨l, c, h, hh, he⟩ := p.eventually_punishments (fun s => hv s s)
  obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
  intro ε hε
  choose μ hμ using fun t y => hv t y
  have ha : ∀ᶠ b : Discount in atTop, ∀ t y i,
      let u := (G.withDiscount b).lotteryValue y (μ t y b) i
      h i < u ∧ |u - v t i| < ε / 2 := by
    refine eventually_all.mpr fun t => eventually_all.mpr fun y => eventually_all.mpr fun i => ?_
    have hl := (hμ t y i).eventually (lt_mem_nhds (hh t i))
    have hu := Metric.tendsto_nhds.mp (hμ t y i) (ε / 2) (by linarith)
    simpa only [Real.dist_eq] using hl.and hu
  obtain ⟨b, hp, ha⟩ := (he.and ha).exists
  filter_upwards [hp.eventually_implement (T := S × Pure S A) hb] with d hd
  obtain ⟨B, heB, hB⟩ := hd
  let H := G.withDiscount d
  let ν (t y : S) := μ t y b
  let P := restartPlan ν B.r
  have aux (t y : S) (i : N) :
      let u := (H.during B).lotteryValue y (ν t y) i
      c i ≤ u ∧ v t i - ε / 2 ≤ u ∧ u ≤ v t i + ε / 2 := by
    have hg : H.during B = G.withDiscount b := by
      simp only [H, during, withDiscount, atDiscount]
      congr
    rw [hg]
    obtain ⟨hl, hu⟩ := ha t y i
    dsimp only [ν]
    exact ⟨(hp.above i).le.trans hl.le, by constructor <;> linarith [abs_lt.mp hu]⟩
  have floor (i : N) (z : S × Pure S A) (s : S) :
      B.k * (-M) + (1 - B.k) * c i ≤ P.value H z s i := by
    have hl := (restartPlan_block H B ν z.1 i).restart_lower (b := c i)
      (fun y => (aux z.1 y i).1)
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (abs_le.mp
      ((purePlan S A).abs_value_le (H.during B) hb z.2 s i)).1 B.share.1) le_rfl) (hl.1 z.2 s)
  obtain ⟨D, ht, hs⟩ := hB P floor
  let u (s : S) (i : N) := (ν s s).iConvexComb fun σ => P.value H (s, σ) s i
  refine ⟨u, ⟨_, D.plan, fun s => (ν s s).map (fun σ => Mode.main (s, σ)), hs, ?_⟩, ?_⟩
  · intro s i
    simp only [iConvexComb_map, Scheme.value_main, ht]
    rfl
  · intro s i
    have hl : v s i - ε / 2 ≤ u s i :=
      ((restartPlan_block H B ν s i).restart_lower (fun y => (aux s y i).2.1)).2 s
    have hu : u s i ≤ v s i + ε / 2 :=
      (restartPlan_block H B ν s i).restart_upper (fun y => (aux s y i).2.2) s
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- At an interior point of the common feasible set, lowering just the
punished coordinate supplies the required strict gaps. The statewise
security levels need not coincide.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 199. -/
theorem folk_of_interior {u : N → ℝ} (hu : u ∈ interior G.commonFeasible)
    (hir : ∀ i s, G.limitingMinmax i s < u i) : G.PatientPayoff (fun _ => u) := by
  have lower (i : N) : ∃ x < u i, Function.update u i x ∈ G.commonFeasible ∧
      ∀ s, G.limitingMinmax i s < x := by
    have ht : Tendsto (Function.update u i) (𝓝[<] (u i)) (𝓝 u) := by
      have hc : Continuous (Function.update u i) := continuous_const.update i continuous_id
      simpa using (hc.tendsto (u i)).mono_left (nhdsWithin_le_nhds (s := Set.Iio (u i)))
    have hl : ∀ᶠ x in 𝓝[<] (u i), ∀ s, G.limitingMinmax i s < x :=
      eventually_all.mpr fun s => (lt_mem_nhds (hir i s)).filter_mono nhdsWithin_le_nhds
    have hx : ∀ᶠ x in 𝓝[<] (u i), x < u i := self_mem_nhdsWithin
    exact (hx.and ((ht.eventually (mem_interior_iff_mem_nhds.mp hu)).and hl)).exists
  choose x hx hv hl using lower
  have hp : G.PlayerSpecific (fun _ => u) (fun i _ => Function.update u i (x i)) := by
    refine ⟨fun i s => hv i s, fun i s _ => ?_, fun i _ _ => ?_, fun i j h _ _ => ?_⟩
    · simpa using hl i s
    · simpa using hx i
    · simpa [h] using hx i
  exact hp.folk_of_common fun _ => interior_subset hu

end

end GameTheoryLib.StochasticGame
