module

public import GameTheoryLib.Repeated.StochasticFolk.Implementation
public import GameTheoryLib.Repeated.StochasticFolk.SecurityLimit
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Feasible limits and player-specific punishment gaps

Feasibility is expressed by a family of public lotteries on pure profiles
at discounts approaching one. Point masses include all pure strategies.
The strict inequalities must hold across different physical states.
-/

namespace GameTheoryLib.StochasticGame

@[expose] public section

open Filter Convexity MathlibExtras
open scoped Topology

variable {N S : Type*} {A : N → Type*} (G : StochasticGame N S A)

/-- A statewise limit of feasible payoffs with public correlation. -/
def Feasible (s : S) (v : N → ℝ) : Prop :=
  ∃ μ : Discount → MixedStrategy (Pure S A), ∀ i,
    Tendsto (fun d => (G.withDiscount d).lotteryValue s (μ d) i) atTop (𝓝 (v i))

/-- Limits available from every initial state, possibly using different plans. -/
def commonFeasible : Set (N → ℝ) := {v | ∀ s, G.Feasible s v}

/-- Public randomization makes the set of feasible limits convex at each state. -/
theorem convex_feasible (s : S) : Convex ℝ {v | G.Feasible s v} := by
  intro u hu v hv a b ha hb he
  obtain ⟨μ, hμ⟩ := hu
  obtain ⟨ν, hν⟩ := hv
  have h : b ∈ Set.Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  refine ⟨fun d => mix (μ d) (ν d) b, fun i => ?_⟩
  simp only [lotteryValue, iConvexComb_mix _ _ h, show 1 - b = a by linarith,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ((hμ i).const_mul a).add ((hν i).const_mul b)

/-- Statewise limits of pure profiles are feasible without any initial lottery. -/
theorem feasible_of_pure {s : S} {v : N → ℝ} (σ : Discount → Pure S A)
    (h : ∀ i, Tendsto (fun d => (G.withDiscount d).pureValue (σ d) s i) atTop (𝓝 (v i))) :
    G.Feasible s v := by
  refine ⟨fun d => .single (σ d), fun i => ?_⟩
  simpa only [lotteryValue, iConvexComb_single] using h i

variable [DecidableEq N]

/-- Player-specific limits and their strict cross-state gaps. The textbook's
fixed pure punishment strategies suffice for feasibility. Here the realizing
profile can also depend on the discount and use a public initial draw.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006),
equations (5.7.2)–(5.7.4). -/
structure PlayerSpecific (v : S → N → ℝ) (r : N → S → N → ℝ) : Prop where
  /-- Each punishment is feasible at the indicated state. -/
  feasible : ∀ j s, G.Feasible s (r j s)
  /-- Reward for completing the punishment exceeds security at every state. -/
  lower : ∀ i s t, G.limitingMinmax i s < r i t i
  /-- Own punishment is worse than the target. -/
  target : ∀ i s t, r i s i < v t i
  /-- Own punishment is worse than every other player's punishment. -/
  other : ∀ i j, i ≠ j → ∀ s t, r i s i < r j t i

variable {G} {v : S → N → ℝ} {r : N → S → N → ℝ}

namespace PlayerSpecific

/-- Strict individual rationality follows from the two strict punishment gaps. -/
theorem strictIR (p : G.PlayerSpecific v r) (s t : S) (i : N) : G.limitingMinmax i s < v t i :=
  (p.lower i s t).trans (p.target i t t)

variable [Finite N] [Finite S] [Nonempty S]

private theorem gaps (p : G.PlayerSpecific v r) (i : N) :
    ∃ l c h : ℝ, l < c ∧ c < h ∧ (∀ s, G.limitingMinmax i s < l) ∧ (∀ s, r i s i < c) ∧
      (∀ s, h < v s i) ∧ ∀ j, i ≠ j → ∀ s, h < r j s i := by
  obtain ⟨s, hs⟩ := Finite.exists_max (G.limitingMinmax i)
  obtain ⟨t, ht⟩ := Finite.exists_min (fun t => r i t i)
  obtain ⟨u, hu⟩ := Finite.exists_max (fun u => r i u i)
  let f (z : Option {j // i ≠ j} × S) := z.1.elim (v z.2 i) fun j => r j.val z.2 i
  obtain ⟨z, hz⟩ := Finite.exists_min f
  have high : r i u i < f z := by
    rcases z with ⟨_ | j, y⟩
    · exact p.target i u y
    · exact p.other i j j.2 u y
  obtain ⟨l, hl, hl'⟩ := exists_between (p.lower i s t)
  obtain ⟨c, hc, hc'⟩ := exists_between high
  obtain ⟨h, hh, hh'⟩ := exists_between hc'
  exact ⟨l, c, h, hl'.trans ((ht u).trans_lt hc), hh, fun y => (hs y).trans_lt hl,
    fun y => (hu y).trans_lt hc, fun y => hh'.trans_le (hz (none, y)),
    fun j hj y => hh'.trans_le (hz (some ⟨j, hj⟩, y))⟩

/-- For any sufficiently high block discount, statewise feasible targets
and player-specific limits supply uniformly separated reward lotteries. -/
theorem eventually_punishments [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (p : G.PlayerSpecific v r)
    (hv : ∀ s, G.Feasible s (v s)) :
    ∃ l c h : N → ℝ, (∀ s i, h i < v s i) ∧
      ∀ᶠ b : Discount in atTop, G.Punishments b l c h := by
  choose l c h hl hc hm hr ht ho using p.gaps
  refine ⟨l, c, h, fun s i => ht i s, ?_⟩
  have hs : ∀ᶠ d : Discount in atTop, ∀ i s, (G.withDiscount d).pureMinmax i s ≤ l i :=
    eventually_all.mpr fun i => eventually_all.mpr fun s =>
      ((G.tendsto_pureMinmax i s).eventually (gt_mem_nhds (hm i s))).mono fun _ he => le_of_lt he
  have high : ∀ᶠ b : Discount in atTop, ∀ s, ∃ μ, ∀ i,
      h i ≤ (G.withDiscount b).lotteryValue s μ i := by
    refine eventually_all.mpr fun s => ?_
    obtain ⟨μ, hμ⟩ := hv s
    have e : ∀ᶠ b : Discount in atTop, ∀ i, h i < (G.withDiscount b).lotteryValue s (μ b) i :=
      eventually_all.mpr fun i => (hμ i).eventually (lt_mem_nhds (ht i s))
    exact e.mono fun b hb => ⟨μ b, fun i => (hb i).le⟩
  have low : ∀ᶠ b : Discount in atTop, ∀ j s, ∃ μ,
      (G.withDiscount b).lotteryValue s μ j ≤ c j ∧
      ∀ i, i ≠ j → h i ≤ (G.withDiscount b).lotteryValue s μ i := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun s => ?_
    obtain ⟨μ, hμ⟩ := p.feasible j s
    have e : ∀ᶠ b : Discount in atTop, ∀ i, i ≠ j →
        h i ≤ (G.withDiscount b).lotteryValue s (μ b) i := by
      refine eventually_all.mpr fun i => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      exact ((hμ i).eventually (lt_mem_nhds (ho i j hij s))).mono fun _ he _ => le_of_lt he
    filter_upwards [e, (hμ j).eventually (gt_mem_nhds (hr j s))] with b hb hc'
    exact ⟨μ b, le_of_lt hc', hb⟩
  filter_upwards [high, low] with b h₁ h₂
  exact ⟨hl, hc, hs, h₁, h₂⟩

end PlayerSpecific

end

end GameTheoryLib.StochasticGame
