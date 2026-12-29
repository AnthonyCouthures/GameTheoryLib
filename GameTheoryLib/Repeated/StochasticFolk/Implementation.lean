module

public import GameTheoryLib.Repeated.StochasticFolk.Patience

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# State-dependent reward lotteries and implementation

A player-specific punishment separates one low coordinate from all higher
ones uniformly across physical states. Mix it with a high-payoff profile,
at state-dependent odds, to fix the payoff to the player being released.
-/

namespace GameTheoryLib.StochasticGame

public section

open MathlibExtras Convexity Filter Set

universe u v w

variable {N : Type u} {S : Type v} {A : N → Type w} (G : StochasticGame N S A)

/-- Expected payoffs of a public lottery over pure strategies, given the state. -/
@[expose] noncomputable def lotteryValue (s : S) (μ : MixedStrategy (Pure S A)) (i : N) : ℝ :=
  μ.iConvexComb fun σ => G.pureValue σ s i

/-- State-contingent payoffs supported by one public plan with pure prescriptions
and a public initial draw conditional on the observed initial state. -/
@[expose] def spePayoffs [DecidableEq N] : Set (S → N → ℝ) :=
  {v | ∃ (W : Type (max u v w)) (P : Plan S A W) (μ : S → MixedStrategy W),
    P.IsSPE G ∧ ∀ s i, ((μ s).iConvexComb fun z => P.value G z s i) = v s i}

/-- A block menu can give player `j` at most `c j` and every other
player at least `h i`. The high lottery pays everyone at least `h`. -/
structure Separated (c h : N → ℝ) : Prop where
  /-- A high continuation is available at each state. -/
  high : ∀ s, ∃ μ, ∀ i, h i ≤ G.lotteryValue s μ i
  /-- One lower continuation per player is available at each state. -/
  low : ∀ j s, ∃ μ, G.lotteryValue s μ j ≤ c j ∧
    ∀ i, i ≠ j → h i ≤ G.lotteryValue s μ i

variable {G} {l c h : N → ℝ}

/-- State-dependent equalization of the player's release payoff. Other
players retain their uniform lower bounds.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 197, note 36. -/
theorem Separated.equalize (hs : G.Separated c h) (hc : ∀ i, c i < h i) :
    ∃ μ : N → S → MixedStrategy (Pure S A),
      (∀ j s, G.lotteryValue s (μ j s) j = c j) ∧
      ∀ i j, i ≠ j → ∀ s, h i ≤ G.lotteryValue s (μ j s) i := by
  have pair (j : N) (s : S) : ∃ μ, G.lotteryValue s μ j = c j ∧
      ∀ i, i ≠ j → h i ≤ G.lotteryValue s μ i := by
    obtain ⟨p, hp, ho⟩ := hs.low j s
    obtain ⟨q, hq⟩ := hs.high s
    have hu := (hc j).trans_le (hq j)
    let r := (c j - G.lotteryValue s p j) / (G.lotteryValue s q j - G.lotteryValue s p j)
    have hd := sub_pos.mpr (hp.trans_lt hu)
    have hr : r ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hp) hd.le, (div_le_one hd).mpr (sub_le_sub hu.le le_rfl)⟩
    have he (i) : G.lotteryValue s (mix p q r) i =
        (1 - r) * G.lotteryValue s p i + r * G.lotteryValue s q i :=
      iConvexComb_mix _ _ hr _
    refine ⟨mix p q r, ?_, ?_⟩
    · rw [he]
      unfold r
      field_simp
      ring
    · intro i hi
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left (ho i hi) (sub_nonneg.mpr hr.2),
        mul_le_mul_of_nonneg_left (hq i) hr.1]
  choose μ hμ ho using pair
  exact ⟨μ, hμ, fun i j hij s => ho j s i hij⟩

variable [DecidableEq N]

/-- Fixed strict gaps suffice. The minmax condition only concerns sufficiently
patient play. A single block discount suffices for the reward lotteries. -/
structure Punishments (G : StochasticGame N S A) (b : Discount) (l c h : N → ℝ) : Prop where
  /-- Minmax lies strictly below the release level. -/
  below : ∀ i, l i < c i
  /-- The other players keep a strict premium. -/
  above : ∀ i, c i < h i
  /-- Eventual uniform bound on the dynamic pure minmax. -/
  security : ∀ᶠ d : Discount in atTop, ∀ i s, (G.withDiscount d).pureMinmax i s ≤ l i
  /-- Feasible public lotteries at the chosen block discount. -/
  menus : (G.withDiscount b).Separated c h

variable [Finite N] [Finite S] [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] {b : Discount}

/-- Uniform implementation criterion for target plans, allowing arbitrary
public memory. The target may be selected after the discount and short
clock are known. -/
theorem Punishments.eventually_implement {T : Type*} (p : G.Punishments b l c h)
    {M : ℝ} (hb : ∀ s a i, |G.payoff s a i| ≤ M) :
    ∀ᶠ d : Discount in atTop, ∃ B : Clock d.val, B.b = b.val ∧ ∀ P : Plan S A T,
      (∀ i t s, B.k * (-M) + (1 - B.k) * c i ≤ P.value (G.withDiscount d) t s i) →
      ∃ D : (G.withDiscount d).Scheme T (Pure S A),
        D.target = P ∧ D.plan.IsSPE (G.withDiscount d) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 p.security
  obtain ⟨μ, he, ho⟩ := p.menus.equalize p.above
  filter_upwards [eventually_clocks a b M p.below p.above] with d hd
  obtain ⟨B, L, hB, hL, hI⟩ := hd
  refine ⟨B, hB, fun P ht => ?_⟩
  let H := G.withDiscount d
  have hshort : H.during B = G.withDiscount b := by
    simp only [during, withDiscount, atDiscount, H]
    congr
  have hm : ∀ i s, (H.during L).pureMinmax i s ≤ l i :=
    ha ⟨L.b, L.nonneg, L.lt⟩ hL
  choose q hq using fun i => (H.during L).exists_securityPolicy i
  let D : H.Scheme T (Pure S A) := ⟨P, purePlan S A, B, L, q, μ⟩
  refine ⟨D, rfl, D.isSPE_of_bounds hb hq hm (fun i => (p.above i).le) ?_ ?_ ht
    hI.reward hI.other⟩
  · intro i s
    change (H.during B).lotteryValue s (μ i s) i = _
    rw [hshort]
    exact he i s
  · intro i j hij s
    change _ ≤ (H.during B).lotteryValue s (μ j s) i
    rw [hshort]
    exact ho i j hij s

/-- A stationary target uniformly above the release levels is implemented
exactly at each sufficiently high discount where it clears those levels. -/
theorem Punishments.eventually_policy (p : G.Punishments b l c h) :
    ∀ᶠ d : Discount in atTop, ∀ a : S → ∀ i, A i,
      (∀ s i, c i ≤ (G.withDiscount d).pureValue (purePolicy a) s i) →
      (G.withDiscount d).pureValue (purePolicy a) ∈ (G.withDiscount d).spePayoffs := by
  obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
  filter_upwards [p.eventually_implement (T := Unit) hb] with d hd
  obtain ⟨B, _, hB⟩ := hd
  intro a ha
  have hl (i : N) (t : Unit) (s : S) : B.k * (-M) + (1 - B.k) * c i ≤
      (Plan.ofPolicy a).value (G.withDiscount d) t s i := by
    have h₁ := (abs_le.mp ((Plan.ofPolicy a).abs_value_le (G.withDiscount d) hb t s i)).1
    have h₂ := ha s i
    rw [pureValue_policy] at h₂
    cases t
    linarith only [mul_le_mul_of_nonneg_left h₁ B.share.1,
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr B.share.2)]
  obtain ⟨D, he, hs⟩ := hB _ hl
  refine ⟨_, D.plan, fun _ => .single (.main ()), hs, fun s i => ?_⟩
  rw [iConvexComb_single, D.value_main, he, pureValue_policy]

end

end GameTheoryLib.StochasticGame
