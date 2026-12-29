module

public import GameTheoryLib.Repeated.StochasticFolk.Plan
public import GameTheoryLib.MathlibExtras.Mixture

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Public geometric stopping and renewal

After each transition the public device continues the current block with
probability `r`. Its effective discount is `δ * r`. If the exit continuation
is worth `c`, the value inside the block is affine in the value calculated
at that effective discount. The same estimate works for endogenous restarts.
-/

namespace GameTheoryLib.StochasticGame

public section

open MathlibExtras Convexity

/-- A public stopping rule at actual discount `δ`, with its effective discount
and the share of total discounted weight spent before exit. -/
structure Clock (δ : ℝ) where
  /-- Effective discount. -/
  b : ℝ
  /-- The block discount is nonnegative. -/
  nonneg : 0 ≤ b
  /-- The block discount is below one. -/
  lt : b < 1
  /-- Conditional probability of continuing the block. -/
  r : ℝ
  /-- A valid continuation probability. -/
  prob : r ∈ Set.Icc (0 : ℝ) 1
  /-- The discounted probability of continuing. -/
  time : δ * r = b
  /-- Share of the normalized payoff earned within the block. -/
  k : ℝ
  /-- The share belongs to the unit interval. -/
  share : k ∈ Set.Icc (0 : ℝ) 1
  /-- Accounting identity for normalized payoffs. -/
  scale : k * (1 - b) = 1 - δ

/-- Rescale a one-period return before and after the public exit lottery. -/
theorem Clock.rescale {δ : ℝ} (C : Clock δ) (u v c : ℝ) :
    C.k * ((1 - C.b) * u + C.b * v) + (1 - C.k) * c =
      (1 - δ) * u + δ * ((1 - C.r) * c + C.r * (C.k * v + (1 - C.k) * c)) := by
  linear_combination (u - c) * C.scale + C.k * (c - v) * C.time

variable {N S W E : Type*} {A : N → Type*} {G : StochasticGame N S A}

/-- Evaluate the same primitives at a block's effective discount. -/
@[expose] def during (G : StochasticGame N S A) (C : Clock G.discount) : StochasticGame N S A :=
  G.atDiscount C.b C.nonneg C.lt

namespace Plan

variable (P : Plan S A W) (G : StochasticGame N S A)

/-- Return inside a block, with exit value `c` indexed by the new physical state. -/
@[expose] noncomputable def blockReturn (C : Clock G.discount) (i : N) (f : W → S → ℝ)
    (c : S → ℝ) (w : W) (s : S) : ℝ :=
  let a := P.play w s
  (1 - G.discount) * G.payoff s a i + G.discount *
    (G.transition s a).iConvexComb fun y =>
      (1 - C.r) * c y + C.r * (P.next w s a y).iConvexComb fun u => f u y

/-- A bounded discounted recursion with a public exit. -/
structure BlockValue (C : Clock G.discount) (i : N)
    (f : W → S → ℝ) (c : S → ℝ) : Prop where
  /-- Uniform bound over all memories. -/
  bounded : ∃ B, ∀ w s, |f w s| ≤ B
  /-- Conditional payoff identity. -/
  eq : ∀ w s, f w s = P.blockReturn G C i f c w s

variable {P G} {C : Clock G.discount} {i : N} {f g : W → S → ℝ} {c d : S → ℝ}

/-- Compare two exit rules. The exit may itself be a public restart within
the same block. In that case the same error bound propagates through it. -/
theorem BlockValue.le (hf : P.BlockValue G C i f c) (hg : P.BlockValue G C i g d)
    (hc : ∀ K : ℝ, 0 ≤ K → (∀ w s, f w s ≤ g w s + K) → ∀ y, c y ≤ d y + K)
    (w : W) (s : S) : f w s ≤ g w s := by
  obtain ⟨B, hB⟩ := hf.bounded
  obtain ⟨D, hD⟩ := hg.bounded
  let F (z : Option (W × S)) := z.elim 0 fun x => f x.1 x.2
  let H (z : Option (W × S)) := z.elim 0 fun x => g x.1 x.2
  refine le_of_discounted_gap (f := F) (g := H) G.discount_lt_one
    ⟨max 0 (B + D), ?_⟩ ?_ (some (w, s))
  · rintro (_ | ⟨u, y⟩)
    · exact le_add_of_nonneg_right (le_max_left ..)
    · change f u y ≤ g u y + _
      linarith [(abs_le.mp (hB u y)).2, (abs_le.mp (hD u y)).1, le_max_right 0 (B + D)]
  · intro K hK
    have hk : 0 ≤ K := by simpa [F, H] using hK none
    have hu (u y) : f u y ≤ g u y + K := hK (some (u, y))
    rintro (_ | ⟨u, y⟩)
    · exact le_add_of_nonneg_right (mul_nonneg G.discount_nonneg hk)
    change f u y ≤ g u y + _
    rw [hf.eq, hg.eq]
    unfold blockReturn
    dsimp only
    rw [add_assoc, ← mul_add]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (iConvexComb_le_add _ ?_) G.discount_nonneg)
    intro z _
    have hl := mul_le_mul_of_nonneg_left (hc K hk hu z) (sub_nonneg.mpr C.prob.2)
    have hr := mul_le_mul_of_nonneg_left
      (iConvexComb_le_add (P.next u y (P.play u y) z) (fun v _ => hu v z)) C.prob.1
    linarith only [hl, hr]

variable [Finite N] [Finite S] [Finite (∀ i, A i)]

/-- A constant exit value gives an exact affine rescaling of the original plan. -/
theorem scaled (P : Plan S A W) (G : StochasticGame N S A) (C : Clock G.discount)
    (i : N) (b : ℝ) :
    P.BlockValue G C i (fun w s => C.k * P.value (G.during C) w s i + (1 - C.k) * b)
      (fun _ => b) := by
  constructor
  · obtain ⟨M, _, hb⟩ := (G.during C).exists_payoff_bound
    refine ⟨|C.k| * M + |(1 - C.k) * b|, fun w s => (abs_add_le ..).trans ?_⟩
    rw [abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (P.abs_value_le _ hb w s i) (abs_nonneg _)) le_rfl
  · intro w s
    rw [P.value_eq]
    simp only [blockReturn, eval, during, atDiscount, iConvexComb_add, iConvexComb_const,
      iConvexComb_const_mul]
    exact C.rescale _ _ _

/-- Read a block of a larger automaton by identifying its prescriptions
and its on-path public draws. -/
theorem blockValue_of_embed (Q : Plan S A E) (e : W → E) (exit : S → MixedStrategy E)
    (hp : ∀ w s, Q.play (e w) s = P.play w s)
    (hn : ∀ w s y, Q.next (e w) s (P.play w s) y =
      mix (exit y) ((P.next w s (P.play w s) y).map e) C.r) (i : N) :
    P.BlockValue G C i (fun w s => Q.value G (e w) s i)
      (fun y => (exit y).iConvexComb fun z => Q.value G z y i) := by
  obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
  refine ⟨⟨M, fun w s => Q.abs_value_le G hb _ _ _⟩, fun w s => ?_⟩
  rw [Q.value_eq, hp]
  simp only [eval, blockReturn, hn, iConvexComb_mix _ _ C.prob, iConvexComb_map]

/-- A lower bound on each starting lottery survives geometric renewal, with
an explicit lower bound even partway through a block. -/
theorem BlockValue.restart_lower {μ : S → MixedStrategy W} {b : ℝ}
    (hf : P.BlockValue G C i f (fun y => (μ y).iConvexComb fun u => f u y))
    (h : ∀ y, b ≤ (μ y).iConvexComb fun u => P.value (G.during C) u y i) :
    (∀ w s, C.k * P.value (G.during C) w s i + (1 - C.k) * b ≤ f w s) ∧
    ∀ y, b ≤ (μ y).iConvexComb fun u => f u y := by
  let v (w : W) (s : S) := C.k * P.value (G.during C) w s i + (1 - C.k) * b
  have he (y) : b ≤ (μ y).iConvexComb fun u => v u y := by
    simp only [v, iConvexComb_add, iConvexComb_const, iConvexComb_const_mul]
    linarith only [mul_le_mul_of_nonneg_left (h y) C.share.1]
  have hl (w s) : v w s ≤ f w s :=
    (P.scaled G C i b).le hf (fun _ _ hk y =>
      (he y).trans (iConvexComb_le_add _ fun u _ => hk u y)) w s
  exact ⟨hl, fun y => (he y).trans (iConvexComb_mono fun u _ => hl u y)⟩

/-- An upper bound on the reset payoffs also survives renewal. -/
theorem BlockValue.restart_upper {μ : S → MixedStrategy W} {b : ℝ}
    (hf : P.BlockValue G C i f (fun y => (μ y).iConvexComb fun u => f u y))
    (h : ∀ y, ((μ y).iConvexComb fun u => P.value (G.during C) u y i) ≤ b) (y : S) :
    ((μ y).iConvexComb fun u => f u y) ≤ b := by
  let v (w : W) (s : S) := C.k * P.value (G.during C) w s i + (1 - C.k) * b
  have he (s) : ((μ s).iConvexComb fun u => v u s) ≤ b := by
    simp only [v, iConvexComb_add, iConvexComb_const, iConvexComb_const_mul]
    linarith only [mul_le_mul_of_nonneg_left (h s) C.share.1]
  have hu (w s) : f w s ≤ v w s := by
    refine hf.le (P.scaled G C i b) (fun K _ hk z => ?_) w s
    exact (iConvexComb_le_add (μ z) (fun u _ => hk u z)).trans (add_le_add (he z) le_rfl)
  exact (iConvexComb_mono (fun u _ => hu u y)).trans (he y)

/-- If all reset lotteries deliver the same payoff at the block discount,
they deliver exactly that payoff at the actual discount. -/
theorem BlockValue.restart_eq {μ : S → MixedStrategy W} {b : ℝ}
    (hf : P.BlockValue G C i f (fun y => (μ y).iConvexComb fun u => f u y))
    (h : ∀ y, ((μ y).iConvexComb fun u => P.value (G.during C) u y i) = b) (y : S) :
    ((μ y).iConvexComb fun u => f u y) = b :=
  le_antisymm (hf.restart_upper (fun z => (h z).le) y)
    ((hf.restart_lower fun z => (h z).ge).2 y)

/-- Embedding a plan in a larger one preserves values when the prescribed
moves and the draws after compliance are unchanged. -/
theorem value_embed (Q : Plan S A E) (e : W → E)
    (hp : ∀ w s, Q.play (e w) s = P.play w s)
    (hn : ∀ w s y, Q.next (e w) s (P.play w s) y = (P.next w s (P.play w s) y).map e)
    (w : W) (s : S) (i : N) : Q.value G (e w) s i = P.value G w s i := by
  let D : Clock G.discount := ⟨G.discount, G.discount_nonneg, G.discount_lt_one,
    1, ⟨zero_le_one, le_rfl⟩, mul_one _, 1, ⟨zero_le_one, le_rfl⟩, one_mul _⟩
  have h (R : Plan S A E) (j : W → E) (hr : ∀ w s, R.play (j w) s = P.play w s)
      (hs : ∀ w s y, R.next (j w) s (P.play w s) y = (P.next w s (P.play w s) y).map j) :
      P.BlockValue G D i (fun u y => R.value G (j u) y i) (fun _ => 0) := by
    obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
    refine ⟨⟨M, fun _ _ => R.abs_value_le G hb _ _ _⟩, fun u y => ?_⟩
    rw [R.value_eq, hr]
    simp only [blockReturn, eval, hs, iConvexComb_map, D, sub_self, zero_mul,
      zero_add, one_mul]
  have ho : P.BlockValue G D i (fun u y => P.value G u y i) (fun _ => 0) := by
    simpa only [D, one_mul, sub_self, zero_mul, add_zero, during, atDiscount] using P.scaled G D i 0
  have he := h Q e hp hn
  exact le_antisymm (he.le ho (fun _ hk _ _ => le_add_of_nonneg_right hk) w s)
    (ho.le he (fun _ hk _ _ => le_add_of_nonneg_right hk) w s)

end Plan

end

end GameTheoryLib.StochasticGame
