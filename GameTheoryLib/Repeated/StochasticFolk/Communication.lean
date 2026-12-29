module

public import GameTheoryLib.Repeated.StochasticFolk.FolkTheorem
public import Mathlib.Logic.Relation

import GameTheoryLib.MathlibExtras.DiscountedOptimum
import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Communication and feasible limits

A positive-probability path suffices. For each desired starting state solve
an auxiliary discounted hitting problem at discount one half. Its value
gives a strict drift bound, hence a uniform estimate on the cost of waiting
to start any proposed continuation.
-/

namespace GameTheoryLib.StochasticGame

public section

open MathlibExtras Convexity Filter
open scoped Topology

variable {N S : Type*} {A : N → Type*} (G : StochasticGame N S A)

/-- A possible one-step transition under some joint move. -/
@[expose] def Edge (s t : S) : Prop :=
  ∃ a, t ∈ (G.transition s a).weights.support

/-- Every state can reach every other by a path of possible transitions.
Different edges may use different actions.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 199. -/
@[expose] def Communicating : Prop := ∀ s t, Relation.ReflTransGen G.Edge s t

variable {G}

section Transfer

variable [Finite S] [Finite (∀ i, A i)] [Nonempty (∀ i, A i)]

/-- A stationary policy makes a nonnegative potential fall by at least one
in expectation until it reaches the desired state. -/
theorem Communicating.exists_drift (hg : G.Communicating) (t : S) :
    ∃ (a : S → ∀ i, A i) (H : S → ℝ), (∀ s, 0 ≤ H s) ∧
      ∀ s, s ≠ t → 1 + (G.transition s (a s)).iConvexComb H ≤ H s := by
  classical
  have : Nonempty S := ⟨t⟩
  let p (s : S) (_ : Unit) (a : ∀ i, A i) :=
    if s = t then StdSimplex.single t else G.transition s a
  let r (s : S) (_ : Unit) (_ : ∀ i, A i) : ℝ := if s = t then 1 else 0
  obtain ⟨V, f, hb, hv, hbest⟩ := exists_discounted_maximum
    (fun _ : S => StdSimplex.single ()) p r (fun _ _ y => y) (δ := 1/2)
    (by norm_num) (by norm_num) (M := 1) zero_le_one
    (by intro s _ _; unfold r; split <;> norm_num)
  let a s := f s ()
  have ht : V t = 1 := by
    have := hv t
    simp only [p, r, ↓reduceIte, iConvexComb_single] at this
    linarith
  have he (s) (hs : s ≠ t) : V s = 1/2 * (G.transition s (a s)).iConvexComb V := by
    simpa only [a, p, r, ite_eq_right hs, iConvexComb_single, mul_zero, zero_add] using hv s
  have hl (s) : 0 ≤ V s := by
    obtain ⟨y, hy⟩ := Finite.exists_min V
    apply le_trans _ (hy s)
    by_cases h : y = t
    · rw [h, ht]; exact zero_le_one
    have hmean : V y ≤ (G.transition y (a y)).iConvexComb V :=
      (iConvexComb_const _ _).symm.le.trans (iConvexComb_mono fun z _ => hy z)
    linarith [he y h]
  have hp (s) : 0 < V s := by
    induction hg s t using Relation.ReflTransGen.head_induction_on with
    | refl => exact ht.symm ▸ zero_lt_one
    | @head x y hxy _ ih =>
      by_cases hx : x = t
      · rw [hx, ht]; exact zero_lt_one
      obtain ⟨b, hb'⟩ := hxy
      have hh : 0 < (G.transition x b).iConvexComb V := by
        rw [iConvexComb_eq_sum, Finsupp.sum]
        exact Finset.sum_pos' (fun z _ => mul_nonneg ((G.transition x b).weights_nonneg z) (hl z))
          ⟨y, hb', mul_pos (((G.transition x b).weights_nonneg y).lt_of_ne
            (Finsupp.mem_support_iff.mp hb').symm) ih⟩
      have h := hbest x () b
      simp only [p, r, ite_eq_right hx, mul_zero, zero_add] at h
      rw [he x hx]
      exact lt_of_lt_of_le (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hh) h
  obtain ⟨y, hy⟩ := Finite.exists_min V
  let k := (V y)⁻¹
  have hk : 0 < k := inv_pos.mpr (hp y)
  refine ⟨a, fun s => k * (1 - V s), fun s =>
    mul_nonneg hk.le (sub_nonneg.mpr (abs_le.mp (hb s)).2), fun s hs => ?_⟩
  rw [iConvexComb_const_mul, iConvexComb_sub, iConvexComb_const]
  have hone : k * V y = 1 := inv_mul_cancel₀ (hp y).ne'
  nlinarith only [hone, mul_le_mul_of_nonneg_left (hy s) hk.le, congrArg (k * ·) (he s hs)]

variable [DecidableEq S]

/-- First steer toward `t`. On its first visit, begin the given pure profile
with an empty history, forgetting the waiting period. -/
@[expose] def seek (t : S) (a : S → ∀ i, A i) (σ : Pure S A) : Pure S A :=
  fun i h s =>
    match h.dropWhile (fun z => decide (z.1 ≠ t)) with
    | [] => if s = t then σ i [] s else a s i
    | z :: l => σ i (z :: l) s

variable [Finite N]

omit [Nonempty (∀ i, A i)] in
/-- The normalized cost of accessing a state vanishes uniformly over
the profile subsequently played. -/
theorem abs_pureValue_seek_le {a : S → ∀ i, A i} {t : S} {H : S → ℝ}
    (hn : ∀ s, 0 ≤ H s) (hd : ∀ s, s ≠ t → 1 + (G.transition s (a s)).iConvexComb H ≤ H s)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ s b i, |G.payoff s b i| ≤ M)
    (σ : Pure S A) (s : S) (i : N) :
    |G.pureValue (seek t a σ) s i - G.pureValue σ t i| ≤ (1 - G.discount) * (2 * M) * H s := by
  let c := G.pureValue σ t i
  let f y := |G.pureValue (seek t a σ) y i - c|
  let k := (1 - G.discount) * (2 * M)
  have hc : |c| ≤ M := Plan.abs_value_le G _ hb _ _ _
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr G.discount_lt_one.le) (by linarith)
  have h₀ := G.discount_nonneg
  have h₁ := G.discount_lt_one
  refine le_of_discounted_gap (f := f) (g := fun y => k * H y) h₁ ⟨2 * M, ?_⟩ ?_ s
  · intro y
    have hu : |G.pureValue (seek t a σ) y i| ≤ M := Plan.abs_value_le G _ hb _ _ _
    exact (abs_sub _ _).trans (by linarith [mul_nonneg hk (hn y)])
  intro K hK y
  by_cases hy : y = t
  · subst y
    have he : G.pureValue (seek t a σ) t i = c := by
      unfold c
      rw [pureValue_eq, G.pureValue_eq σ]
      have hp : prescribe (seek t a σ) t = prescribe σ t := by
        funext j; simp [prescribe, seek]
      have hr (b) : residual (seek t a σ) t b = residual σ t b := by
        funext j h z; simp [residual, seek]
      rw [hp, hr]
    have hft : f t = 0 := by simp [f, he]
    rw [hft]
    nlinarith [mul_nonneg hk (hn t), hK t]
  have hp : prescribe (seek t a σ) y = a y := by funext j; simp [prescribe, seek, hy]
  have hr : residual (seek t a σ) y (a y) = seek t a σ := by
    funext j h z; simp [residual, seek, hy]
  let q := G.transition y (a y)
  have hv : f y ≤ k + G.discount * q.iConvexComb f := by
    dsimp only [f]
    rw [pureValue_eq, hp, hr, backup]
    have hx : |G.payoff y (a y) i - c| ≤ 2 * M :=
      (abs_sub ..).trans (by linarith [hb y (a y) i])
    have he := abs_iConvexComb_le q (fun z => G.pureValue (seek t a σ) z i - c)
    rw [iConvexComb_sub, iConvexComb_const] at he
    rw [show ∀ x v : ℝ, (1 - G.discount) * x + G.discount * v - c =
      (1 - G.discount) * (x - c) + G.discount * (v - c) by intros; ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h₁.le), abs_of_nonneg h₀]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h₁.le))
      (mul_le_mul_of_nonneg_left he h₀)
  have hq := iConvexComb_le_add q (fun z _ => hK z)
  rw [iConvexComb_const_mul] at hq
  have hu : 0 ≤ q.iConvexComb H :=
    (iConvexComb_const _ _).symm.le.trans (iConvexComb_mono fun z _ => hn z)
  have hh : 1 + q.iConvexComb H ≤ H y := hd y hy
  linarith only [hv, mul_le_mul_of_nonneg_left hq h₀, mul_le_mul_of_nonneg_left hh hk,
    mul_le_of_le_one_left (mul_nonneg hk hu) h₁.le]

omit [DecidableEq S] in
/-- In a communicating game a limit available from one state is available
from every state, even for lotteries over history-dependent scripts.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 199. -/
theorem Communicating.mem_commonFeasible (hg : G.Communicating) {v : N → ℝ} {t : S}
    (hv : G.Feasible t v) : v ∈ G.commonFeasible := by
  classical
  obtain ⟨M, hm, hb⟩ := G.exists_payoff_bound
  obtain ⟨a, H, hn, hd⟩ := hg.exists_drift t
  obtain ⟨μ, hμ⟩ := hv
  intro s
  refine ⟨fun d => (μ d).map (seek t a), fun i => ?_⟩
  let f (d : Discount) := (G.withDiscount d).lotteryValue s ((μ d).map (seek t a)) i
  let g (d : Discount) := (G.withDiscount d).lotteryValue t (μ d) i
  have he (d : Discount) : |f d - g d| ≤ (1 - d.val) * (2 * M) * H s := by
    unfold f g lotteryValue
    rw [iConvexComb_map, ← iConvexComb_sub]
    exact (abs_iConvexComb_le _ _).trans ((iConvexComb_mono
      (g := fun _ => (1 - d.val) * (2 * M) * H s) (fun σ _ =>
        abs_pureValue_seek_le (G := G.withDiscount d) hn hd hm hb σ s i)).trans_eq
          (iConvexComb_const _ _))
  have hz : Tendsto (fun d => f d - g d) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _)
      (fun d => (Real.norm_eq_abs _).le.trans (he d)) ?_
    simpa using (((tendsto_discount.const_sub 1).mul_const (2 * M)).mul_const (H s))
  have ht : Tendsto g atTop (𝓝 (v i)) := hμ i
  simpa only [sub_add_cancel, zero_add] using hz.add ht

end Transfer

section Folk

variable [Finite N] [Finite S] [DecidableEq N] [Nonempty S]
  [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]

/-- The stochastic-game folk theorem in the communicating case. Feasibility
at the respective initial states suffices. No uniformity of tails or
stationarity of the approximating strategies is required.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006),
Proposition 5.7.5 and p. 199. -/
theorem Communicating.folk (hg : G.Communicating) {v : S → N → ℝ}
    {r : N → S → N → ℝ} (p : G.PlayerSpecific v r) (hv : ∀ s, G.Feasible s (v s)) :
    G.PatientPayoff v :=
  p.folk_of_common fun s => hg.mem_commonFeasible (hv s)

/-- Direct formulation for pure target and punishment profiles. Target
strategies may be chosen separately for each discount. Strict individual
rationality is implied by the punishment inequalities.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006),
Proposition 5.7.5, communicating games. -/
theorem Communicating.pureFolk (hg : G.Communicating) {v : S → N → ℝ}
    {r : N → S → N → ℝ} (σ : Discount → Pure S A) (τ : N → Pure S A)
    (hv : ∀ s i, Tendsto (fun d => (G.withDiscount d).pureValue (σ d) s i) atTop (𝓝 (v s i)))
    (hr : ∀ j s i, Tendsto (fun d => (G.withDiscount d).pureValue (τ j) s i)
      atTop (𝓝 (r j s i)))
    (hl : ∀ i s t, G.limitingMinmax i s < r i t i)
    (ht : ∀ i s t, r i s i < v t i)
    (ho : ∀ i j, i ≠ j → ∀ s t, r i s i < r j t i) :
    G.PatientPayoff v :=
  hg.folk (r := r)
    ⟨fun j s => G.feasible_of_pure (fun _ => τ j) (hr j s), hl, ht, ho⟩
    (fun s => G.feasible_of_pure σ (hv s))

end Folk

/-- Every stationary pure action profile induces an irreducible transition matrix. -/
@[expose] def Irreducible (G : StochasticGame N S A) : Prop :=
  ∀ (a : S → ∀ i, A i) (s t : S), Relation.ReflTransGen
    (fun x y => y ∈ (G.transition x (a x)).weights.support) s t

/-- The coalition can reach each state even against a stationary response
to its prescribed actions. The response may use the state and the entire
prescription. In particular this holds if every stationary pure profile
induces an irreducible chain.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 199. -/
@[expose] def CommunicatesWithout (G : StochasticGame N S A) [DecidableEq N] (i : N) : Prop :=
  ∀ (r : S → (∀ j, A j) → A i) (s t : S), Relation.ReflTransGen
    (fun x y => ∃ a, y ∈ (G.transition x (Function.update a i (r x a))).weights.support) s t

section Security

variable [DecidableEq N] {i : N}

/-- Irreducibility suffices for communication against every player's responses. -/
theorem Irreducible.communicatesWithout [Nonempty (∀ j, A j)] (h : G.Irreducible) (i : N) :
    G.CommunicatesWithout i := by
  obtain ⟨a⟩ := ‹Nonempty (∀ j, A j)›
  intro r s t
  induction h (fun x => Function.update a i (r x a)) s t with
  | refl => exact .refl
  | tail _ he ih => exact ih.tail ⟨a, he⟩

/-- The identity response leaves the other players' chosen profile unchanged. -/
theorem CommunicatesWithout.communicating (h : G.CommunicatesWithout i) : G.Communicating := by
  intro s t
  unfold Edge
  simpa only [Function.update_eq_self] using h (fun _ a => a i) s t

variable [Finite N] [Finite S] [∀ j, Finite (A j)] [∀ j, Nonempty (A j)]

private theorem security_response (s : S) (a : ∀ j, A j) :
    ∃ b : A i, G.limitingMinmax i s ≤
      (G.transition s (Function.update a i b)).iConvexComb (G.limitingMinmax i) := by
  by_contra! h
  have he : ∀ᶠ d : Discount in atTop, ∀ b : A i,
      (G.withDiscount d).backup i ((G.withDiscount d).pureMinmax i) s (Function.update a i b) <
        (G.withDiscount d).pureMinmax i s := by
    refine eventually_all.mpr fun b => ?_
    let c := Function.update a i b
    let p := G.transition s c
    have ht : Tendsto (fun d => p.iConvexComb ((G.withDiscount d).pureMinmax i)) atTop
        (𝓝 (p.iConvexComb (G.limitingMinmax i))) := by
      simp only [iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
      exact tendsto_finsetSum _ fun y _ => (G.tendsto_pureMinmax i y).const_mul _
    have hu := ((tendsto_discount.const_sub 1).mul_const (G.payoff s c i)).add
      (tendsto_discount.mul ht)
    simp only [sub_self, zero_mul, one_mul, zero_add] at hu
    exact hu.eventually_lt (G.tendsto_pureMinmax i s) (h b)
  obtain ⟨d, hd⟩ := he.exists
  obtain ⟨p, hp⟩ := (G.withDiscount d).exists_securityPolicy i
  obtain ⟨b, hb⟩ := (hp s).2.2 a
  exact (hd b).not_ge hb

/-- A player cannot sustain a higher limiting security level at some
states if the coalition can reach every state against the player's replies.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 199. -/
theorem CommunicatesWithout.limitingMinmax_eq (h : G.CommunicatesWithout i) (s t : S) :
    G.limitingMinmax i s = G.limitingMinmax i t := by
  have : Nonempty S := ⟨s⟩
  choose r hr using security_response (G := G) (i := i)
  obtain ⟨z, hz⟩ := Finite.exists_max (G.limitingMinmax i)
  have hmax (y : S) : ∀ x, G.limitingMinmax i x ≤ G.limitingMinmax i y := by
    induction h r z y with
    | refl => exact hz
    | @tail x y _ hxy ih =>
      obtain ⟨a, ha⟩ := hxy
      apply (iConvexComb_max_iff _ (G.limitingMinmax i)).mp _ y ha
      intro q
      exact (iConvexComb_mono (g := fun _ => G.limitingMinmax i x)
        (fun w _ => ih w)).trans ((iConvexComb_const q _).le.trans (hr x a))
  exact le_antisymm (hmax t s) (hmax s t)

/-- With communication independent of each player's actions, check
interior feasibility and strict individual rationality at just one state.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 199. -/
theorem folk_of_communication [Nonempty N] (h : ∀ j, G.CommunicatesWithout j)
    {u : N → ℝ} {s : S} (hu : u ∈ interior {w | G.Feasible s w})
    (hir : ∀ j, G.limitingMinmax j s < u j) : G.PatientPayoff (fun _ => u) := by
  have : Nonempty S := ⟨s⟩
  obtain ⟨j⟩ := ‹Nonempty N›
  refine folk_of_interior (interior_mono (fun _ hw => (h j).communicating.mem_commonFeasible
    (t := s) hw) hu) ?_
  intro k y
  exact ((h k).limitingMinmax_eq y s).trans_lt (hir k)

end Security

/-- In the irreducible case, an interior feasible payoff strictly above
the limiting pure minmax at one state is sustainable from all states.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 199. -/
theorem Irreducible.folk [Finite N] [Nonempty N] [DecidableEq N] [Finite S]
    [∀ j, Finite (A j)] [∀ j, Nonempty (A j)] (h : G.Irreducible) {u : N → ℝ} {s : S}
    (hu : u ∈ interior {w | G.Feasible s w}) (hir : ∀ j, G.limitingMinmax j s < u j) :
    G.PatientPayoff (fun _ => u) :=
  folk_of_communication h.communicatesWithout hu hir

/-- In particular, interior membership in the convex hull of any family of
pure limiting payoffs suffices. The strategies may depend on the date and
the discount as well as the current state.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 199. -/
theorem Irreducible.folk_of_convexHull [Finite N] [Nonempty N] [DecidableEq N] [Finite S]
    [∀ j, Finite (A j)] [∀ j, Nonempty (A j)] (h : G.Irreducible) {u : N → ℝ} {s : S}
    {F : Set (N → ℝ)} (hf : ∀ v ∈ F, ∃ σ : Discount → Pure S A, ∀ i,
      Tendsto (fun d => (G.withDiscount d).pureValue (σ d) s i) atTop (𝓝 (v i)))
    (hu : u ∈ interior (convexHull ℝ F)) (hir : ∀ j, G.limitingMinmax j s < u j) :
    G.PatientPayoff (fun _ => u) := by
  refine h.folk (s := s) (interior_mono (convexHull_min ?_ (G.convex_feasible s)) hu) hir
  intro v hv
  obtain ⟨σ, hσ⟩ := hf v hv
  exact G.feasible_of_pure σ hσ

end

end GameTheoryLib.StochasticGame
