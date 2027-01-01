module

public import GameTheoryLib.Examples.Repeated.NoisyPrisonersDilemma
public import GameTheoryLib.Repeated.PrivateMonitoring.BlackwellOrder

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import GameTheoryLib.MathlibExtras.Mixture
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A prisoners' dilemma with private reports

The same stage game as in the public example now has a different experiment.
Each player gets a good report with probability `p` after the other cooperates
and `q` after the other defects. We solve the full-action regime in which
each player makes the other indifferent between both moves.
-/

namespace GameTheoryLib.Examples.PrivatePrisonersDilemma

@[expose] public section

open MathlibExtras Convexity PrivateGame
open NoisyPrisonersDilemma (stage coin coin_eq)
open PotentialPrisonersDilemma (game pairPayoff)

/-- Both players have the same two actions. The action `false` is cooperation. -/
abbrev full : ∀ i, Set (stage.strategy i) := fun _ => Set.univ

/-- The two players of the dilemma. -/
theorem two : Nat.card Bool = 2 := by simp

private theorem other (j : Bool) : opponent two j = !j := opponent_eq two (by simp)

variable (p q : Set.Icc (0 : ℝ) 1) {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)

/-- Conditional on actions the two private reports are drawn independently.
A true report indicates cooperation by the opponent. -/
noncomputable def channel : Experiment stage.Profile (Bool → Bool) :=
  fun a => independentProduct fun j => coin (if a (!j) then q else p)

/-- The monitored dilemma at a given discount. -/
noncomputable abbrev monitored : PrivateGame Bool (fun _ => Bool) :=
  ⟨stage.repeated δ h₀ h₁, channel p q⟩

/-- The distribution of one's own signal sees only the opponent's action. -/
theorem marginal (a : stage.Profile) (j : Bool) (f : Bool → ℝ) :
    ((monitored p q h₀ h₁).marginal j a).iConvexComb f =
      (coin (if a (!j) then q else p)).iConvexComb f := by
  rw [PrivateGame.marginal_eq]
  exact iConvexComb_independentProduct_apply (fun i => coin (if a (!i) then q else p)) j f

/-- The lower endpoint is the false positive rate divided by informativeness. -/
noncomputable def low : ℝ := q.val / (p.val - q.val)

/-- The upper endpoint is the cooperative payoff less the cost of false alarms. -/
noncomputable def high : ℝ := 3 - (1 - q.val) / (p.val - q.val)

/-- Spread between good and bad continuation promises needed to offset
the immediate unit gain from defection. -/
noncomputable def spread (d : ℝ) : ℝ := (1 - d) / (d * (p.val - q.val))

/-- The reporter promises the upper endpoint after cooperating and observing
good news, and the lower endpoint after defecting and observing bad news.
The other two promises enforce indifference conditional on the reporter's move.

Reference: Ely & Välimäki, *A Robust Folk Theorem for the Prisoner's Dilemma*
(2002), §3, equations (5)–(8), specialized to constant temptation. -/
noncomputable def promise (d : ℝ) (o : Bool × Bool) : ℝ :=
  if o.1 then (if o.2 then low p q + spread p q d else low p q)
  else (if o.2 then high p q else high p q - spread p q d)

private theorem payoff_pair (j x y : Bool) :
    stage.payoff ((monitored p q h₀ h₁).pair two j y x) (opponent two j) =
      pairPayoff 3 2 0 (-1) x y := by
  let a := (monitored p q h₀ h₁).pair two j y x
  have he : stage.payoff a (opponent two j) =
      pairPayoff 3 2 0 (-1) (a (opponent two j)) (a j) := by
    rw [other]
    cases j <;> rfl
  rw [he]
  simp only [a, pair_opponent, pair_self]

private theorem response_eq (j : Bool) (α : MixedStrategy Bool) (γ : Bool × Bool → ℝ)
    (x : Bool) :
    (monitored p q h₀ h₁).response two j α γ x =
      α.iConvexComb fun y =>
        (1 - δ) * pairPayoff 3 2 0 (-1) x y +
        δ * (coin (if x then q else p)).iConvexComb (fun z => γ (y, z)) := by
  unfold response
  refine iConvexComb_congr fun y _ => ?_
  dsimp only
  rw [payoff_pair, marginal, ← other j, pair_opponent]

variable {p q}

private theorem width (hp : q.val < p.val) :
    (p.val - q.val) * (high p q - low p q) = 3 * (p.val - q.val) - 1 := by
  have hg := sub_pos.mpr hp
  unfold high low
  field_simp
  ring

private theorem fit (hp : q.val < p.val) (hd : δ < 1)
    (hc : 1 ≤ 3 * δ * (p.val - q.val)) :
    spread p q δ ∈ Set.Ioc 0 (high p q - low p q) := by
  have hg := sub_pos.mpr hp
  have hdg : 0 < δ * (p.val - q.val) := by linarith
  refine ⟨div_pos (sub_pos.mpr hd) hdg, (div_le_iff₀ hdg).mpr ?_⟩
  nlinarith only [hc, congrArg (δ * ·) (width hp)]

private theorem delivered (hp : q.val < p.val)
    (hc : 1 ≤ 3 * δ * (p.val - q.val)) (x y : Bool) :
    (1 - δ) * pairPayoff 3 2 0 (-1) x y +
        δ * (coin (if x then q else p)).iConvexComb (fun z => promise p q δ (y, z)) =
      if y then low p q else high p q := by
  have hg := sub_pos.mpr hp
  have hdg : 0 < δ * (p.val - q.val) := by linarith
  have hδ := pos_of_mul_pos_left hdg hg.le
  rw [coin_eq]
  cases x <;> cases y <;>
    simp [pairPayoff, promise, spread, low, high] <;> field_simp <;> ring

/-- The four successor promises suffice. Any menu between their range
and the entire interval strongly generates itself, even without convexity. -/
theorem stronglySelfGenerating (hp : q.val < p.val)
    (hc : 1 ≤ 3 * δ * (p.val - q.val)) {V : Bool → Set ℝ}
    (hs : ∀ i o, promise p q δ o ∈ V i) (hv : ∀ i, V i ⊆ Set.Icc (low p q) (high p q)) :
    (monitored p q h₀ h₁).StronglySelfGenerating two full V := by
  intro j v h
  obtain ⟨hl, hu⟩ := hv _ h
  have hw := (fit hp h₁ hc).1.trans_le (fit hp h₁ hc).2
  let r := (v - low p q) / (high p q - low p q)
  have hr : r ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hl) hw.le, (div_le_one hw).mpr (sub_le_sub hu le_rfl)⟩
  let α : MixedStrategy Bool := mix (.single true) (.single false) r
  refine ⟨α, promise p q δ, hs _, fun _ _ => trivial, fun x => ?_⟩
  have he : (monitored p q h₀ h₁).response two j α (promise p q δ) x = v := by
    rw [response_eq, iConvexComb_mix _ _ hr, iConvexComb_single, iConvexComb_single,
      delivered hp hc, delivered hp hc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold r
    field_simp
    ring
  exact ⟨he.le, fun _ => he⟩

private theorem promise_mem (h₁ : δ < 1) (hp : q.val < p.val)
    (hc : 1 ≤ 3 * δ * (p.val - q.val)) (o : Bool × Bool) :
    promise p q δ o ∈ Set.Icc (low p q) (high p q) := by
  obtain ⟨hl, hu⟩ := fit hp h₁ hc
  rcases o with ⟨_ | _, _ | _⟩ <;> constructor <;> simp [promise] <;> linarith

/-- An initial promise and the four possible successor promises form a
finite menu for each player. -/
noncomputable def menu (p q : Set.Icc (0 : ℝ) 1) (d : ℝ) (v : Bool → ℝ) (i : Bool) : Set ℝ :=
  insert (v i) (Set.range (promise p q d))

/-- The state spaces can be finite even at interior targets. -/
theorem finite_menu (p q : Set.Icc (0 : ℝ) 1) (δ : ℝ) (v : Bool → ℝ) (i : Bool) :
    (menu p q δ v i).Finite :=
  (Set.finite_range _).insert _

/-- Each local automaton needs at most one initial and four successor states. -/
theorem card_menu_le (p q : Set.Icc (0 : ℝ) 1) (δ : ℝ) (v : Bool → ℝ) (i : Bool) :
    Nat.card (menu p q δ v i) ≤ 5 := by
  refine (Set.ncard_insert_le (v i) (Set.range (promise p q δ))).trans ?_
  exact (Nat.add_le_add_right (Finite.card_range_le (promise p q δ)) 1).trans (by simp)

/-- Every payoff pair in the closed rectangle has a finite strongly
self-generating witness. -/
theorem menu_stronglySelfGenerating (hp : q.val < p.val) (hc : 1 ≤ 3 * δ * (p.val - q.val))
    {v : Bool → ℝ} (hv : ∀ i, v i ∈ Set.Icc (low p q) (high p q)) :
    (monitored p q h₀ h₁).StronglySelfGenerating two full (menu p q δ v) := by
  refine stronglySelfGenerating h₀ h₁ hp hc (fun i z => Set.mem_insert_of_mem _ ⟨z, rfl⟩) ?_
  intro i
  exact Set.insert_subset (hv i) (Set.range_subset_iff.mpr (promise_mem h₁ hp hc))

/-- The full rectangle is attainable without a public device. Both actions
are optimal after every private history against every opponent state.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §14.1.2,
binary reports and unit temptation. -/
theorem mem_beliefFreePayoffs (hp : q.val < p.val) (hc : 1 ≤ 3 * δ * (p.val - q.val))
    {v : Bool → ℝ} (hv : ∀ i, v i ∈ Set.Icc (low p q) (high p q)) :
    v ∈ (monitored p q h₀ h₁).beliefFreePayoffs := by
  apply (menu_stronglySelfGenerating h₀ h₁ hp hc hv).mem_beliefFreePayoffs
    _ (fun i => Set.mem_insert _ _)
  intro i
  obtain ⟨M, hM⟩ := ((finite_menu p q δ v i).image abs).bddAbove
  exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩

-- Average over the reporter's move before comparing the two incentives.
private theorem equations {j : Bool} {v l u : ℝ} {S : Set ℝ}
    (hv : v ∈ (monitored p q h₀ h₁).strongB two full j S)
    (hs : S ⊆ Set.Icc l u) :
    ∃ a ∈ Set.Icc (0 : ℝ) 3, ∃ c ∈ Set.Icc l u, ∃ b ∈ Set.Icc l u,
      (1 - δ) * a + δ * (q.val * c + (1 - q.val) * b) = v ∧
      (1 - δ) * (a - 1) + δ * (p.val * c + (1 - p.val) * b) = v := by
  obtain ⟨α, γ, hγ, _, hr⟩ := hv
  have hd := (hr true).2 trivial
  have hc := (hr false).2 trivial
  let f (y : Bool) : ℝ := if y then 0 else 3
  have hf (y : Bool) : pairPayoff (3 : ℝ) 2 0 (-1) false y = f y - 1 := by
    cases y <;> norm_num [pairPayoff, f]
  have ht (y : Bool) : pairPayoff (3 : ℝ) 2 0 (-1) true y = f y := by
    cases y <;> rfl
  have hmean {a b : ℝ} (g : Bool → ℝ) (hg : ∀ y, g y ∈ Set.Icc a b) :
      α.iConvexComb g ∈ Set.Icc a b := by
    rw [iConvexComb_eq_sum]
    exact (convex_Icc a b).sum_mem (fun y _ => α.weights_nonneg y) α.total (fun y _ => hg y)
  refine ⟨_, hmean f (by intro y; cases y <;> norm_num [f]),
    _, hmean (fun y => γ (y, true)) (fun y => hs (hγ _)),
    _, hmean (fun y => γ (y, false)) (fun y => hs (hγ _)), ?_⟩
  rw [response_eq] at hd hc
  simp only [Bool.false_eq_true, ↓reduceIte, ht, hf, coin_eq, iConvexComb_add, iConvexComb_sub,
    iConvexComb_const_mul, iConvexComb_const] at hd hc
  exact ⟨hd, hc⟩

private theorem bounds (hp : q.val < p.val) {j : Bool} {v l u : ℝ} {S : Set ℝ}
    (hv : v ∈ (monitored p q h₀ h₁).strongB two full j S)
    (hs : S ⊆ Set.Icc l u) :
    v ∈ Set.Icc ((1 - δ) * low p q + δ * l) ((1 - δ) * high p q + δ * u) := by
  obtain ⟨a, ha, c, hc, b, hb, hd, he⟩ := equations h₀ h₁ hv hs
  have hg := sub_pos.mpr hp
  have hlow : v = (1 - δ) * (a + low p q) + δ * b := by
    unfold low
    field_simp
    linear_combination q.val * he - p.val * hd
  have hhigh : v = (1 - δ) * (a - 3 + high p q) + δ * c := by
    unfold high
    field_simp
    linear_combination (1 - p.val) * hd - (1 - q.val) * he
  constructor
  · rw [hlow]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha.1)
      (sub_nonneg.mpr h₁.le)) (mul_le_mul_of_nonneg_left hb.1 h₀)
  · rw [hhigh]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_of_nonpos_left (sub_nonpos.mpr ha.2))
      (sub_nonneg.mpr h₁.le)) (mul_le_mul_of_nonneg_left hc.2 h₀)

/-- Every bounded full-regime self-generating menu lies in the displayed
interval. The menu may be nonconvex and need not contain its extrema. -/
theorem subset_interval (hp : q.val < p.val) {j : Bool} {S : Set ℝ}
    (hb : BddBelow S) (hu : BddAbove S)
    (hg : S ⊆ (monitored p q h₀ h₁).strongB two full j S) :
    S ⊆ Set.Icc (low p q) (high p q) := by
  intro v hv
  have h (x) (hx : x ∈ S) := bounds h₀ h₁ hp (hg hx)
    (l := sInf S) (u := sSup S) (fun _ hy => ⟨csInf_le hb hy, le_csSup hu hy⟩)
  constructor
  · refine le_trans ?_ (csInf_le hb hv)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h₁)
    linarith only [le_csInf ⟨v, hv⟩ fun x hx => (h x hx).1]
  · refine le_trans (le_csSup hu hv) ?_
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h₁)
    linarith only [csSup_le ⟨v, hv⟩ fun x hx => (h x hx).2]

/-- Sharp patience threshold for a nonempty bounded full-action menu.
This tests indifference between both actions, a stronger requirement than
existence of some belief-free equilibrium. -/
theorem exists_menu_iff (hp : q.val < p.val) (j : Bool) :
    (∃ S : Set ℝ, S.Nonempty ∧ Bornology.IsBounded S ∧
      S ⊆ (monitored p q h₀ h₁).strongB two full j S) ↔
      1 ≤ 3 * δ * (p.val - q.val) := by
  constructor
  · rintro ⟨S, ⟨v, hv⟩, hb, hg⟩
    have hs := subset_interval h₀ h₁ hp hb.bddBelow hb.bddAbove hg
    obtain ⟨a, _, c, hc, b, ha, hd, he⟩ := equations h₀ h₁ (hg hv) hs
    have hw := mul_le_mul_of_nonneg_left (sub_le_sub hc.2 ha.1)
      (mul_nonneg h₀ (sub_nonneg.mpr hp.le))
    linarith only [hw, hd, he, congrArg (δ * ·) (width hp)]
  · intro hc
    have hw := (fit hp h₁ hc).1.trans_le (fit hp h₁ hc).2
    exact ⟨Set.Icc (low p q) (high p q), Set.nonempty_Icc.mpr (sub_nonneg.mp hw.le),
      isCompact_Icc.isBounded, stronglySelfGenerating h₀ h₁ hp hc
        (V := fun _ => Set.Icc (low p q) (high p q)) (fun _ => promise_mem h₁ hp hc)
        (fun _ => Set.Subset.rfl) j⟩

section GeneralReports

-- For a fixed own move, add just enough private noise to obtain the
-- target probabilities. The slope lies in [0,1] and both endpoints fit.
private theorem calibrate {X : Type*} (hp : q.val < p.val)
    (C D : MixedStrategy X) (r : X → Set.Icc (0 : ℝ) 1)
    (hc : p.val ≤ C.iConvexComb fun z => (r z).val)
    (hd : (D.iConvexComb fun z => (r z).val) ≤ q.val) :
    ∃ K : Experiment X Bool, C.iConvexComb K = coin p ∧ D.iConvexComb K = coin q := by
  let c := C.iConvexComb fun z => (r z).val
  let d := D.iConvexComb fun z => (r z).val
  change p.val ≤ c at hc
  change d ≤ q.val at hd
  have hg : 0 < c - d := by linarith
  let m := (p.val - q.val) / (c - d)
  let b := q.val - m * d
  have hm : 0 ≤ m := div_nonneg (sub_nonneg.mpr hp.le) hg.le
  have hu : m ≤ 1 := (div_le_one hg).mpr (by linarith)
  have he : b + m * c = p.val := by
    unfold b
    linarith only [show m * (c - d) = p.val - q.val from div_mul_cancel₀ _ hg.ne']
  have hb : 0 ≤ b := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left hd hm).trans (mul_le_of_le_one_left q.2.1 hu))
  have ht : b + m ≤ 1 := by
    have := mul_le_of_le_one_left (sub_nonneg.mpr p.2.2) hu
    linarith only [this, he, mul_le_mul_of_nonneg_left hc hm]
  let f (z : X) : Set.Icc (0 : ℝ) 1 :=
    ⟨b + m * (r z).val, add_nonneg hb (mul_nonneg hm (r z).2.1),
      (add_le_add le_rfl (mul_le_of_le_one_right hm (r z).2.2)).trans ht⟩
  have law (μ : MixedStrategy X) (s : Set.Icc (0 : ℝ) 1)
      (hs : b + m * (μ.iConvexComb fun z => (r z).val) = s.val) :
      (μ.iConvexComb fun z => coin (f z)) = coin s := by
    apply StdSimplex.weights_inj.mp
    ext x
    rw [weights_iConvexComb_apply]
    have hw (w : Set.Icc (0 : ℝ) 1) :
        (coin w).weights x = if x then w.val else 1 - w.val := by
      cases x <;> simp [coin, StdSimplex.duple]
    cases x <;> simp only [hw, Bool.false_eq_true, ↓reduceIte, f, iConvexComb_add,
      iConvexComb_sub, iConvexComb_const, iConvexComb_const_mul, hs]
  exact ⟨_, law C p he, law D q (show b + m * d = q.val by unfold b; ring)⟩

variable {Z : Bool → Type*} (P : Experiment stage.Profile (∀ i, Z i))

/-- Each player has a test for cooperation with true positive rate at
least `p` and false positive rate at most `q`, for either own action.
Tests can be randomized. A set of good signals gives a zero-one test.

Reference: Ely & Välimäki, *A Robust Folk Theorem for the Prisoner's Dilemma*
(2002), §3, marginal accuracy condition. -/
def Accurate (p q : ℝ) : Prop :=
  ∀ j, ∃ r : Bool → Z j → Set.Icc (0 : ℝ) 1, ∀ a,
    let prob := (P a).iConvexComb fun z => (r (a j) (z j)).val
    if a (!j) then prob ≤ q else p ≤ prob

/-- Sufficiently accurate private reports simulate the binary benchmark.
Both players can use their own realized actions in the simulation. -/
theorem garbling_of_accurate (hp : q.val < p.val) (h : Accurate P p.val q.val) (j : Bool) :
    ((monitored p q h₀ h₁).marginal j).IsGarblingOf
      ((PrivateGame.mk (stage.repeated δ h₀ h₁) P).observationLaw j) := by
  let G := PrivateGame.mk (stage.repeated δ h₀ h₁) P
  obtain ⟨r, hr⟩ := h j
  have hop (x y : Bool) : G.pair two j y x (!j) = x := by rw [← other j, pair_opponent]
  have hc (y : Bool) : p.val ≤ (G.marginal j (G.pair two j y false)).iConvexComb
      (fun z => (r y z).val) := by
    rw [PrivateGame.marginal_eq]
    simpa only [hop, pair_self, Bool.false_eq_true, ↓reduceIte]
      using hr (G.pair two j y false)
  have hd (y : Bool) : (G.marginal j (G.pair two j y true)).iConvexComb
      (fun z => (r y z).val) ≤ q.val := by
    rw [PrivateGame.marginal_eq]
    simpa only [hop, pair_self, ↓reduceIte] using hr (G.pair two j y true)
  choose K hC hD using fun y => calibrate hp _ _ (r y) (hc y) (hd y)
  refine ⟨fun z => K z.1 z.2, funext fun a => ?_⟩
  have he : (monitored p q h₀ h₁).marginal j a = coin (if a (!j) then q else p) := by
    apply StdSimplex.weights_inj.mp
    ext x
    rw [← iConvexComb_weights_single, ← iConvexComb_weights_single, marginal]
  have ha : a = G.pair two j (a j) (a (!j)) := by
    funext k
    by_cases hk : k = j
    · subst k
      rw [pair_self]
    · rw [← opponent_eq two hk, pair_opponent, other]
  rw [he, Experiment.postprocess, observationLaw, iConvexComb_map]
  rw [congrArg (G.marginal j) ha]
  cases a (!j)
  · exact hC _
  · exact hD _

/-- The same payoff rectangle works for arbitrary joint channels meeting
the accuracy bounds. The two players can have different signal alphabets. -/
theorem mem_of_accurate [Finite (∀ i, Z i)] (hp : q.val < p.val) (h : Accurate P p.val q.val)
    (hc : 1 ≤ 3 * δ * (p.val - q.val))
    {v : Bool → ℝ} (hv : ∀ i, v i ∈ Set.Icc (low p q) (high p q)) :
    v ∈ (PrivateGame.mk (stage.repeated δ h₀ h₁) P).beliefFreePayoffs :=
  beliefFreePayoffs_subset_of_observation _ two (garbling_of_accurate h₀ h₁ P hp h)
    (mem_beliefFreePayoffs h₀ h₁ hp hc hv)

open Filter
open scoped Topology

/-- Partial folk theorem. For any discount floor strictly above one third,
each target in the open cooperation square works uniformly above the floor
when the two private tests have sufficiently small error.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 14.1.4,
specialized to unit temptation. -/
theorem almostPerfect {v : Bool → ℝ} (hv : ∀ i, v i ∈ Set.Ioo (0 : ℝ) 2)
    {d : ℝ} (hd : 1 / 3 < d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1), d ≤ δ →
      ∀ {Z : Bool → Type*} [Finite (∀ i, Z i)] (P : Experiment stage.Profile (∀ i, Z i)),
        Accurate P (1 - ε) ε →
          v ∈ (PrivateGame.mk (stage.repeated δ h₀ h₁) P).beliefFreePayoffs := by
  have targets : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ε < min (v i / 2) ((2 - v i) / 2) :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (lt_min (by linarith [(hv i).1]) (by linarith [(hv i).2])))
  filter_upwards [targets, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < (3 * d - 1) / 6 by linarith)] with ε he hb hδ
  intro δ h₀ h₁ hfloor Z hfin P ha
  obtain ⟨hl, hu⟩ := hb
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 - ε, by constructor <;> linarith⟩
  let q : Set.Icc (0 : ℝ) 1 := ⟨ε, by constructor <;> linarith⟩
  have hg : q.val < p.val := by change ε < 1 - ε; linarith
  refine mem_of_accurate h₀ h₁ P hg ha ?_ (fun i => ?_)
  · change 1 ≤ 3 * δ * (1 - ε - ε)
    nlinarith only [hδ.2, hfloor, mul_le_mul_of_nonneg_right h₁.le hl.le]
  · obtain ⟨hv₁, hv₂⟩ := lt_min_iff.mp (he i)
    have hgap := sub_pos.mpr hg
    have hlow : low p q ≤ 2 * ε := by
      rw [low, div_le_iff₀ hgap]
      change ε ≤ 2 * ε * (1 - ε - ε)
      nlinarith
    have hhigh : high p q = 2 - low p q := by
      unfold high low
      field_simp
      dsimp only [p, q]
      ring
    exact ⟨by linarith, by linarith⟩

end GeneralReports

end

end GameTheoryLib.Examples.PrivatePrisonersDilemma
