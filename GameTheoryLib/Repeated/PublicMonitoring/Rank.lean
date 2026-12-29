module

public import GameTheoryLib.Repeated.PublicMonitoring.HalfSpace
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import GameTheoryLib.MathlibExtras.ProductLaw
import GameTheoryLib.MathlibExtras.SignalInterpolation
import Mathlib.Tactic.Linarith

/-!
# Rank conditions for public signals

Deviation rows are signal laws conditional on one pure action. The two
families of rows for a pair of players average to the same law. Delete
one supported row to test for maximal rank. A single such pair suffices
to cancel the weighted sum of transfers in a noncoordinate direction.
-/

namespace GameTheoryLib.PublicGame

public section

open MathlibExtras Convexity StrategicGame

variable {N Y : Type*} [Fintype N] [DecidableEq N] (D : PublicGame N Y)
  {α : D.game.stage.mixedExtension.Profile} {i j : N} {l v : N → ℝ} {x : Y → N → ℝ}

/-- The public signal law when player `i` alone switches to a pure action. -/
noncomputable abbrev deviationLaw (α : D.game.stage.mixedExtension.Profile)
    (i : N) (a : D.game.stage.strategy i) : MixedStrategy Y :=
  D.signalLaw (deviate α i (.single a))

/-- Individual full rank for one player is independence of the deviation rows.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 9.2.1. -/
@[expose] def IndividualFullRank (α : D.game.stage.mixedExtension.Profile) (i : N) : Prop :=
  LinearIndependent ℝ (fun a y => (D.deviationLaw α i a).weights y)

/-- Pairwise full rank. The common mixture makes one row redundant.
Deleting any supported row of the second player leaves exactly
`|Aᵢ| + |Aⱼ| - 1` rows, so independence after one such deletion suffices.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 9.2.2. -/
@[expose] def PairwiseFullRank (α : D.game.stage.mixedExtension.Profile) (i j : N) : Prop :=
  ∃ b ∈ (α j).weights.support, LinearIndependent ℝ
    (Sum.elim (fun a y => (D.deviationLaw α i a).weights y)
      (fun a : {a // a ≠ b} => fun y => (D.deviationLaw α j a).weights y))

/-- Orthogonal transfers enforce the prescription at its stage payoff.
Their weighted sum vanishes separately for every signal.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), §8.1. -/
@[expose] def OrthogonallyEnforceable (α : D.game.stage.mixedExtension.Profile)
    (l : N → ℝ) : Prop :=
  ∃ x, D.EnforcesTransfer α x (D.game.stage.expectedPayoff α) ∧ ∀ y, l ⬝ᵥ x y = 0

/-- Integrate a test function after overwriting one action in the stage draw. -/
theorem iConvexComb_deviationLaw (α : D.game.stage.mixedExtension.Profile)
    (i : N) (a : D.game.stage.strategy i) (f : Y → ℝ) :
    (D.deviationLaw α i a).iConvexComb f =
      (independentProduct α).iConvexComb fun s => (D.signal (deviate s i a)).iConvexComb f := by
  rw [deviationLaw, signalLaw, ← iConvexComb_assoc, deviate, iConvexComb_independentProduct_update,
    iConvexComb_single]

/-- Average the deviation laws under the player's prescription to recover
the public signal law, tested against an arbitrary scalar function. -/
theorem average_deviationLaw (α : D.game.stage.mixedExtension.Profile) (i : N) (f : Y → ℝ) :
    ((α i).iConvexComb fun a => (D.deviationLaw α i a).iConvexComb f) =
      (D.signalLaw α).iConvexComb f := by
  simp_rw [iConvexComb_deviationLaw]
  rw [signalLaw, ← iConvexComb_assoc]
  exact iConvexComb_independentProduct_resample α i (fun s => (D.signal s).iConvexComb f)

/-- Indifference across all own actions suffices to deliver the prescribed payoff. -/
theorem enforcesTransfer_of_indifferent (h : ∀ i a,
    D.game.stage.expectedPayoff (deviate α i (.single a)) i +
      (D.deviationLaw α i a).iConvexComb (fun y => x y i) = v i) :
    D.EnforcesTransfer α x v := by
  refine ⟨fun i => ?_, fun i a => (h i a).le⟩
  have he := D.game.stage.expectedPayoff_update α i (α i)
  rw [deviate_eq_self] at he
  rw [he, ← D.average_deviationLaw α i, ← iConvexComb_add]
  simp only [h, iConvexComb_const]

/-- An enforcing transfer makes every supported pure action optimal. -/
theorem EnforcesTransfer.optimal {D : PublicGame N Y} {α : D.game.stage.mixedExtension.Profile}
    (h : D.EnforcesTransfer α x v) (i : N) {a : D.game.stage.strategy i}
    (ha : a ∈ (α i).weights.support) (b : D.game.stage.strategy i) :
    D.game.stage.expectedPayoff (deviate α i (.single b)) i +
      (D.deviationLaw α i b).iConvexComb (fun y => x y i) ≤
    D.game.stage.expectedPayoff (deviate α i (.single a)) i +
      (D.deviationLaw α i a).iConvexComb (fun y => x y i) := by
  let f (z : D.game.stage.strategy i) := D.game.stage.expectedPayoff (deviate α i (.single z)) i +
    (D.deviationLaw α i z).iConvexComb (fun y => x y i)
  apply (iConvexComb_max_iff (α i) f).mp _ a ha b
  intro q
  refine (iConvexComb_mono (g := fun _ => v i) fun z _ => h.incentive i z).trans_eq ?_
  unfold f
  rw [iConvexComb_const, iConvexComb_add, ← expectedPayoff_update, deviate_eq_self,
    average_deviationLaw, h.delivery]

/-- Every mixed stage Nash equilibrium works in every direction with zero transfers.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 9.2.1. -/
theorem orthogonallyEnforceable_of_nash (hn : D.game.stage.mixedExtension.IsNashEquilibrium α)
    (l : N → ℝ) : D.OrthogonallyEnforceable α l := by
  refine ⟨fun _ _ => 0, ⟨fun i => ?_, fun i a => ?_⟩, fun _ => dotProduct_zero _⟩
  · rw [iConvexComb_const, add_zero]
  · rw [iConvexComb_const, add_zero]
    exact hn i (.single a)

variable {D}

/-- Independence for a pair implies independence for its first player. -/
theorem PairwiseFullRank.individual (h : D.PairwiseFullRank α i j) :
    D.IndividualFullRank α i := by
  obtain ⟨b, _, hb⟩ := h
  exact hb.comp Sum.inl Sum.inl_injective

/-- With at least two players pairwise full rank implies individual full rank. -/
theorem individualFullRank_of_pairwise [Nontrivial N]
    (h : ∀ i j, i ≠ j → D.PairwiseFullRank α i j) (i : N) : D.IndividualFullRank α i := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact (h i j hj.symm).individual

/-- Orthogonal enforcement attains the full stage score. -/
theorem OrthogonallyEnforceable.mem_scorable (h : D.OrthogonallyEnforceable α l) :
    D.game.stage.expectedPayoff α ∈ D.scorable l := by
  obtain ⟨x, he, hx⟩ := h
  exact ⟨α, x, he, fun y => (hx y).le⟩

/-- For an enforceable profile the only extra condition in a nonzero
coordinate direction is that the player is already best responding.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 9.2.1. -/
theorem EnforcesTransfer.orthogonallyEnforceable_single_iff (h : D.EnforcesTransfer α x v)
    (i : N) {t : ℝ} (ht : t ≠ 0) :
    D.OrthogonallyEnforceable α (Pi.single i t) ↔
      ∀ a, D.game.stage.expectedPayoff (deviate α i (.single a)) i ≤
        D.game.stage.expectedPayoff α i := by
  constructor
  · rintro ⟨f, he, hf⟩ a
    have hz (y) : f y i = 0 := by
      exact (mul_eq_zero.mp ((single_dotProduct (f y) t i).symm.trans (hf y))).resolve_left ht
    simpa only [hz, iConvexComb_const, add_zero] using he.incentive i a
  · intro hb
    let u := D.game.stage.expectedPayoff α
    let f (y : Y) (k : N) := if k = i then 0 else x y k + (u - v) k
    have he := h.translate D u
    refine ⟨f, ⟨fun k => ?_, fun k a => ?_⟩, fun y => by simp [f]⟩
    · by_cases hk : k = i
      · simp [f, hk]
      · simpa only [f, hk, ↓reduceIte, Pi.add_apply] using he.delivery k
    · by_cases hk : k = i
      · subst k
        simpa [f, iConvexComb_const] using hb a
      · simpa only [f, hk, ↓reduceIte, Pi.add_apply] using he.incentive k a

variable [Finite Y]

/-- Jointly interpolate two sets of deviation returns with a common expected value. -/
theorem PairwiseFullRank.interpolate (h : D.PairwiseFullRank α i j)
    {u : D.game.stage.strategy i → ℝ} {v : D.game.stage.strategy j → ℝ}
    (hu : (α i).iConvexComb u = (α j).iConvexComb v) :
    ∃ f : Y → ℝ, (∀ a, (D.deviationLaw α i a).iConvexComb f = u a) ∧
      ∀ b, (D.deviationLaw α j b).iConvexComb f = v b := by
  obtain ⟨b, hb, hl⟩ := h
  exact exists_common_iConvexComb hb hl (fun f =>
    (D.average_deviationLaw α i f).trans (D.average_deviationLaw α j f).symm) hu

/-- Maximal pairwise rank is equivalent to solving every compatible
pair of systems, independently of the choice of deleted row. -/
theorem pairwiseFullRank_iff_interpolate [Finite (D.game.stage.strategy i)]
    [Finite (D.game.stage.strategy j)] :
    D.PairwiseFullRank α i j ↔
      ∀ (u : D.game.stage.strategy i → ℝ) (v : D.game.stage.strategy j → ℝ),
        (α i).iConvexComb u = (α j).iConvexComb v →
        ∃ f : Y → ℝ, (∀ a, (D.deviationLaw α i a).iConvexComb f = u a) ∧
          ∀ b, (D.deviationLaw α j b).iConvexComb f = v b := by
  classical
  refine ⟨fun h _ _ => h.interpolate, fun h => ?_⟩
  obtain ⟨b, hb⟩ := (α j).support_weights_nonempty
  refine ⟨b, hb, ?_⟩
  let R := Sum.elim (D.deviationLaw α i)
    (fun a : {a // a ≠ b} => D.deviationLaw α j a)
  suffices LinearIndependent ℝ (fun a y => (R a).weights y) by
    convert! this using 1
    funext a
    cases a <;> rfl
  apply linearIndependent_weights_iff.mpr
  intro t
  let u a := t (.inl a)
  let w a := if ha : a = b then 0 else t (.inr ⟨a, ha⟩)
  let r := ((α i).iConvexComb u - (α j).iConvexComb w) / (α j).weights b
  let v a := w a + if a = b then r else 0
  have he : (α i).iConvexComb u = (α j).iConvexComb v := by
    unfold v r
    rw [iConvexComb_add, iConvexComb_ite, mul_div_cancel₀ _ (Finsupp.mem_support_iff.mp hb),
      add_sub_cancel]
  obtain ⟨f, hf, hg⟩ := h u v he
  refine ⟨f, ?_⟩
  rintro (a | ⟨a, ha⟩)
  · exact hf a
  · simpa [R, v, w, ha] using hg a

/-- Pairwise full rank is symmetric in the two players. -/
theorem PairwiseFullRank.symm [Finite (D.game.stage.strategy i)]
    [Finite (D.game.stage.strategy j)] (h : D.PairwiseFullRank α i j) :
    D.PairwiseFullRank α j i := by
  apply pairwiseFullRank_iff_interpolate.mpr
  intro u v he
  obtain ⟨f, hf, hg⟩ := h.interpolate he.symm
  exact ⟨f, hg, hf⟩

variable (D)

/-- Individual full rank lets us enforce any target with indifference
even for unused actions.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 9.2.1. -/
theorem exists_enforcesTransfer_of_individualFullRank
    (h : ∀ i, D.IndividualFullRank α i) (v : N → ℝ) :
    ∃ x, D.EnforcesTransfer α x v := by
  choose f hf using fun i => exists_iConvexComb_eq_of_linearIndependent (h i)
    (fun a => v i - D.game.stage.expectedPayoff (deviate α i (.single a)) i)
  refine ⟨fun y i => f i y, D.enforcesTransfer_of_indifferent fun i a => ?_⟩
  rw [hf, add_sub_cancel]

variable {D}

omit [Finite Y] in
private theorem EnforcesTransfer.sub_of_zero (h : D.EnforcesTransfer α x v)
    {z : Y → N → ℝ} (hz : ∀ i a, (D.deviationLaw α i a).iConvexComb (fun y => z y i) = 0) :
    D.EnforcesTransfer α (fun y => x y - z y) v := by
  constructor
  · intro i
    have he := D.average_deviationLaw α i (fun y => z y i)
    simp only [hz, iConvexComb_const] at he
    simp only [Pi.sub_apply, iConvexComb_sub, ← he, sub_zero, h.delivery]
  · intro i a
    simp only [Pi.sub_apply, iConvexComb_sub, deviationLaw] at hz ⊢
    rw [hz, sub_zero]
    exact h.incentive i a

/-- Two nonzero coordinates with pairwise full rank suffice to balance
the transfers of *all* players. Split the directional sum into two terms,
each invisible to every deviation of the corresponding player.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemmas 8.1.1 and 9.2.2. -/
theorem PairwiseFullRank.orthogonallyEnforceable (h : D.PairwiseFullRank α i j)
    (hi : l i ≠ 0) (hj : l j ≠ 0)
    (he : D.EnforcesTransfer α x (D.game.stage.expectedPayoff α)) :
    D.OrthogonallyEnforceable α l := by
  let f (y : Y) := l ⬝ᵥ x y
  have hzero : (D.signalLaw α).iConvexComb f = 0 :=
    (add_eq_left.mp (he.score D l).symm)
  obtain ⟨g, hgi, hgj⟩ := h.interpolate (u := fun a => (D.deviationLaw α i a).iConvexComb f)
    (v := fun _ => 0) (by rw [D.average_deviationLaw, hzero, iConvexComb_const])
  let z (y : Y) : N → ℝ :=
    Pi.single i ((l i)⁻¹ * (f y - g y)) + Pi.single j ((l j)⁻¹ * g y)
  refine ⟨fun y => x y - z y, he.sub_of_zero ?_, ?_⟩
  · intro k a
    simp only [z, Pi.add_apply, iConvexComb_add]
    have aux (m : N) (u : Y → ℝ) (hu : ∀ b, (D.deviationLaw α m b).iConvexComb u = 0) :
        (D.deviationLaw α k a).iConvexComb (fun y => (Pi.single m (u y) : N → ℝ) k) = 0 := by
      by_cases hk : k = m
      · subst k
        simpa using hu a
      · simp [Pi.single_eq_of_ne hk]
    rw [aux i (fun y => (l i)⁻¹ * (f y - g y)) (by
      intro b
      rw [iConvexComb_const_mul, iConvexComb_sub, hgi, sub_self, mul_zero]), zero_add]
    exact aux j (fun y => (l j)⁻¹ * g y) (by
      intro b
      rw [iConvexComb_const_mul, hgj, mul_zero])
  · intro y
    simp only [z, dotProduct_sub, dotProduct_add, dotProduct_single, mul_inv_cancel_left₀ hi,
      mul_inv_cancel_left₀ hj, sub_add_cancel, f, sub_self]

end

end GameTheoryLib.PublicGame
