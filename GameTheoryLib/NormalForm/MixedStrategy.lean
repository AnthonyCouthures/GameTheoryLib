module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import GameTheoryLib.NormalForm.Basic
public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Mixed strategies and mixed extensions

A mixed strategy is a finitely supported real probability distribution over
actions, represented by Mathlib's `Convexity.StdSimplex ℝ`. For finite-player
real-payoff strategic games (with arbitrary, possibly infinite action types),
the mixed extension evaluates each player's expected payoff under independent
draws across the finite product of supports.
-/

namespace GameTheoryLib

@[expose] public section

open Convexity MathlibExtras

/-- A mixed strategy is a finitely supported probability distribution on actions.
The pure action `a` is represented by `StdSimplex.single a`. -/
abbrev MixedStrategy (A : Type*) := StdSimplex ℝ A

namespace StrategicGame

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Expected payoff of player `i` under independent mixed strategies `μ`.
Each strategy has finite support, so the sum runs over the finite product of
supports without requiring finite action types. -/
noncomputable def expectedPayoff (G : StrategicGame N ℝ)
    (μ : ∀ j, MixedStrategy (G.strategy j)) (i : N) : ℝ :=
  ∑ a ∈ Fintype.piFinset (fun j => (μ j).weights.support),
    (∏ j, (μ j).weights (a j)) * G.payoff a i

/-- The mixed extension of a finite-player real-payoff strategic game: each
player chooses a mixed strategy and receives their expected payoff under
independent draws. -/
noncomputable abbrev mixedExtension (G : StrategicGame N ℝ) : StrategicGame N ℝ where
  strategy j := MixedStrategy (G.strategy j)
  payoff := G.expectedPayoff

variable (G : StrategicGame N ℝ)

@[simp]
theorem mixedExtension_payoff (μ : G.mixedExtension.Profile) (i : N) :
    G.mixedExtension.payoff μ i = G.expectedPayoff μ i := rfl

/-- Playing point masses recovers the original pure payoff. -/
@[simp]
theorem expectedPayoff_single (a : G.Profile) (i : N) :
    G.expectedPayoff (fun j => .single (a j)) i = G.payoff a i := by
  simp [expectedPayoff, Fintype.piFinset_singleton]

/-- On finite action types, expected payoff sums over every pure profile weighted
by the product of the players' action probabilities. -/
theorem expectedPayoff_eq_sum [∀ j, Fintype (G.strategy j)]
    (μ : ∀ j, MixedStrategy (G.strategy j)) (i : N) :
    G.expectedPayoff μ i = ∑ a : G.Profile, (∏ j, (μ j).weights (a j)) * G.payoff a i := by
  refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
  rw [Fintype.mem_piFinset] at ha
  obtain ⟨j, hj⟩ := not_forall.mp ha
  rw [Finsupp.notMem_support_iff] at hj
  rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, zero_mul]

/-- Replacing player `i`'s mixed strategy evaluates expected payoff as the convex
combination of player `i`'s pure-deviation expected payoffs. -/
theorem expectedPayoff_update (μ : G.mixedExtension.Profile) (i : N)
    (p : MixedStrategy (G.strategy i)) :
    G.expectedPayoff (deviate μ i p) i =
      p.iConvexComb fun a_i => G.expectedPayoff (deviate μ i (.single a_i)) i := by
  classical
  simp only [expectedPayoff, iConvexComb_eq_sum, Finsupp.sum, smul_eq_mul]
  let S : Finset G.Profile :=
    Fintype.piFinset fun j => (Function.update μ i p j).weights.support
  have hmaps : ∀ a ∈ S, a i ∈ p.weights.support := fun a ha => by
    have h := (Fintype.mem_piFinset.mp ha) i
    simpa only [Function.update_self] using h
  change ∑ a ∈ S, _ = _
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hfilter :
      S.filter (fun a => a i = b) =
        Fintype.piFinset fun j => (Function.update μ i (.single b) j).weights.support := by
    ext a
    simp only [S, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨ha, hab⟩ j
      by_cases hji : j = i
      · subst hji
        simp [hab]
      · simpa [Function.update_of_ne hji] using ha j
    · intro ha
      have hai : a i = b := by
        have h := ha i
        simp only [Function.update_self] at h
        rw [(StdSimplex.support_weights_eq_singleton (w := .single b) (x := b)).mpr rfl,
          Finset.mem_singleton] at h
        exact h
      refine ⟨fun j => ?_, hai⟩
      by_cases hji : j = i
      · subst hji
        simpa [hai] using hb
      · simpa [Function.update_of_ne hji] using ha j
  rw [hfilter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hai : a i = b := by
    have h := (Fintype.mem_piFinset.mp ha) i
    simp only [Function.update_self] at h
    rw [(StdSimplex.support_weights_eq_singleton (w := .single b) (x := b)).mpr rfl,
      Finset.mem_singleton] at h
    exact h
  rw [← mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hprod :
      ∏ j ∈ Finset.univ.erase i, (Function.update μ i p j).weights (a j) =
        ∏ j ∈ Finset.univ.erase i, (Function.update μ i (.single b) j).weights (a j) :=
    Finset.prod_congr rfl fun j hj => by
      simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hprod]
  simp [hai]

open Finset in
/-- Under independent mixed strategies, a player who switches to the pure action `a` in
every profile earns the expected payoff of the mixed profile where they play `a`. -/
theorem iConvexComb_independentProduct_deviate (μ : G.mixedExtension.Profile) (i : N)
    (a : G.strategy i) :
    ((independentProduct μ).iConvexComb fun s => G.payoff (deviate s i a) i) =
      G.expectedPayoff (deviate μ i (.single a)) i := by
  classical
  have hone : ∑ b ∈ (μ i).weights.support, (μ i).weights b = 1 := (μ i).total
  have hsupp (y : G.Profile) :
      y ∈ Fintype.piFinset (fun j => (Function.update μ i (.single a) j).weights.support) ↔
        y i = a ∧ ∀ j ≠ i, y j ∈ (μ j).weights.support := by
    rw [Fintype.mem_piFinset]
    refine ⟨fun h => ⟨?_, fun j hj => ?_⟩, fun h j => ?_⟩
    · simpa using h i
    · simpa [Function.update_of_ne hj] using h j
    · by_cases hj : j = i
      · subst hj
        simp [h.1]
      · simpa [Function.update_of_ne hj] using h.2 j hj
  have hexp : G.expectedPayoff (Function.update μ i (.single a)) i =
      ∑ z ∈ (μ i).weights.support ×ˢ
          Fintype.piFinset (fun j => (Function.update μ i (.single a) j).weights.support),
        (μ i).weights z.1 *
          ((∏ j, (Function.update μ i (.single a) j).weights (z.2 j)) * G.payoff z.2 i) := by
    simp only [sum_product, ← mul_sum, ← sum_mul, hone, one_mul, expectedPayoff]
  rw [iConvexComb_independentProduct, hexp]
  refine sum_nbij' (fun x => (x i, Function.update x i a)) (fun z => Function.update z.2 i z.1)
    ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Fintype.mem_piFinset] at hx
    refine mem_product.mpr ⟨hx i, (hsupp _).mpr ⟨by simp, fun j hj => ?_⟩⟩
    simpa [Function.update_of_ne hj] using hx j
  · intro x hx
    obtain ⟨hb, hy⟩ := mem_product.mp hx
    refine Fintype.mem_piFinset.mpr fun j => ?_
    by_cases hj : j = i
    · subst hj
      simpa using hb
    · simpa [Function.update_of_ne hj] using ((hsupp _).mp hy).2 j hj
  · intro x _
    simp
  · rintro ⟨b, y⟩ hx
    have hy := ((hsupp _).mp (mem_product.mp hx).2).1
    simp [← hy]
  · intro x _
    have hrest : ∏ j, (Function.update μ i (.single a) j).weights (Function.update x i a j) =
        ∏ j ∈ univ.erase i, (μ j).weights (x j) := by
      rw [← mul_prod_erase _ _ (mem_univ i), Function.update_self, Function.update_self]
      simp only [StdSimplex.weights_single, Finsupp.single_eq_same, one_mul]
      exact prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (ne_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
    dsimp only
    rw [hrest, ← mul_prod_erase _ _ (mem_univ i), mul_assoc]

/-- A mixed strategy is a best response for player `i` against `μ` if and only if
every pure action in its support achieves the maximum pure-deviation expected payoff. -/
theorem isBestResponse_mixedExtension_iff (μ : G.mixedExtension.Profile) (i : N)
    (p : MixedStrategy (G.strategy i)) :
    G.mixedExtension.IsBestResponse μ i p ↔
      ∀ a ∈ p.weights.support, ∀ b : G.strategy i,
        G.expectedPayoff (deviate μ i (.single b)) i ≤
          G.expectedPayoff (deviate μ i (.single a)) i := by
  have h : G.mixedExtension.IsBestResponse μ i p ↔
      ∀ q : MixedStrategy (G.strategy i),
        q.iConvexComb (fun a_i => G.expectedPayoff (deviate μ i (.single a_i)) i) ≤
          p.iConvexComb (fun a_i => G.expectedPayoff (deviate μ i (.single a_i)) i) :=
    forall_congr' fun q => by
      change G.expectedPayoff (deviate μ i q) i ≤
        G.expectedPayoff (deviate μ i p) i ↔ _
      rw [G.expectedPayoff_update μ i q, G.expectedPayoff_update μ i p]
  exact h.trans (iConvexComb_max_iff p _)

/-- A mixed profile is a Nash equilibrium of the mixed extension if and only if
every pure action in every player's support is a best response to the opponents'
mixed strategies. -/
theorem isNashEquilibrium_mixedExtension_iff (μ : G.mixedExtension.Profile) :
    G.mixedExtension.IsNashEquilibrium μ ↔
      ∀ i, ∀ a ∈ (μ i).weights.support, ∀ b : G.strategy i,
        G.expectedPayoff (deviate μ i (.single b)) i ≤
          G.expectedPayoff (deviate μ i (.single a)) i :=
  (isNashEquilibrium_iff_isBestResponse (G := G.mixedExtension) (σ := μ)).trans
    (forall_congr' fun i => G.isBestResponse_mixedExtension_iff μ i (μ i))

/-- At a mixed equilibrium every action played with positive probability
earns the equilibrium payoff. An unused action need only earn at most that much.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.2, eq. (40), with strict positivity. -/
theorem IsNashEquilibrium.expectedPayoff_eq_of_pos {G : StrategicGame N ℝ}
    {μ : G.mixedExtension.Profile} (h : G.mixedExtension.IsNashEquilibrium μ)
    {i : N} {a : G.strategy i} (ha : 0 < (μ i).weights a) :
    G.expectedPayoff μ i = G.expectedPayoff (deviate μ i (.single a)) i := by
  have hb := (G.isNashEquilibrium_mixedExtension_iff μ).mp h i a
    (Finsupp.mem_support_iff.mpr ha.ne')
  refine le_antisymm ?_ (h i (.single a))
  have he := G.expectedPayoff_update μ i (μ i)
  rw [deviate_eq_self] at he
  rw [he, ← iConvexComb_const (μ i) (G.expectedPayoff (deviate μ i (.single a)) i)]
  simpa only [add_zero] using iConvexComb_le_add (μ i)
    (f := fun b => G.expectedPayoff (deviate μ i (.single b)) i)
    (g := fun _ => G.expectedPayoff (deviate μ i (.single a)) i)
    (c := 0) (fun b _ => by simpa only [add_zero] using hb b)

/-- If every pure action of every player earns the same expected payoff against the
remaining players' mixed strategies in `μ`, then `μ` is a mixed Nash equilibrium. -/
theorem isNashEquilibrium_mixedExtension_of_const_pure {G : StrategicGame N ℝ}
    {μ : G.mixedExtension.Profile}
    (h : ∀ i (a b : G.strategy i),
      G.expectedPayoff (deviate μ i (.single a)) i =
        G.expectedPayoff (deviate μ i (.single b)) i) :
    G.mixedExtension.IsNashEquilibrium μ :=
  (G.isNashEquilibrium_mixedExtension_iff μ).mpr fun i a _ b => (h i b a).le

/-- Against uniform opponent strategies `StdSimplex.barycenter`, player `i`'s
expected payoff from pure action `a_i` equals the average of `G.payoff` over all
profiles with coordinate `i` fixed to `a_i`. -/
theorem expectedPayoff_uniform_update_single
    [∀ j, Fintype (G.strategy j)] [∀ j, Nonempty (G.strategy j)]
    (i : N) (a_i : G.strategy i) :
    let unif : G.mixedExtension.Profile := fun _ => .barycenter
    G.expectedPayoff (deviate unif i (.single a_i)) i =
      (∏ j, (Fintype.card (G.strategy j) : ℝ)⁻¹) *
        ∑ a : G.Profile, G.payoff (deviate a i a_i) i := by
  classical
  intro unif
  rw [expectedPayoff_eq_sum]
  have hcard : (Fintype.card (G.strategy i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hlhs :
      ∑ a : G.Profile,
          (∏ j, (Function.update unif i (.single a_i) j).weights (a j)) * G.payoff a i =
        (∏ j ∈ Finset.univ.erase i, (Fintype.card (G.strategy j) : ℝ)⁻¹) *
          ∑ a ∈ Finset.univ.filter (fun a : G.Profile => a i = a_i), G.payoff a i := by
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    have hprod :
        ∏ j ∈ Finset.univ.erase i, (Function.update unif i (.single a_i) j).weights (a j) =
          ∏ j ∈ Finset.univ.erase i, (Fintype.card (G.strategy j) : ℝ)⁻¹ :=
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), StdSimplex.weights_barycenter_apply]
    rw [hprod]
    by_cases ha : a i = a_i
    · simp [ha]
    · simp [ha]
  have hrhs :
      ∑ a : G.Profile, G.payoff (Function.update a i a_i) i =
        (Fintype.card (G.strategy i) : ℝ) *
          ∑ a ∈ Finset.univ.filter (fun a : G.Profile => a i = a_i), G.payoff a i := by
    have hfib :
        ∑ a : G.Profile, G.payoff (Function.update a i a_i) i =
          ∑ b : G.strategy i,
            ∑ a ∈ Finset.univ.filter (fun a : G.Profile => a i = b),
              G.payoff (Function.update a i a_i) i :=
      (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    rw [hfib]
    have hconst (b : G.strategy i) :
        ∑ a ∈ Finset.univ.filter (fun a : G.Profile => a i = b),
            G.payoff (Function.update a i a_i) i =
          ∑ a ∈ Finset.univ.filter (fun a : G.Profile => a i = a_i), G.payoff a i := by
      refine Finset.sum_nbij (fun a => Function.update a i a_i) ?_ ?_ ?_ ?_
      · intro a _
        simp
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
        funext j
        by_cases hj : j = i
        · subst hj
          exact ha₁.trans ha₂.symm
        · have h := congrFun heq j
          simpa [Function.update_of_ne hj] using h
      · intro a' ha'
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha'
        refine ⟨Function.update a' i b, ?_, ?_⟩
        · simp
        · simp [Function.update_idem, ha']
      · intro _ _
        rfl
    simp [hconst]
  rw [hlhs, hrhs, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [← mul_assoc, mul_comm ((Fintype.card (G.strategy i) : ℝ)⁻¹),
    mul_assoc _ ((Fintype.card (G.strategy i) : ℝ)⁻¹), inv_mul_cancel₀ hcard, mul_one]

/-- The expected value of a function of the pure profile under independent mixed strategies. -/
noncomputable def expectedValue (G : StrategicGame N ℝ) (Φ : G.Profile → ℝ)
    (μ : G.mixedExtension.Profile) : ℝ :=
  (independentProduct μ).iConvexComb Φ

/-- Expected payoffs are expected values of the payoff function. -/
theorem expectedPayoff_eq_expectedValue (G : StrategicGame N ℝ) (μ : G.mixedExtension.Profile)
    (i : N) : G.expectedPayoff μ i = G.expectedValue (fun σ => G.payoff σ i) μ :=
  (iConvexComb_independentProduct μ _).symm

/-- The expected value is an average over any single player's mixed strategy. -/
theorem expectedValue_update (G : StrategicGame N ℝ) (Φ : G.Profile → ℝ)
    (μ : G.mixedExtension.Profile) (i : N) (p : MixedStrategy (G.strategy i)) :
    G.expectedValue Φ (Function.update μ i p) =
      p.iConvexComb fun a => G.expectedValue Φ (Function.update μ i (.single a)) := by
  let H : StrategicGame N ℝ := ⟨G.strategy, fun σ _ => Φ σ⟩
  have h := H.expectedPayoff_update μ i p
  simp only [H.expectedPayoff_eq_expectedValue] at h
  exact h

/-- A bound on a function of pure profiles also bounds its expected value. -/
theorem abs_expectedValue_le {G : StrategicGame N ℝ} {Φ : G.Profile → ℝ} {B : ℝ}
    (hB : ∀ σ, |Φ σ| ≤ B) (μ : G.mixedExtension.Profile) : |G.expectedValue Φ μ| ≤ B := by
  apply abs_le.mpr
  constructor
  · exact (iConvexComb_const (independentProduct μ) (-B)).symm.trans_le
      (iConvexComb_mono fun σ _ => (abs_le.mp (hB σ)).1)
  · exact (iConvexComb_mono (p := independentProduct μ) (g := fun _ => B)
      fun σ _ => (abs_le.mp (hB σ)).2).trans_eq (iConvexComb_const _ _)

/-- Independent mixing preserves each player's payoff error bound, even for
infinite action sets. -/
theorem abs_expectedPayoff_sub_le {N : Type*} [DecidableEq N] [Fintype N]
    {H : StrategicGame N ℝ} {w : H.Profile → N → ℝ} {δ : N → ℝ}
    (hd : ∀ p i, |w p i - H.payoff p i| ≤ δ i) (p : H.mixedExtension.Profile) (i : N) :
    |(StrategicGame.mk H.strategy w).expectedPayoff p i - H.expectedPayoff p i| ≤ δ i := by
  have havg (f g : H.Profile → ℝ) (hf : ∀ a, f a - g a ≤ δ i) :
      (independentProduct p).iConvexComb f - (independentProduct p).iConvexComb g ≤ δ i :=
    sub_le_iff_le_add'.mpr (iConvexComb_le_add _ fun a _ => sub_le_iff_le_add'.mp (hf a))
  rw [abs_sub_le_iff]
  constructor
  · simpa only [iConvexComb_independentProduct, expectedPayoff] using
      havg (fun a => w a i) (fun a => H.payoff a i) fun a => (abs_sub_le_iff.mp (hd a i)).1
  · simpa only [iConvexComb_independentProduct, expectedPayoff] using
      havg (fun a => H.payoff a i) (fun a => w a i) fun a => (abs_sub_le_iff.mp (hd a i)).2

end StrategicGame

universe u

/-- In a two-player game, the expected payoffs average over the actions of the column player, and
then over those of the row player. The action sets can be infinite. -/
theorem TwoPlayerGame.expectedPayoff_eq_iConvexComb {A B : Type u} (G : TwoPlayerGame A B ℝ)
    (μ : G.toStrategicGame.mixedExtension.Profile) (i : TwoPlayer) :
    G.toStrategicGame.expectedPayoff μ i =
      (μ .row : MixedStrategy A).iConvexComb fun a =>
        (μ .col : MixedStrategy B).iConvexComb fun b =>
          G.toStrategicGame.payoff (G.profile a b) i := by
  -- In the game `H`, both players receive the payoff of player `i`.
  let H : StrategicGame TwoPlayer ℝ :=
    { strategy := action A B
      payoff := fun σ _ => G.toStrategicGame.payoff σ i }
  have h₁ := H.expectedPayoff_update μ .row (μ .row)
  rw [show StrategicGame.deviate (G := H.mixedExtension) μ .row (μ .row) = μ from
    Function.update_eq_self _ _] at h₁
  refine h₁.trans (congrArg _ (funext fun a => ?_))
  let ν := StrategicGame.deviate (G := H.mixedExtension) μ .row (.single a)
  have h₂ := H.expectedPayoff_update ν .col (ν .col)
  rw [show StrategicGame.deviate (G := H.mixedExtension) ν .col (ν .col) = ν from
    Function.update_eq_self _ _] at h₂
  refine h₂.trans (congrArg _ (funext fun b => ?_))
  refine Eq.trans ?_ (H.expectedPayoff_single (G.profile a b) .col)
  congr 1
  funext j
  cases j <;> rfl

namespace TwoPlayerGame

open StrategicGame TwoPlayer Finset

section

variable {A B : Type u} [Fintype A] [Fintype B] (G : TwoPlayerGame A B ℝ)

private theorem expectedPayoff_eq_double_sum (μ : G.toStrategicGame.mixedExtension.Profile)
    (i : TwoPlayer) :
    G.toStrategicGame.expectedPayoff μ i =
      ∑ a : A, ∑ b : B, (μ .row).weights a * (μ .col).weights b *
        G.toStrategicGame.payoff (G.profile a b) i := by
  let r : MixedStrategy A := μ .row
  let c : MixedStrategy B := μ .col
  rw [G.expectedPayoff_eq_iConvexComb]
  change (r.iConvexComb fun a => c.iConvexComb fun b =>
    G.toStrategicGame.payoff (G.profile a b) i) = _
  simp only [iConvexComb_eq_univ_sum, mul_sum, mul_assoc]
  rfl

/-- Expected payoff of the row player in a two-player game. -/
theorem expectedPayoff_row (μ : G.toStrategicGame.mixedExtension.Profile) :
    G.toStrategicGame.expectedPayoff μ .row =
      ∑ a : A, ∑ b : B, (μ .row).weights a * (μ .col).weights b * G.payoff₁ a b :=
  G.expectedPayoff_eq_double_sum μ .row

/-- Expected payoff of the column player in a two-player game. -/
theorem expectedPayoff_col (μ : G.toStrategicGame.mixedExtension.Profile) :
    G.toStrategicGame.expectedPayoff μ .col =
      ∑ a : A, ∑ b : B, (μ .row).weights a * (μ .col).weights b * G.payoff₂ a b :=
  G.expectedPayoff_eq_double_sum μ .col

end

variable {A B : Type u} [Finite A] [Finite B] (G : TwoPlayerGame A B ℝ)

/-- Row's expected payoff from playing pure action `a` against mixed beliefs `μ`. -/
theorem expectedPayoff_deviate_row (μ : G.toStrategicGame.mixedExtension.Profile) (a : A) :
    G.toStrategicGame.expectedPayoff (deviate μ .row (.single a)) .row =
      (μ .col : StdSimplex ℝ B).iConvexComb (G.payoff₁ a) := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  classical
  let μcol : StdSimplex ℝ B := μ .col
  rw [G.expectedPayoff_row]
  change _ = μcol.iConvexComb (G.payoff₁ a)
  rw [iConvexComb_eq_univ_sum]
  have hrow (a' : A) :
      (deviate μ .row (.single a) .row).weights a' = if a' = a then 1 else 0 := by
    change (StdSimplex.single (R := ℝ) a).weights a' = _
    by_cases h : a' = a
    · simp [h]
    · simp [h, StdSimplex.weights_single]
  have hcol (b : B) :
      (deviate μ .row (.single a) .col).weights b = μcol.weights b := rfl
  simp_rw [hrow, hcol]
  rw [sum_eq_single a]
  · simp
  · intro a' _ hne
    simp [hne]
  · intro h
    exact absurd (mem_univ a) h

/-- Column's expected payoff from playing pure action `b` against mixed beliefs `μ`. -/
theorem expectedPayoff_deviate_col (μ : G.toStrategicGame.mixedExtension.Profile) (b : B) :
    G.toStrategicGame.expectedPayoff (deviate μ .col (.single b)) .col =
      (μ .row : StdSimplex ℝ A).iConvexComb fun a => G.payoff₂ a b := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype B := Fintype.ofFinite B
  classical
  let μrow : StdSimplex ℝ A := μ .row
  rw [G.expectedPayoff_col]
  change _ = μrow.iConvexComb fun a => G.payoff₂ a b
  rw [iConvexComb_eq_univ_sum]
  have hrow (a : A) :
      (deviate μ .col (.single b) .row).weights a = μrow.weights a := rfl
  have hcol (b' : B) :
      (deviate μ .col (.single b) .col).weights b' = if b' = b then 1 else 0 := by
    change (StdSimplex.single (R := ℝ) b).weights b' = _
    by_cases h : b' = b
    · simp [h]
    · simp [h, StdSimplex.weights_single]
  simp_rw [hrow, hcol]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single b]
  · simp
  · intro b' _ hne
    simp [hne]
  · intro h
    exact absurd (mem_univ b) h

end TwoPlayerGame

end

end GameTheoryLib
