module

public import GameTheoryLib.NormalForm.MixedStrategy
public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Group.Defs
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Data.Set.Operations

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.Defs
import Mathlib.Tactic.Abel

/-!
# Approximate equilibria and improvement paths

In an `ε`-equilibrium no player gains more than `ε` by moving alone. When an exact
potential is bounded above, moves that each gain more than `ε > 0` must stop, and they
stop at an `ε`-equilibrium. Bounded gains with finitely many players bound the
potential. An ordinal potential does not suffice. Payoff perturbations transfer
approximate equilibria of both pure and mixed games.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U : Type*} [DecidableEq N]

/-- No player can gain more than `ε` by a unilateral deviation.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Definition 2.9. -/
def IsApproxNashEquilibrium [Add U] [LE U] (G : StrategicGame N U) (ε : U)
    (σ : G.Profile) : Prop :=
  ∀ i (a : G.strategy i), G.payoff (deviate σ i a) i ≤ G.payoff σ i + ε

/-- A single player can switch from `σ` to `τ` and gain more than `ε`.

Reference: Monderer & Shapley, *Potential Games* (1996), §4. -/
def ImprovesBy [Add U] [LT U] (G : StrategicGame N U) (ε : U) (σ τ : G.Profile) : Prop :=
  ∃ (i : N) (a : G.strategy i), τ = deviate σ i a ∧ G.payoff σ i + ε < G.payoff τ i

/-- The `ε`-equilibria are precisely the profiles at which no move gains more than `ε`. -/
theorem isApproxNashEquilibrium_iff_no_improvement [Add U] [LinearOrder U]
    {G : StrategicGame N U} {ε : U} {σ : G.Profile} :
    G.IsApproxNashEquilibrium ε σ ↔ ¬ ∃ τ, G.ImprovesBy ε σ τ := by
  constructor
  · rintro h ⟨τ, i, a, rfl, hlt⟩
    exact (h i a).not_gt hlt
  · intro h i a
    exact le_of_not_gt fun hlt => h ⟨deviate σ i a, i, a, rfl, hlt⟩

/-- A pure Nash equilibrium is a `0`-equilibrium. -/
@[simp]
theorem isApproxNashEquilibrium_zero_iff [AddZeroClass U] [LE U] {G : StrategicGame N U}
    {σ : G.Profile} : G.IsApproxNashEquilibrium 0 σ ↔ G.IsNashEquilibrium σ := by
  simp only [IsApproxNashEquilibrium, IsNashEquilibrium, add_zero]

variable [AddCommGroup U] [LinearOrder U] [IsOrderedAddMonoid U] {G : StrategicGame N U}
  {Φ : G.Profile → U} {ε : U}

section Perturbation

variable {σ : G.Profile} {v : G.Profile → N → U}

/-- A player whose payoff changes by at most `δ i` can gain at most twice
that error in addition to the original equilibrium tolerance.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 2.1. -/
theorem IsApproxNashEquilibrium.perturb_player (h : G.IsApproxNashEquilibrium ε σ)
    {δ : N → U} (hd : ∀ p i, |v p i - G.payoff p i| ≤ δ i) (i : N) (a : G.strategy i) :
    v (deviate σ i a) i ≤ v σ i + (2 • δ i + ε) := by
  have h₁ := sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hd (deviate σ i a) i)).1
  have h₂ := sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hd σ i)).2
  refine h₁.trans ((add_le_add_left ((h i a).trans (add_le_add_left h₂ ε)) _).trans_eq ?_)
  rw [two_nsmul]
  abel

/-- A uniform payoff perturbation of size `δ` costs at most `2δ` in tolerance.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 2.1. -/
theorem IsApproxNashEquilibrium.perturb (h : G.IsApproxNashEquilibrium ε σ)
    {δ : U} (hd : ∀ p i, |v p i - G.payoff p i| ≤ δ) :
    (StrategicGame.mk G.strategy v).IsApproxNashEquilibrium (2 • δ + ε) σ :=
  h.perturb_player (δ := fun _ => δ) hd

open MathlibExtras

variable [Fintype N] {H : StrategicGame N ℝ} {w : H.Profile → N → ℝ}
  {μ : H.mixedExtension.Profile} {η : ℝ}

/-- Independent mixing preserves each player's payoff error bound, even for
infinite action sets. -/
theorem abs_expectedPayoff_sub_le {δ : N → ℝ}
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

/-- Player-specific stability against arbitrary mixed deviations.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 2.1 applied to mixed extensions. -/
theorem IsApproxNashEquilibrium.perturb_mixed_player
    (h : H.mixedExtension.IsApproxNashEquilibrium η μ)
    {δ : N → ℝ} (hd : ∀ p i, |w p i - H.payoff p i| ≤ δ i) (i : N)
    (a : MixedStrategy (H.strategy i)) :
    (StrategicGame.mk H.strategy w).expectedPayoff (deviate μ i a) i ≤
      (StrategicGame.mk H.strategy w).expectedPayoff μ i + (2 * δ i + η) := by
  simpa only [two_nsmul, two_mul] using h.perturb_player
    (v := (StrategicGame.mk H.strategy w).expectedPayoff) (abs_expectedPayoff_sub_le hd) i a

/-- The uniform perturbation bound for independent mixed profiles.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 2.1 applied to mixed extensions. -/
theorem IsApproxNashEquilibrium.perturb_mixed
    (h : H.mixedExtension.IsApproxNashEquilibrium η μ)
    {δ : ℝ} (hd : ∀ p i, |w p i - H.payoff p i| ≤ δ) :
    (StrategicGame.mk H.strategy w).mixedExtension.IsApproxNashEquilibrium (2 * δ + η) μ :=
  perturb_mixed_player (H := H) h (δ := fun _ => δ) hd

end Perturbation

/-- After `n` moves that each gain more than `ε`, an exact potential has risen by at
least `n • ε`. -/
theorem IsExactPotential.nsmul_le_sub (hΦ : G.IsExactPotential Φ) {p : ℕ → G.Profile} {n : ℕ}
    (hp : ∀ k < n, G.ImprovesBy ε (p k) (p (k + 1))) : n • ε ≤ Φ (p n) - Φ (p 0) := by
  induction n with
  | zero => rw [zero_nsmul, sub_self]
  | succ n ih =>
    obtain ⟨i, a, hstep, hlt⟩ := hp n n.lt_succ_self
    have h := hΦ (p n) i a
    rw [← hstep] at h
    have hε : ε ≤ Φ (p (n + 1)) - Φ (p n) := by
      rw [h, le_sub_iff_add_le']
      exact hlt.le
    calc (n + 1) • ε = n • ε + ε := succ_nsmul ε n
      _ ≤ (Φ (p n) - Φ (p 0)) + (Φ (p (n + 1)) - Φ (p n)) :=
        add_le_add (ih fun k hk => hp k (hk.trans n.lt_succ_self)) hε
      _ = Φ (p (n + 1)) - Φ (p 0) := by abel

section Archimedean

variable [Archimedean U]

/-- If an exact potential is bounded above, moves that each gain more than a fixed
positive amount must stop.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 4.2, for bounded payoffs. With
finitely many players these bound the potential, see `bddAbove_range`. -/
theorem IsExactPotential.no_infinite_path (hΦ : G.IsExactPotential Φ)
    (hb : BddAbove (Set.range Φ)) (hε : 0 < ε) :
    ¬ ∃ p : ℕ → G.Profile, ∀ n, G.ImprovesBy ε (p n) (p (n + 1)) := by
  rintro ⟨p, hp⟩
  obtain ⟨B, hB⟩ := hb
  obtain ⟨n, hn⟩ := exists_lt_nsmul hε (B - Φ (p 0))
  exact (hn.trans_le (hΦ.nsmul_le_sub fun k _ => hp k)).not_ge
    (sub_le_sub_right (hB ⟨p n, rfl⟩) _)

/-- If an exact potential is bounded above, there is an `ε`-equilibrium for every
positive `ε`.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 4.1, for bounded payoffs. With
finitely many players these bound the potential, see `bddAbove_range`. -/
theorem IsExactPotential.exists_isApproxNashEquilibrium [Nonempty G.Profile]
    (hΦ : G.IsExactPotential Φ) (hb : BddAbove (Set.range Φ)) (hε : 0 < ε) :
    ∃ σ, G.IsApproxNashEquilibrium ε σ := by
  simp only [isApproxNashEquilibrium_iff_no_improvement]
  by_contra! h
  choose f hf using h
  exact hΦ.no_infinite_path hb hε
    ⟨fun n => f^[n] (Classical.arbitrary _), fun n => by
      change G.ImprovesBy ε (f^[n] _) (f^[n + 1] _)
      rw [Function.iterate_succ_apply']
      exact hf _⟩

end Archimedean

/-- With finitely many players and unilateral gains of at most `C`, every exact
potential is bounded above. Bounded payoffs give such a `C`. -/
theorem IsExactPotential.bddAbove_range [Finite N] (hΦ : G.IsExactPotential Φ) {C : U}
    (hC : ∀ σ i (a : G.strategy i), G.payoff (deviate σ i a) i ≤ G.payoff σ i + C) :
    BddAbove (Set.range Φ) := by
  cases nonempty_fintype N
  rcases isEmpty_or_nonempty G.Profile with h | ⟨⟨σ⟩⟩
  · rw [Set.range_eq_empty]
    exact bddAbove_empty
  refine ⟨Φ σ + Fintype.card N • C, ?_⟩
  rintro _ ⟨τ, rfl⟩
  have hsub (s : Finset N) : Φ (s.piecewise τ σ) ≤ Φ σ + s.card • C := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty, Finset.card_empty, zero_nsmul, add_zero]
    | insert j s hj ih =>
      rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hj, succ_nsmul, ← add_assoc]
      have h := hΦ (s.piecewise τ σ) j (τ j)
      have hstep : Φ (Function.update (s.piecewise τ σ) j (τ j)) ≤ Φ (s.piecewise τ σ) + C := by
        rw [← sub_le_iff_le_add', h, sub_le_iff_le_add']
        exact hC _ j _
      exact hstep.trans (add_le_add_left ih C)
  simpa only [Finset.piecewise_univ, Finset.card_univ] using hsub Finset.univ

end

end GameTheoryLib.StrategicGame
