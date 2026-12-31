module

public import GameTheoryLib.NormalForm.ApproximateNash
public import GameTheoryLib.Repeated.NoRegret.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fictitious play and empirical beliefs

Players respond to independent empirical distributions of past actions. The initial
profile is arbitrary. The tie-breaking rule for convergence in strategies is optional.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter Finset Function MathlibExtras NoRegret

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- Beliefs after round `t`: each player's empirical distribution over rounds `0, …, t`.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1. -/
@[expose] noncomputable def beliefs (G : StrategicGame N ℝ) (s : ℕ → G.Profile) (t : ℕ) :
    G.mixedExtension.Profile :=
  fun i => empirical t.succ_pos fun k => .single (s k i)

/-- In a fictitious play, every action after the first round is a best response to the
beliefs formed from all earlier rounds.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, equation (1.3). -/
@[expose] def IsFictitiousPlay (G : StrategicGame N ℝ) (s : ℕ → G.Profile) : Prop :=
  ∀ t i, G.mixedExtension.IsBestResponse (G.beliefs s t) i (.single (s (t + 1) i))

/-- To check a fictitious play, it is enough to compare each new action with the other pure
actions. -/
theorem isFictitiousPlay_iff {s : ℕ → G.Profile} :
    G.IsFictitiousPlay s ↔ ∀ t i, ∀ b : G.strategy i,
      G.expectedPayoff (deviate (G.beliefs s t) i (.single b)) i ≤
        G.expectedPayoff (deviate (G.beliefs s t) i (.single (s (t + 1) i))) i :=
  forall₂_congr fun t i => (G.isBestResponse_mixedExtension_iff _ i _).trans (by simp)

/-- The beliefs after round `t` depend only on the rounds `0, …, t`. -/
theorem beliefs_congr {s s' : ℕ → G.Profile} {t : ℕ} (h : ∀ k ≤ t, s k = s' k) :
    G.beliefs s t = G.beliefs s' t := by
  funext i
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun a => ?_)
  rw [← iConvexComb_weights_single (G.beliefs s t i),
    ← iConvexComb_weights_single (G.beliefs s' t i), beliefs, beliefs, iConvexComb_empirical,
    iConvexComb_empirical]
  refine congrArg (· / _) (sum_congr rfl fun k hk => ?_)
  rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk))]

/-- In a finite game, every first profile starts a fictitious play. -/
theorem exists_isFictitiousPlay [∀ i, Finite (G.strategy i)] (σ : G.Profile) :
    ∃ s, s 0 = σ ∧ G.IsFictitiousPlay s := by
  have hbr (μ : G.mixedExtension.Profile) : ∃ τ : G.Profile, ∀ i, ∀ b : G.strategy i,
      G.expectedPayoff (deviate μ i (.single b)) i ≤
        G.expectedPayoff (deviate μ i (.single (τ i))) i := by
    have h (i : N) : ∃ a : G.strategy i, ∀ b : G.strategy i,
        G.expectedPayoff (deviate μ i (.single b)) i ≤
          G.expectedPayoff (deviate μ i (.single a)) i :=
      have : Nonempty (G.strategy i) := ⟨σ i⟩
      Finite.exists_max fun b => G.expectedPayoff (deviate μ i (.single b)) i
    choose τ hτ using h
    exact ⟨τ, hτ⟩
  choose br hbr using hbr
  -- `F t` is the play up to round `t`, and round `t + 1` answers the beliefs after `F t`.
  let F : ℕ → ℕ → G.Profile :=
    Nat.rec (fun _ => σ) fun t f => update f (t + 1) (br (G.beliefs f t))
  have hF (t k : ℕ) (hk : k ≤ t) : F t k = F k k := by
    induction t with
    | zero => rw [Nat.le_zero.mp hk]
    | succ t ih =>
      rcases hk.eq_or_lt with rfl | hlt
      · rfl
      · exact (update_of_ne hlt.ne _ _).trans (ih (Nat.lt_succ_iff.mp hlt))
  refine ⟨fun t => F t t, rfl, isFictitiousPlay_iff.mpr fun t i b => ?_⟩
  have hs : F (t + 1) (t + 1) = br (G.beliefs (F t) t) := update_self ..
  rw [beliefs_congr fun k hk => (hF t k hk).symm, hs]
  exact hbr _ i b

/-- One more round moves the beliefs a fraction `1 / (t + 2)` toward the new actions. -/
theorem iConvexComb_beliefs_succ (s : ℕ → G.Profile) (t : ℕ) (i : N) (f : G.strategy i → ℝ) :
    (G.beliefs s (t + 1) i).iConvexComb f =
      (1 - 1 / ((t : ℝ) + 2)) * (G.beliefs s t i).iConvexComb f +
        1 / ((t : ℝ) + 2) * f (s (t + 1) i) := by
  simp only [beliefs, iConvexComb_empirical, iConvexComb_single]
  rw [sum_range_succ _ (t + 1)]
  push_cast
  field_simp
  ring

/-- A play converges in beliefs to equilibrium when, for every `ε > 0`, the beliefs are
eventually an `ε`-equilibrium of the mixed extension.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1. The paper uses the distance to the set of equilibria and says
that this is equivalent (p. 261). The equivalence is not proved here. -/
@[expose] def ConvergesInBeliefs (G : StrategicGame N ℝ) (s : ℕ → G.Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop, G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t)

/-- A game has the fictitious play property (FPP) when every fictitious play converges in
beliefs to equilibrium.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1. -/
@[expose] def HasFictitiousPlayProperty (G : StrategicGame N ℝ) : Prop :=
  ∀ s, G.IsFictitiousPlay s → G.ConvergesInBeliefs s

/-- Tie-breaking rule of Monderer & Sela: a player never switches away from their previous
action if it is still a best response to the current beliefs.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Footnote 6. -/
@[expose] def StaysOnBestResponse (G : StrategicGame N ℝ) (s : ℕ → G.Profile) : Prop :=
  ∀ t i, G.mixedExtension.IsBestResponse (G.beliefs s t) i (.single (s t i)) →
    s (t + 1) i = s t i

/-- Fictitious play property in strategies (FPPS): under the tie-breaking rule of Footnote 6,
every fictitious play eventually remains at a single pure Nash equilibrium.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §2, Remark 3 and Footnote 6. -/
@[expose] def HasFPPS (G : StrategicGame N ℝ) : Prop :=
  ∀ s, G.IsFictitiousPlay s → G.StaysOnBestResponse s →
    ∃ σ, G.IsNashEquilibrium σ ∧ ∀ᶠ t in atTop, s t = σ

end

end GameTheoryLib.StrategicGame
