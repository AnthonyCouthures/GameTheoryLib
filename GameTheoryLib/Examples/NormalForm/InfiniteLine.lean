module

public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.NormalForm.Potential.Interaction
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Linarith

/-!
# Players on an infinite line

There is one player for every integer, and each pair of neighbours receives a common payoff that
depends on their two actions. If all players choose the same action, infinitely many pairs can
contribute, so the sum over all pairs does not exist. But each player belongs to two pairs, and the
game has an exact potential.

This potential can be of little use. If each of two neighbours receives one for choosing the same
action, no exact potential is bounded, and so none is continuous.

Ui, *A Shapley Value Representation of Potential Games* (February 1999 version), p. 15, says that
games with countably many players and local interactions are not potential games in the usual sense.
See `plans/Ui00-errata.md`.
-/

namespace GameTheoryLib.Examples.InfiniteLine

public section

variable {A U : Type*} [AddCommGroup U]

/-- Player `i` receives `w` from the pair with the right neighbour `i + 1` and from the pair with
the left neighbour `i - 1`. -/
@[expose]
def game (w : A → A → U) : StrategicGame ℤ U where
  strategy _ := A
  payoff σ i := w (σ i) (σ (i + 1)) + w (σ (i - 1)) (σ i)

/-- The payoff of the set `S` if it is a pair of neighbours, and zero otherwise. -/
@[expose]
def pairTerm (w : A → A → U) (S : Finset ℤ) (σ : ℤ → A) : U :=
  ∑ k ∈ S, if S = {k, k + 1} then w (σ k) (σ (k + 1)) else 0

private theorem pair_inj {j k : ℤ} (h : ({j, j + 1} : Finset ℤ) = {k, k + 1}) : j = k := by
  have h₁ : j ∈ ({k, k + 1} : Finset ℤ) := h ▸ by simp
  have h₂ : k ∈ ({j, j + 1} : Finset ℤ) := h ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
  omega

/-- A pair of neighbours contributes its common payoff. -/
theorem pairTerm_pair (w : A → A → U) (k : ℤ) (σ : ℤ → A) :
    pairTerm w {k, k + 1} σ = w (σ k) (σ (k + 1)) := by
  rw [pairTerm, Finset.sum_eq_single_of_mem k (by simp)]
  · simp
  · exact fun j _ hj => ite_eq_right fun h => hj (pair_inj h).symm

/-- If all players choose an action `a` with `w a a ≠ 0`, infinitely many pairs contribute. -/
theorem infinite_pairTerm_ne_zero {w : A → A → U} {a : A} (ha : w a a ≠ 0) :
    {S | pairTerm w S (fun _ => a) ≠ 0}.Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k : ℤ => ({k, k + 1} : Finset ℤ))
    (fun _ _ => pair_inj) fun k => by simpa [pairTerm_pair] using ha

/-- The game has an exact potential, although there are infinitely many players. -/
theorem isExactPotentialGame (w : A → A → U) : (game w).IsExactPotentialGame := by
  refine StrategicGame.isExactPotentialGame_of_interaction (G := game w) (Φ := pairTerm w)
    (I := fun i => {{i, i + 1}, {i - 1, i - 1 + 1}}) (fun S σ τ h => ?_) (fun i S hi hS => ?_)
    fun σ i => ?_
  · refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · rw [h k (by simp [hk]), h (k + 1) (by simp [hk])]
    · rfl
  · refine funext fun σ => Finset.sum_eq_zero fun k _ => ite_eq_right fun hk => hS ?_
    rw [hk, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [hk]
    · simp [hk]
  · rw [Finset.sum_pair fun h => by have := pair_inj h; omega]
    refine Eq.symm ((congrArg₂ (· + ·) (pairTerm_pair w i σ) (pairTerm_pair w (i - 1) σ)).trans ?_)
    rw [sub_add_cancel]
    rfl

section Agreement

/-- Each pair of neighbours receives one if they choose the same action. -/
noncomputable abbrev agreementGame : StrategicGame ℤ ℝ :=
  game fun a b : Bool => if a = b then 1 else 0

/-- Neighbours differ everywhere, except that the first `n` even players from `0` on have switched
to the action of their neighbours. -/
private def switched (n : ℕ) (k : ℤ) : Bool := decide (k % 2 = 1 ∨ (0 ≤ k ∧ k < 2 * n))

private theorem switched_succ (n : ℕ) :
    Function.update (switched n) (2 * n) true = switched (n + 1) := by
  funext k
  rcases eq_or_ne k (2 * n) with rfl | hk
  · simp [switched]
  · rw [Function.update_of_ne hk, switched, switched, decide_eq_decide]
    push_cast
    omega

private theorem potential_switched {Φ : (ℤ → Bool) → ℝ} (hΦ : agreementGame.IsExactPotential Φ)
    (n : ℕ) : Φ (switched n) = Φ (switched 0) + 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let pay (σ : ℤ → Bool) (i : ℤ) : ℝ :=
      (if σ i = σ (i + 1) then 1 else 0) + if σ (i - 1) = σ i then 1 else 0
    have h : Φ (switched (n + 1)) - Φ (switched n) =
        pay (switched (n + 1)) (2 * n) - pay (switched n) (2 * n) := by
      rw [← switched_succ]
      exact hΦ (switched n) (2 * n) true
    have hodd (m : ℕ) : switched m (2 * n + 1) = true ∧ switched m (2 * n - 1) = true := by
      constructor <;> simp only [switched, decide_eq_true_eq] <;> omega
    have h₀ : switched n (2 * n) = false := by simp [switched]
    have h₁ : switched (n + 1) (2 * n) = true := by
      simp only [switched, decide_eq_true_eq]
      omega
    simp only [pay, h₀, h₁, hodd, ih] at h
    norm_num at h
    push_cast
    linarith

/-- No exact potential of the agreement game is bounded above. -/
theorem not_bddAbove_range {Φ : (ℤ → Bool) → ℝ} (hΦ : agreementGame.IsExactPotential Φ) :
    ¬BddAbove (Set.range Φ) := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (C - Φ (switched 0))
  have h := hC ⟨switched n, rfl⟩
  rw [potential_switched hΦ] at h
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  linarith

/-- No exact potential of the agreement game is continuous for the product topology. -/
theorem not_continuous {Φ : (ℤ → Bool) → ℝ} (hΦ : agreementGame.IsExactPotential Φ) :
    ¬Continuous Φ :=
  fun hc => not_bddAbove_range hΦ (isCompact_range hc).bddAbove

end Agreement

end

end GameTheoryLib.Examples.InfiniteLine
