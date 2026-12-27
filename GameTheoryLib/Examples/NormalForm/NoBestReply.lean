module

public import GameTheoryLib.NormalForm.Potential.BestResponse

import Mathlib.Logic.Encodable.Basic

/-!
# A game without best-response cycles and without a best-response potential

One player chooses a natural number, and the other says yes or no. Against "no", a larger number is
always better, so the first player has no best response. Everywhere else, moves to best responses
lead to the profile with the number zero and the answer "no", and they never return.

A best-response potential would have to increase along these moves. Then zero would maximize it
against "no", and zero would be a best response. So the game has no best-response potential.

This is a counterexample to Theorems 3.1 and 3.2 of Voorneveld (2000), which say that a game with
countably many profiles has a best-response potential if and only if it has no best-response cycle.
The theorems need the assumption that best responses exist.
-/

namespace GameTheoryLib.Examples.NoBestReply

@[expose] public section

open StrategicGame

/-- Payoff of the player who chooses the number `n`. The answer "yes" is `true`. -/
def numberPayoff : ℕ → Bool → ℕ
  | n, false => n
  | 0, true => 1
  | _ + 1, true => 0

/-- Payoff of the player who answers. They prefer "no" to zero and "yes" to all other numbers. -/
def answerPayoff : ℕ → Bool → ℕ
  | 0, false => 1
  | 0, true => 0
  | _ + 1, false => 0
  | _ + 1, true => 1

/-- The player `false` chooses a number and the player `true` answers. -/
def game : StrategicGame Bool ℕ where
  strategy
    | false => ℕ
    | true => Bool
  payoff σ
    | false => numberPayoff (σ false) (σ true)
    | true => answerPayoff (σ false) (σ true)

/-- The profile with the number `n` and the answer `y`. -/
def pair (n : ℕ) (y : Bool) : game.Profile
  | false => n
  | true => y

private theorem eq_pair (σ : game.Profile) : σ = pair (σ false) (σ true) := by
  funext i
  cases i <;> rfl

private theorem deviate_false (n m : ℕ) (y : Bool) :
    deviate (pair n y) false m = pair m y := by
  funext i
  cases i <;> rfl

private theorem deviate_true (n : ℕ) (y z : Bool) :
    deviate (pair n y) true z = pair n z := by
  funext i
  cases i <;> rfl

/-- The game has countably many profiles. -/
theorem countable_profile : Countable game.Profile :=
  (Function.LeftInverse.injective (g := fun p : ℕ × Bool => pair p.1 p.2)
    (f := fun σ => (σ false, σ true)) fun σ => (eq_pair σ).symm).countable

/-- Against "no", the first player has no best response. -/
theorem not_isBestResponse_no (n m : ℕ) : ¬ game.IsBestResponse (pair n false) false m := by
  intro h
  have h' := h (m + 1 : ℕ)
  rw [deviate_false, deviate_false] at h'
  exact absurd h' (Nat.not_succ_le_self m)

/-- Against "yes", zero is the only best response. -/
theorem isBestResponse_yes_iff (n m : ℕ) :
    game.IsBestResponse (pair n true) false m ↔ m = 0 := by
  constructor
  · intro h
    have h' := h (0 : ℕ)
    rw [deviate_false, deviate_false] at h'
    cases m with
    | zero => rfl
    | succ m => exact absurd h' (Nat.not_succ_le_zero 0)
  · rintro rfl (b : ℕ)
    rw [deviate_false, deviate_false]
    cases b with
    | zero => exact le_rfl
    | succ b => exact Nat.zero_le 1

/-- The only best answer is "no" to zero and "yes" to all other numbers. -/
theorem isBestResponse_answer_iff (n : ℕ) (y z : Bool) :
    game.IsBestResponse (pair n y) true z ↔ z = decide (n ≠ 0) := by
  constructor
  · intro h
    have h' := h (!z)
    rw [deviate_true, deviate_true] at h'
    cases n <;> cases z <;> first | rfl | exact absurd h' (Nat.not_succ_le_zero 0)
  · rintro rfl (b : Bool)
    rw [deviate_true, deviate_true]
    cases n <;> cases b <;> first | exact le_rfl | exact Nat.zero_le 1

/-- A number that increases along moves to best responses. -/
private def rankOf : ℕ → Bool → ℕ
  | 0, false => 3
  | 0, true => 2
  | _ + 1, true => 1
  | _ + 1, false => 0

private def rank (σ : game.Profile) : ℕ := rankOf (σ false) (σ true)

private theorem rank_pair (n : ℕ) (y : Bool) : rank (pair n y) = rankOf n y := rfl

private theorem rank_le {σ : game.Profile} {i : Bool} {a : game.strategy i}
    (h : game.IsBestResponse σ i a) :
    rank σ ≤ rank (deviate σ i a) ∧ (rank (deviate σ i a) ≤ rank σ → σ i = a) := by
  obtain ⟨n, y, rfl⟩ : ∃ n y, σ = pair n y := ⟨_, _, eq_pair σ⟩
  cases i with
  | false =>
    cases y with
    | false => exact absurd h (not_isBestResponse_no n a)
    | true =>
      obtain rfl := (isBestResponse_yes_iff n a).mp h
      rw [deviate_false, rank_pair, rank_pair]
      cases n with
      | zero => exact ⟨le_rfl, fun _ => rfl⟩
      | succ n => exact ⟨by simp [rankOf], fun h => absurd h (by simp [rankOf])⟩
  | true =>
    obtain rfl := (isBestResponse_answer_iff n y a).mp h
    rw [deviate_true, rank_pair, rank_pair]
    cases n <;> cases y <;>
      first
      | exact ⟨le_rfl, fun _ => rfl⟩
      | exact ⟨by simp [rankOf], fun h => absurd h (by simp [rankOf])⟩

/-- There is no best-response cycle. A cycle would consist of moves to best responses, and at least
one of them would increase the payoff of the player who moves. -/
theorem no_best_response_cycle {σ τ : game.Profile} (h : game.BestResponds σ τ) :
    ¬ Relation.ReflTransGen
      (fun ρ ρ' => ∃ i a, ρ' = deviate ρ i a ∧ game.IsBestResponse ρ i a) τ σ := by
  obtain ⟨i, a, rfl, ha, hn⟩ := h
  intro hp
  have hle : rank (deviate σ i a) ≤ rank σ := by
    clear ha hn
    generalize deviate σ i a = τ at hp
    induction hp with
    | refl => exact le_rfl
    | tail _ h ih =>
      obtain ⟨j, b, rfl, hb⟩ := h
      exact ih.trans (rank_le hb).1
  exact hn (((rank_le ha).2 hle).symm ▸ ha)

/-- The game has no best-response potential, with values in any preorder. -/
theorem not_isBestResponsePotential {V : Type*} [Preorder V] (Φ : game.Profile → V) :
    ¬ game.IsBestResponsePotential Φ := by
  intro hΦ
  refine not_isBestResponse_no 0 0 ((hΦ (pair 0 false) false (0 : ℕ)).mpr fun (n : ℕ) => ?_)
  rw [deviate_false, deviate_false]
  have h₃ := (hΦ (pair 0 true) true false).mp
    ((isBestResponse_answer_iff 0 true false).mpr rfl) true
  rw [deviate_true, deviate_true] at h₃
  cases n with
  | zero => exact le_rfl
  | succ n =>
    have h₁ := (hΦ (pair (n + 1) false) true true).mp
      ((isBestResponse_answer_iff (n + 1) false true).mpr rfl) false
    have h₂ := (hΦ (pair (n + 1) true) false (0 : ℕ)).mp
      ((isBestResponse_yes_iff (n + 1) 0).mpr rfl) (n + 1 : ℕ)
    rw [deviate_true, deviate_true] at h₁
    rw [deviate_false, deviate_false] at h₂
    exact (h₁.trans h₂).trans h₃

end

end GameTheoryLib.Examples.NoBestReply
