module

public import GameTheoryLib.NormalForm.Potential.BestResponse
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Basic.Finite.Prod

/-!
# A pseudo-potential does not stop best-response play

A row player with two actions meets a column player with three. The game has a
pseudo-potential, yet one player has two best responses in some situations, and
best-response play can go around a cycle of four profiles forever. On that cycle,
counting the profiles that lead to a given one does not give a pseudo-potential.
-/

namespace GameTheoryLib.Examples.PseudoPotentialCycle

@[expose] public section

/-- The row player's payoff table. -/
def rowPayoff : Fin 2 → Fin 3 → ℕ := ![![0, 0, 1], ![1, 0, 0]]

/-- The column player's payoff table. -/
def columnPayoff : Fin 2 → Fin 3 → ℕ := ![![1, 0, 0], ![0, 1, 1]]

/-- The table of the pseudo-potential. -/
def potential : Fin 2 → Fin 3 → ℕ := ![![2, 0, 1], ![3, 4, 0]]

/-- The player `false` picks a row and the player `true` picks a column. -/
def game : StrategicGame Bool ℕ where
  strategy
    | false => Fin 2
    | true => Fin 3
  payoff σ
    | false => rowPayoff (σ false) (σ true)
    | true => columnPayoff (σ false) (σ true)

/-- The profile with row `x` and column `y`. -/
def pair (x : Fin 2) (y : Fin 3) : game.Profile
  | false => x
  | true => y

instance : Finite game.Profile :=
  .of_injective (β := Fin 2 × Fin 3) (fun σ => (σ false, σ true)) fun σ τ h => by
    funext i
    cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h

/-- Every maximizer of the potential against the other player's action is a best
response. -/
theorem isPseudoPotential :
    game.IsPseudoPotential fun σ => potential (σ false) (σ true) := by
  intro σ i a
  cases i
  · exact (by decide : ∀ (y : Fin 3) (a : Fin 2), (∀ b, potential b y ≤ potential a y) →
      ∀ b, rowPayoff b y ≤ rowPayoff a y) (σ true) a
  · exact (by decide : ∀ (x : Fin 2) (a : Fin 3), (∀ b, potential x b ≤ potential x a) →
      ∀ b, columnPayoff x b ≤ columnPayoff x a) (σ false) a

private theorem step_row {x a : Fin 2} {y : Fin 3} (h : ∀ b, rowPayoff b y ≤ rowPayoff a y)
    (hn : ¬ ∀ b, rowPayoff b y ≤ rowPayoff x y) : game.BestResponds (pair x y) (pair a y) :=
  ⟨false, a, by funext i; cases i <;> rfl, h, hn⟩

private theorem step_column {x : Fin 2} {y a : Fin 3}
    (h : ∀ b, columnPayoff x b ≤ columnPayoff x a)
    (hn : ¬ ∀ b, columnPayoff x b ≤ columnPayoff x y) :
    game.BestResponds (pair x y) (pair x a) :=
  ⟨true, a, by funext i; cases i <;> rfl, h, hn⟩

/-- Four strict best responses in a row lead back to the start.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.8, which claims
that best-response play stops in every finite game with a pseudo-potential. -/
theorem best_response_cycle :
    game.BestResponds (pair 0 0) (pair 1 0) ∧ game.BestResponds (pair 1 0) (pair 1 2) ∧
      game.BestResponds (pair 1 2) (pair 0 2) ∧ game.BestResponds (pair 0 2) (pair 0 0) :=
  ⟨step_row (by decide) (by decide), step_column (by decide) (by decide),
    step_row (by decide) (by decide), step_column (by decide) (by decide)⟩

/-- Best-response play can go on forever. -/
theorem exists_infinite_best_response_path :
    ∃ p : ℕ → game.Profile, ∀ n, game.BestResponds (p n) (p (n + 1)) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := best_response_cycle
  let p (n : ℕ) : game.Profile :=
    match n % 4 with
    | 0 => pair 0 0
    | 1 => pair 1 0
    | 2 => pair 1 2
    | _ => pair 0 2
  refine ⟨p, fun n => ?_⟩
  rcases (by omega : n % 4 = 0 ∧ (n + 1) % 4 = 1 ∨ n % 4 = 1 ∧ (n + 1) % 4 = 2 ∨
      n % 4 = 2 ∧ (n + 1) % 4 = 3 ∨ n % 4 = 3 ∧ (n + 1) % 4 = 0) with h | h | h | h <;>
    simp only [p, h.1, h.2] <;> assumption

/-- The game has no best-response potential, because best-response play would stop. -/
theorem not_isBestResponsePotential {V : Type*} [LinearOrder V] (Φ : game.Profile → V) :
    ¬ game.IsBestResponsePotential Φ :=
  fun h => h.no_infinite_best_response_path exists_infinite_best_response_path

/-- Counting the profiles from which best-response play arrives does not give a
pseudo-potential here. Column `2` maximizes the count in row `0`, and is not a best
response.

Reference: Lã, Chew & Soong, *Potential Game Theory* (2016), Theorem 2.13, which claims
the opposite for every finite game with a pseudo-potential. -/
theorem not_isPseudoPotential_ncard :
    ¬ game.IsPseudoPotential fun σ =>
      {ρ | Relation.ReflTransGen game.BestResponds ρ σ}.ncard := by
  intro h
  obtain ⟨h₁, h₂, h₃, _⟩ := best_response_cycle
  have h₀ : Relation.ReflTransGen game.BestResponds (pair 0 0) (pair 0 2) :=
    ((Relation.ReflTransGen.single h₁).tail h₂).tail h₃
  have hreach (b : Fin 3) : Relation.ReflTransGen game.BestResponds (pair 0 b) (pair 0 2) := by
    match b with
    | 0 => exact h₀
    | 1 => exact .head (step_column (by decide) (by decide)) h₀
    | 2 => exact .refl
  have hpair (b : Fin 3) : StrategicGame.deviate (pair 0 2) true b = pair 0 b := by
    funext i; cases i <;> rfl
  let rank (σ : game.Profile) := {ρ | Relation.ReflTransGen game.BestResponds ρ σ}.ncard
  have hrank (b : Fin 3) : rank (pair 0 b) ≤ rank (pair 0 2) :=
    Set.ncard_le_ncard fun ρ hρ => Relation.ReflTransGen.trans hρ (hreach b)
  have hmax := h (pair 0 2) true (2 : Fin 3) fun b =>
    (congrArg rank (hpair b)).trans_le ((hrank b).trans_eq (congrArg rank (hpair 2)).symm)
  exact absurd (hmax (0 : Fin 3)) (by decide : ¬ columnPayoff 0 0 ≤ columnPayoff 0 2)

end

end GameTheoryLib.Examples.PseudoPotentialCycle
