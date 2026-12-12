module

public import Lean4Games.StrategicGame
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic

/-!
# A unique survivor of strict dominance elimination

Each round tests strict dominance against the same set of remaining profiles.
The key step is local. A payoff maximizer against a surviving profile survives
one more round. Neither this step nor uniqueness requires enumeration.
-/

@[expose] public section

namespace Lean4Games

open StrategicGame

variable {N U : Type*} [DecidableEq N] {G : StrategicGame N U} {σ : G.Profile}

section Preorder

variable [Preorder U]

namespace StrategicGame

/-- In the restriction `available`, one available pure action must beat `a`
against every profile of available actions. -/
def StrictlyDominated (G : StrategicGame N U) (available : ∀ i, G.strategy i → Prop)
    (i : N) (a : G.strategy i) : Prop :=
  ∃ b, available i b ∧ ∀ σ : G.Profile, (∀ j, available j (σ j)) →
    G.payoff (deviate σ i a) i < G.payoff (deviate σ i b) i

/-- All actions start available. Each player removes strictly dominated
actions simultaneously, using the previous round for both comparisons. -/
def Survives (G : StrategicGame N U) : ℕ → ∀ i, G.strategy i → Prop
  | 0 => fun _ _ => True
  | n + 1 => fun i a =>
    G.Survives n i a ∧ ¬ G.StrictlyDominated (G.Survives n) i a

/-- A discarded action never returns. -/
theorem Survives.mono {i : N} {a : G.strategy i} {m n : ℕ}
    (ha : G.Survives n i a) (hmn : m ≤ n) : G.Survives m i a := by
  induction hmn with
  | refl => exact ha
  | step _ ih => exact ih ha.1

/-- Exactly one profile survives every finite round of elimination. -/
def IsDominanceSolvable (G : StrategicGame N U) : Prop :=
  ∃! σ : G.Profile, ∀ i n, G.Survives n i (σ i)

end StrategicGame

/-- A best reply to a profile surviving round `n` survives round `n + 1`.
The comparison is over the player's original set of strategies. -/
theorem bestReply_survives_succ {n : ℕ} (hσ : ∀ j, G.Survives n j (σ j))
    {i : N} {a : G.strategy i}
    (ha : ∀ b, G.payoff (deviate σ i b) i ≤ G.payoff (deviate σ i a) i) :
    G.Survives (n + 1) i a := by
  suffices ∀ m ≤ n + 1, G.Survives m i a from this _ le_rfl
  intro m
  induction m with
  | zero =>
    intro _
    trivial
  | succ m ih =>
    intro hm
    refine ⟨ih (Nat.le_of_succ_le hm), ?_⟩
    rintro ⟨b, _, hdom⟩
    have hprev := fun j => (hσ j).mono (Nat.le_of_succ_le_succ hm)
    exact (not_lt_of_ge (ha b)) (hdom σ hprev)

/-- At an equilibrium each player is already playing a best reply, so
the profile supplies its own witness for the next round. -/
theorem IsNashEquilibrium.survives (h : IsNashEquilibrium G σ) (n : ℕ) (i : N) :
    G.Survives n i (σ i) := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih =>
    apply bestReply_survives_succ ih
    intro b
    simpa only [deviate, Function.update_eq_self] using h i b

/-- Any two pure Nash equilibria agree when only one profile survives. -/
theorem nash_eq_of_dominanceSolvable (hG : G.IsDominanceSolvable)
    {τ : G.Profile} (hσ : IsNashEquilibrium G σ) (hτ : IsNashEquilibrium G τ) :
    σ = τ := by
  obtain ⟨ρ, _, huniq⟩ := hG
  exact (huniq σ (fun i n => hσ.survives n i)).trans
    (huniq τ (fun i n => hτ.survives n i)).symm

/-- Changing one coordinate to a best reply preserves survival through all rounds. -/
theorem deviate_bestReply_survives (hσ : ∀ j n, G.Survives n j (σ j))
    {i : N} {a : G.strategy i}
    (ha : ∀ b, G.payoff (deviate σ i b) i ≤ G.payoff (deviate σ i a) i) :
    ∀ j n, G.Survives n j (deviate σ i a j) := by
  intro j n
  by_cases h : j = i
  · subst j
    rw [deviate, Function.update_self]
    exact (bestReply_survives_succ (fun k => hσ k n) ha).1
  · rw [deviate, Function.update_of_ne h]
    exact hσ j n

end Preorder

/-- Existence of best replies suffices. At the surviving profile, updating a
coordinate to any best reply gives another survivor, hence the same profile. -/
theorem existsUnique_nash_of_bestReplies [Preorder U] (hG : G.IsDominanceSolvable)
    (hbest : ∀ (σ : G.Profile) (i : N), ∃ a : G.strategy i,
      ∀ b, G.payoff (deviate σ i b) i ≤ G.payoff (deviate σ i a) i) :
    ∃! σ : G.Profile, IsNashEquilibrium G σ := by
  obtain ⟨σ, hσ, huniq⟩ := hG
  refine ⟨σ, ?_, fun τ hτ => huniq τ (fun i n => hτ.survives n i)⟩
  intro i
  obtain ⟨a, ha⟩ := hbest σ i
  have heq := huniq (deviate σ i a) (deviate_bestReply_survives hσ ha)
  intro b
  exact le_of_le_of_eq (ha b) (congrArg (fun τ => G.payoff τ i) heq)

/-- With finite action sets and linearly ordered payoffs, a unique surviving
profile is the unique pure Nash equilibrium. The player set may be infinite. -/
theorem existsUnique_nash_of_dominanceSolvable [LinearOrder U] [∀ i, Fintype (G.strategy i)]
    (hG : G.IsDominanceSolvable) : ∃! σ : G.Profile, IsNashEquilibrium G σ := by
  apply existsUnique_nash_of_bestReplies hG
  intro σ i
  obtain ⟨a, _, hmax⟩ := Finset.univ.exists_max_image
    (fun b => G.payoff (deviate σ i b) i) ⟨σ i, Finset.mem_univ _⟩
  exact ⟨a, fun b => hmax b (Finset.mem_univ b)⟩

end Lean4Games
