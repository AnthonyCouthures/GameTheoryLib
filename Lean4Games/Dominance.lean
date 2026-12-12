import EconCSLib.GameTheory.StrategicGame.IESDS
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# A unique survivor of strict dominance elimination

We use EconCSLib's simultaneous rounds of elimination by pure strategies.
The key step is local. A payoff maximizer against a surviving profile survives
one more round. Neither this step nor uniqueness requires enumeration.
-/

open StrategicGame

namespace Lean4Games

variable {N U : Type*} [DecidableEq N] {G : StrategicGame N U} {σ : G.Profile}

section Preorder

variable [Preorder U]

/-- Any two pure Nash equilibria agree when only one profile survives. -/
theorem nash_eq_of_dominanceSolvable (hG : G.IsDominanceSolvable)
    {τ : G.Profile} (hσ : IsNashEquilibrium G σ) (hτ : IsNashEquilibrium G τ) :
    σ = τ := by
  obtain ⟨ρ, _, huniq⟩ := hG
  exact (huniq σ (fun i n => hσ.survives n i)).trans
    (huniq τ (fun i n => hτ.survives n i)).symm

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

/-- Changing one coordinate to a best reply preserves survival through all rounds. -/
theorem deviate_bestReply_survives (hσ : ∀ j n, G.Survives n j (σ j))
    {i : N} {a : G.strategy i}
    (ha : ∀ b, G.payoff (deviate σ i b) i ≤ G.payoff (deviate σ i a) i) :
    ∀ j n, G.Survives n j (deviate σ i a j) := by
  intro j n
  by_cases h : j = i
  · subst j
    rw [Profile.deviate_same]
    exact (bestReply_survives_succ (fun k => hσ k n) ha).prev
  · rw [Profile.deviate_of_ne σ i a h]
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
