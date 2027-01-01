module

public import GameTheoryLib.ExtensiveForm.BoardGame.Defs
public import Mathlib.Data.Set.Lattice.Order
public import Mathlib.Order.WellFounded

import Mathlib.SetTheory.Ordinal.FixedPointApproximants
import Mathlib.Tactic.Common

/-!
# Zermelo's theorem on board games

In every board game, either White can force a win, or Black can force a win, or both can force at
least a draw. Positions can repeat, and there can be infinitely many of them. Positional strategies
are enough, and one strategy for each side works from all positions at once.

The proof computes the winning positions backwards from the end. A position is won in fewer steps
than some ordinal if the side to move can reach a position that is won earlier, or cannot avoid one.
Following this rank, a win arrives after finitely many moves. From every other position, the
opponent can stay outside of the set of winning positions.
-/

namespace GameTheoryLib.BoardGame

public section

open OrdinalApprox

universe u

variable {P : Type u} (G : BoardGame P)

/-- The positions from which `i` wins at once, or reaches a position in `S` with the next move. -/
@[expose] def winningStep (i : Side) (S : Set P) : Set P :=
  {p | (G.IsOver p ∧ G.winner p = some i) ∨
    (¬ G.IsOver p ∧ G.turn p = i ∧ ∃ q ∈ S, G.move p q) ∨
    (¬ G.IsOver p ∧ G.turn p ≠ i ∧ ∀ q, G.move p q → q ∈ S)}

private theorem winningStep_mono (i : Side) : Monotone (G.winningStep i) := by
  rintro S T h p (hp | ⟨h₀, hi, q, hq, hm⟩ | ⟨h₀, hi, hp⟩)
  · exact .inl hp
  · exact .inr (.inl ⟨h₀, hi, q, h hq, hm⟩)
  · exact .inr (.inr ⟨h₀, hi, fun q hq => h (hp q hq)⟩)

/-- The winning positions of `i`: the least set that contains every position from which `i` wins at
once or reaches the set with the next move. -/
@[expose] def winningSet (i : Side) : Set P := ⋂₀ {S | G.winningStep i S ⊆ S}

private def winningStepHom (i : Side) : Set P →o Set P := ⟨G.winningStep i, G.winningStep_mono i⟩

private theorem winningSet_eq (i : Side) : G.winningSet i = (G.winningStepHom i).lfp := rfl

/-- The winning positions are a fixed point of the backward step. -/
theorem winningStep_winningSet (i : Side) : G.winningStep i (G.winningSet i) = G.winningSet i :=
  (G.winningStepHom i).map_lfp

/-- The positions that are won before the ordinal `a`. -/
private noncomputable def wonBefore (i : Side) (a : Ordinal.{u}) : Set P :=
  lfpApprox (G.winningStepHom i) ⊥ a

private theorem mem_wonBefore {i : Side} {a : Ordinal.{u}} {p : P} :
    p ∈ G.wonBefore i a ↔ ∃ b < a, p ∈ G.winningStep i (G.wonBefore i b) := by
  have h : G.wonBefore i a = ⊥ ⊔ ⨆ b < a, G.winningStep i (G.wonBefore i b) := lfpApprox.eq_def ..
  rw [h]
  simp

private theorem exists_rank {i : Side} {p : P} (hp : p ∈ G.winningSet i) :
    ∃ a, p ∈ G.winningStep i (G.wonBefore i a) := by
  rw [winningSet_eq, ← lfpApprox_ord_eq_lfp] at hp
  obtain ⟨b, -, hb⟩ := G.mem_wonBefore.mp (show p ∈ G.wonBefore i _ from hp)
  exact ⟨b, hb⟩

/-- One positional strategy wins from all winning positions. -/
theorem exists_positional_wins (i : Side) :
    ∃ (σ : P → P) (hσ : ∀ p, G.turn p = i → ¬ G.IsOver p → G.move p (σ p)),
      ∀ p ∈ G.winningSet i, (G.positional σ hσ).Wins p := by
  classical
  have hsub (a : Ordinal.{u}) : G.wonBefore i a ⊆ G.winningSet i :=
    lfpApprox_le_of_mem_fixedPoints _ (G.winningStepHom i).map_lfp bot_le a
  let rank (p : P) : Ordinal.{u} := sInf {a | p ∈ G.winningStep i (G.wonBefore i a)}
  have hrank {p : P} (hp : p ∈ G.winningSet i) : p ∈ G.winningStep i (G.wonBefore i (rank p)) :=
    csInf_mem (s := {a | p ∈ G.winningStep i (G.wonBefore i a)}) (G.exists_rank hp)
  have hlt {p q : P} (hq : q ∈ G.wonBefore i (rank p)) : rank q < rank p := by
    obtain ⟨b, hb, hqb⟩ := G.mem_wonBefore.mp hq
    exact (csInf_le' (s := {a | q ∈ G.winningStep i (G.wonBefore i a)}) hqb).trans_lt hb
  -- Move to a position of smaller rank if there is one, and anywhere otherwise.
  have hex (p : P) : ∃ q, (¬ G.IsOver p → G.move p q) ∧
      (p ∈ G.winningSet i → G.turn p = i → ¬ G.IsOver p → q ∈ G.wonBefore i (rank p)) := by
    by_cases h₀ : G.IsOver p
    · exact ⟨p, fun h => (h h₀).elim, fun _ _ h => (h h₀).elim⟩
    by_cases h : p ∈ G.winningSet i ∧ G.turn p = i
    · rcases hrank h.1 with h' | ⟨-, -, q, hq, hm⟩ | h'
      · exact (h₀ h'.1).elim
      · exact ⟨q, fun _ => hm, fun _ _ _ => hq⟩
      · exact (h'.2.1 h.2).elim
    · obtain ⟨q, hq⟩ := not_forall_not.mp h₀
      exact ⟨q, fun _ => hq, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose σ hσ hσ' using hex
  refine ⟨σ, fun p _ => hσ p, fun p hp x hx h₀ hf => ?_⟩
  suffices H : ∀ (a : Ordinal.{u}) (n : ℕ), x n ∈ G.winningSet i → rank (x n) = a →
      G.IsWonBy i x from H _ 0 (h₀ ▸ hp) rfl
  intro a
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro n hn ha
    by_cases hover : G.IsOver (x n)
    · rcases hrank hn with h | h | h
      · exact ⟨n, h⟩
      · exact (h.1 hover).elim
      · exact (h.1 hover).elim
    have hnext : x (n + 1) ∈ G.wonBefore i (rank (x n)) := by
      by_cases hi : G.turn (x n) = i
      · rw [hf n hi hover]
        exact hσ' (x n) hn hi hover
      · rcases hrank hn with h | h | h
        · exact (hover h.1).elim
        · exact (hi h.2.1).elim
        · exact h.2.2 _ ((hx n).resolve_right fun h => hover h.1)
    exact ih _ (ha ▸ hlt hnext) (n + 1) (hsub _ hnext) rfl

/-- One positional strategy of `i` never loses from all positions outside the winning set of the
opponent. -/
theorem exists_positional_neverLoses (i : Side) :
    ∃ (σ : P → P) (hσ : ∀ p, G.turn p = i → ¬ G.IsOver p → G.move p (σ p)),
      ∀ p ∉ G.winningSet i.other, (G.positional σ hσ).NeverLoses p := by
  classical
  have hex (p : P) : ∃ q, (¬ G.IsOver p → G.move p q) ∧
      (p ∉ G.winningSet i.other → G.turn p = i → ¬ G.IsOver p →
        q ∉ G.winningSet i.other) := by
    by_cases h₀ : G.IsOver p
    · exact ⟨p, fun h => (h h₀).elim, fun _ _ h => (h h₀).elim⟩
    by_cases h : p ∉ G.winningSet i.other ∧ G.turn p = i
    · have h' : ¬ ∀ q, G.move p q → q ∈ G.winningSet i.other := fun h' => h.1 <| by
        rw [← winningStep_winningSet]
        exact .inr (.inr ⟨h₀, h.2 ▸ (Side.other_ne _).symm, h'⟩)
      push Not at h'
      obtain ⟨q, hm, hq⟩ := h'
      exact ⟨q, fun _ => hm, fun _ _ _ => hq⟩
    · obtain ⟨q, hq⟩ := not_forall_not.mp h₀
      exact ⟨q, fun _ => hq, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩
  choose σ hσ hσ' using hex
  refine ⟨σ, fun p _ => hσ p, fun p hp x hx h₀ hf => ?_⟩
  have hout (n : ℕ) : x n ∉ G.winningSet i.other := by
    induction n with
    | zero => exact h₀ ▸ hp
    | succ n ih =>
      by_cases hover : G.IsOver (x n)
      · rwa [((hx n).resolve_left (hover _)).2]
      by_cases hi : G.turn (x n) = i
      · rw [hf n hi hover]
        exact hσ' (x n) ih hi hover
      · intro hq
        refine ih ?_
        rw [← winningStep_winningSet]
        exact .inr (.inl ⟨hover, Side.ne_iff.mp hi, _, hq,
          (hx n).resolve_right fun h => hover h.1⟩)
  rintro ⟨n, hover, hw⟩
  refine hout n ?_
  rw [← winningStep_winningSet]
  exact .inl ⟨hover, hw⟩

/-- A side can force a win exactly from its winning positions. -/
theorem canWin_iff_mem_winningSet {i : Side} {p : P} : G.CanWin i p ↔ p ∈ G.winningSet i := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hp
    obtain ⟨σ, hσ, hw⟩ := G.exists_positional_neverLoses i.other
    exact h.not_canAvoidLoss_other ⟨_, hw p (by rwa [Side.other_other])⟩
  · obtain ⟨σ, hσ, hw⟩ := G.exists_positional_wins i
    exact ⟨_, hw p h⟩

/-- Exactly one of two things holds: one side can force a win, or the other can force at least a
draw. -/
theorem not_canWin_iff {i : Side} {p : P} : ¬ G.CanWin i p ↔ G.CanAvoidLoss i.other p := by
  refine ⟨fun h => ?_, fun h hw => hw.not_canAvoidLoss_other h⟩
  rw [canWin_iff_mem_winningSet] at h
  obtain ⟨σ, hσ, hw⟩ := G.exists_positional_neverLoses i.other
  exact ⟨_, hw p (by rwa [Side.other_other])⟩

/-- **Zermelo's theorem.** From every position of a board game, White can force a win, or Black can
force a win, or both can force at least a draw. Only one of the three holds, see
`CanWin.not_canAvoidLoss_other`. Positions can repeat, and infinite plays count as draws.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed., 2020), Theorem 1.4 for chess with a
move bound and Exercise 1.3 for infinite plays counted as draws. See Amir & Evstigneev, *On
Zermelo's theorem* (2016), arXiv:1610.07160, Theorem 1 for chess and Theorem 2 for finite-stage
games with alternating moves. The historical source is Zermelo (1913). -/
theorem canWin_or_canWin_or_canAvoidLoss (p : P) :
    G.CanWin .white p ∨ G.CanWin .black p ∨ G.CanAvoidLoss .white p ∧ G.CanAvoidLoss .black p := by
  by_cases hw : G.CanWin .white p
  · exact .inl hw
  by_cases hb : G.CanWin .black p
  · exact .inr (.inl hb)
  exact .inr (.inr ⟨G.not_canWin_iff.mp hb, G.not_canWin_iff.mp hw⟩)

variable {G}

/-- If no sequence of moves goes on forever, then every play ends. -/
theorem IsPlay.exists_isOver (hG : WellFounded (Function.swap G.move)) {x : ℕ → P}
    (hx : G.IsPlay x) : ∃ n, G.IsOver (x n) := by
  by_contra! h
  have hm (n : ℕ) : G.move (x n) (x (n + 1)) := (hx n).resolve_right fun h' => h n h'.1
  exact (wellFounded_iff_isEmpty_descending_chain.mp hG).false ⟨x, hm⟩

/-- If every play ends, and never with a draw, then one of the two sides can force a win. -/
theorem canWin_or_canWin (hG : WellFounded (Function.swap G.move))
    (hd : ∀ p, G.IsOver p → G.winner p ≠ none) (p : P) :
    G.CanWin .white p ∨ G.CanWin .black p := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨τ, hτ⟩ := G.not_canWin_iff.mp h
  refine ⟨τ, fun x hx h₀ hf => ?_⟩
  obtain ⟨n, hn⟩ := hx.exists_isOver hG
  obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp (hd _ hn)
  have hj' : j ≠ Side.white := fun h => hτ x hx h₀ hf ⟨n, hn, by rw [hj, h]; rfl⟩
  exact ⟨n, hn, by rw [hj, Side.ne_iff.mp hj']; rfl⟩

end

end GameTheoryLib.BoardGame
