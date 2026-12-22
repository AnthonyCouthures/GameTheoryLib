module

public import GameTheoryLib.NormalForm.Potential
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.Defs
import Mathlib.Tactic.Abel

/-!
# Recognizing exact potential games

With finitely many players, an exact potential is unique up to a constant, and
it exists precisely when payoff changes cancel around every closed path of
unilateral moves. It suffices to test the four-move cycles in which two players
alternate. Action sets can be infinite, and payoffs need no order.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U : Type*} [DecidableEq N] [AddCommGroup U] {G : StrategicGame N U}

/-- Two exact potentials of a game with finitely many players differ by a constant.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 2.7. -/
theorem IsExactPotential.exists_eq_add_const [Finite N] {Φ Ψ : G.Profile → U}
    (hΦ : G.IsExactPotential Φ) (hΨ : G.IsExactPotential Ψ) :
    ∃ c, ∀ σ, Φ σ = Ψ σ + c := by
  classical
  have := Fintype.ofFinite N
  have hstep (σ : G.Profile) (i : N) (a : G.strategy i) :
      Φ (deviate σ i a) - Ψ (deviate σ i a) = Φ σ - Ψ σ := by
    rw [sub_eq_sub_iff_sub_eq_sub, hΦ σ i a, hΨ σ i a]
  have hconst (σ τ : G.Profile) (s : Finset N) :
      Φ (s.piecewise τ σ) - Ψ (s.piecewise τ σ) = Φ σ - Ψ σ := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert j s _ ih => rw [Finset.piecewise_insert, hstep, ih]
  rcases isEmpty_or_nonempty G.Profile with h | ⟨⟨τ⟩⟩
  · exact ⟨0, fun σ => h.elim σ⟩
  · refine ⟨Φ τ - Ψ τ, fun σ => ?_⟩
    have h := hconst τ σ Finset.univ
    rw [Finset.piecewise_univ] at h
    rw [← h, add_sub_cancel]

/-- Along any path of unilateral moves, the movers' payoff changes add up to the
change in an exact potential. Player `d k` makes the move at step `k`. -/
theorem IsExactPotential.sum_payoff_sub {Φ : G.Profile → U} (hΦ : G.IsExactPotential Φ)
    (p : ℕ → G.Profile) (d : ℕ → N) {n : ℕ}
    (hp : ∀ k < n, p (k + 1) = deviate (p k) (d k) (p (k + 1) (d k))) :
    ∑ k ∈ Finset.range n, (G.payoff (p (k + 1)) (d k) - G.payoff (p k) (d k)) =
      Φ (p n) - Φ (p 0) := by
  rw [← Finset.sum_range_sub (fun k => Φ (p k))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := hΦ (p k) (d k) (p (k + 1) (d k))
  rw [← hp k (Finset.mem_range.mp hk)] at h
  exact h.symm

/-- A game with finitely many players has an exact potential if and only if the
movers' payoff changes cancel around every four-move cycle: `i` switches to `a`,
`j` switches to `b`, `i` switches back, and `j` switches back.

Reference: Monderer & Shapley, *Potential Games* (1996), Corollary 2.9. -/
theorem isExactPotentialGame_iff_four_cycle [Finite N] :
    G.IsExactPotentialGame ↔
      ∀ (σ : G.Profile) (i j : N), i ≠ j → ∀ (a : G.strategy i) (b : G.strategy j),
        (G.payoff (deviate σ i a) i - G.payoff σ i) +
          (G.payoff (deviate (deviate σ i a) j b) j - G.payoff (deviate σ i a) j) +
          (G.payoff (deviate σ j b) i - G.payoff (deviate (deviate σ i a) j b) i) +
          (G.payoff σ j - G.payoff (deviate σ j b) j) = 0 := by
  classical
  constructor
  · rintro ⟨Φ, hΦ⟩ σ i j hij a b
    have h₁ := hΦ σ i a
    have h₂ := hΦ (deviate σ i a) j b
    have h₃ := hΦ (deviate σ j b) i a
    have h₄ := hΦ σ j b
    rw [deviate, deviate, Function.update_comm hij.symm] at h₃
    rw [← h₁, ← h₂, ← neg_sub (G.payoff (deviate (deviate σ i a) j b) i), ← h₃,
      ← neg_sub (G.payoff (deviate σ j b) j), ← h₄]
    abel
  · intro h
    have := Fintype.ofFinite N
    rcases isEmpty_or_nonempty G.Profile with he | ⟨⟨z⟩⟩
    · exact ⟨fun _ => 0, fun σ => he.elim σ⟩
    -- Reproduce the payoff changes of one more player at a time.
    have key (s : Finset N) : ∃ Φ : G.Profile → U, ∀ (σ : G.Profile), ∀ i ∈ s,
        ∀ a : G.strategy i,
          Φ (deviate σ i a) - Φ σ = G.payoff (deviate σ i a) i - G.payoff σ i := by
      induction s using Finset.induction_on with
      | empty => exact ⟨fun _ => 0, fun _ i hi => absurd hi (Finset.notMem_empty i)⟩
      | insert j s hj ih =>
        obtain ⟨Φ, hΦ⟩ := ih
        refine ⟨fun σ => G.payoff σ j - G.payoff (deviate σ j (z j)) j +
          Φ (deviate σ j (z j)), fun σ i hi a => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp only [deviate, Function.update_idem]
          abel
        · have hij : i ≠ j := fun e => hj (e ▸ his)
          have hs := hΦ (deviate σ j (z j)) i his a
          have hc := h σ i j hij a (z j)
          simp only [deviate] at hs hc ⊢
          rw [Function.update_comm hij.symm] at hs
          rw [← sub_eq_zero] at hs ⊢
          rw [← add_zero (0 : U)]
          nth_rewrite 1 [← hs]
          rw [← neg_zero, ← hc]
          abel
    obtain ⟨Φ, hΦ⟩ := key Finset.univ
    exact ⟨Φ, fun σ i a => hΦ σ i (Finset.mem_univ i) a⟩

/-- A game with finitely many players has an exact potential if and only if the
movers' payoff changes cancel along every closed path of unilateral moves.

Reference: Monderer & Shapley, *Potential Games* (1996), Theorem 2.8. -/
theorem isExactPotentialGame_iff_closed_path [Finite N] :
    G.IsExactPotentialGame ↔
      ∀ (p : ℕ → G.Profile) (d : ℕ → N) (n : ℕ),
        (∀ k < n, p (k + 1) = deviate (p k) (d k) (p (k + 1) (d k))) → p n = p 0 →
        ∑ k ∈ Finset.range n, (G.payoff (p (k + 1)) (d k) - G.payoff (p k) (d k)) = 0 := by
  constructor
  · rintro ⟨Φ, hΦ⟩ p d n hp hclosed
    rw [hΦ.sum_payoff_sub p d hp, hclosed, sub_self]
  · intro h
    rw [isExactPotentialGame_iff_four_cycle]
    intro σ i j hij a b
    let p : ℕ → G.Profile
      | 0 => σ
      | 1 => deviate σ i a
      | 2 => deviate (deviate σ i a) j b
      | 3 => deviate σ j b
      | _ => σ
    let d : ℕ → N
      | 0 => i
      | 1 => j
      | 2 => i
      | _ => j
    have hpath : ∀ k < 4, p (k + 1) = deviate (p k) (d k) (p (k + 1) (d k)) := by
      intro k hk
      match k, hk with
      | 0, _ =>
        change deviate σ i a = deviate σ i (deviate σ i a i)
        rw [deviate_self]
      | 1, _ =>
        change deviate (deviate σ i a) j b =
          deviate (deviate σ i a) j (deviate (deviate σ i a) j b j)
        rw [deviate_self]
      | 2, _ =>
        change deviate σ j b = deviate (deviate (deviate σ i a) j b) i (deviate σ j b i)
        rw [deviate, deviate, deviate,
          Function.update_comm hij.symm, Function.update_idem, Function.update_of_ne hij,
          Function.update_eq_self]
      | 3, _ =>
        change σ = deviate (deviate σ j b) j (σ j)
        rw [deviate, deviate, Function.update_idem, Function.update_eq_self]
    have hsum := h p d 4 hpath rfl
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum
    exact hsum

end

end GameTheoryLib.StrategicGame
