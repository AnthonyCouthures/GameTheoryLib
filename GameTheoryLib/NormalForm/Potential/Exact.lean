module

public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Basic.Finite.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Piecewise
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Recognizing exact potential games

An exact potential exists precisely when payoff changes cancel around every
closed path of unilateral moves. It suffices to test the four-move cycles in
which two players alternate. The player and action types can be infinite, and
payoffs need no order. With finitely many players, the potential is unique up to
a constant.
-/

namespace GameTheoryLib.StrategicGame

@[expose] public section

variable {N U : Type*} [DecidableEq N] [AddCommGroup U] {G : StrategicGame N U}

/-- If two functions change equally whenever a player in `s` moves, then their
difference agrees at profiles that differ only on `s`. -/
private theorem sub_eq_sub_of_eq_off {Φ Ψ : G.Profile → U} {s : Finset N}
    (h : ∀ (σ : G.Profile), ∀ i ∈ s, ∀ a : G.strategy i,
      Φ (deviate σ i a) - Φ σ = Ψ (deviate σ i a) - Ψ σ)
    {σ τ : G.Profile} (hστ : ∀ i ∉ s, τ i = σ i) : Φ τ - Ψ τ = Φ σ - Ψ σ := by
  have hsub (t : Finset N) (ht : t ⊆ s) :
      Φ (t.piecewise τ σ) - Ψ (t.piecewise τ σ) = Φ σ - Ψ σ := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]
    | insert j t _ ih =>
      rw [Finset.insert_subset_iff] at ht
      rw [Finset.piecewise_insert, ← ih ht.2, sub_eq_sub_iff_sub_eq_sub]
      exact h _ j ht.1 (τ j)
  have hτ : s.piecewise τ σ = τ := by
    funext i
    by_cases hi : i ∈ s
    · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hi, hστ i hi]
  simpa only [hτ] using hsub s subset_rfl

/-- Two exact potentials of a game with finitely many players differ by a constant.

Reference: Monderer & Shapley, *Potential Games* (1996), Lemma 2.7. -/
theorem IsExactPotential.exists_eq_add_const [Finite N] {Φ Ψ : G.Profile → U}
    (hΦ : G.IsExactPotential Φ) (hΨ : G.IsExactPotential Ψ) :
    ∃ c, ∀ σ, Φ σ = Ψ σ + c := by
  have := Fintype.ofFinite N
  rcases isEmpty_or_nonempty G.Profile with h | ⟨⟨τ⟩⟩
  · exact ⟨0, fun σ => h.elim σ⟩
  · refine ⟨Φ τ - Ψ τ, fun σ => ?_⟩
    have h : Φ σ - Ψ σ = Φ τ - Ψ τ :=
      sub_eq_sub_of_eq_off (s := Finset.univ) (fun σ i _ a => (hΦ σ i a).trans (hΨ σ i a).symm)
        fun i hi => absurd (Finset.mem_univ i) hi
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

/-- A game has an exact potential if and only if the movers' payoff changes cancel
around every four-move cycle: `i` switches to `a`, `j` switches to `b`, `i` switches
back, and `j` switches back.

Reference: Monderer & Shapley, *Potential Games* (1996), Corollary 2.9. -/
theorem isExactPotentialGame_iff_four_cycle :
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
    -- Reproduce the payoff changes of one more player at a time, starting from a base profile.
    have key (z : G.Profile) (s : Finset N) : ∃ Φ : G.Profile → U, ∀ (σ : G.Profile),
        ∀ i ∈ s, ∀ a : G.strategy i,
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
          -- The cycle identity `hc` carries player `i`'s change from `z j` over to `σ j`.
          linear_combination (norm := abel) hs - hc
    choose F hF using key
    -- Moves only connect profiles that differ for finitely many players. Fix a base
    -- profile in each such class and normalize the potential to zero there.
    let r : Setoid G.Profile :=
      { r := fun σ τ => {i | σ i ≠ τ i}.Finite
        iseqv :=
          { refl := fun σ => by simp
            symm := fun h => by simpa only [ne_comm] using h
            trans := fun {σ τ υ} h₁ h₂ => (h₁.union h₂).subset fun i hi => by
              by_contra hn
              simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
              exact hi (hn.1.trans hn.2) } }
    let base (σ : G.Profile) : G.Profile := (Quotient.mk r σ).out
    have hbase (σ : G.Profile) : {i | σ i ≠ base σ i}.Finite :=
      r.symm (Quotient.mk_out (s := r) σ)
    let Φ (σ : G.Profile) : U :=
      F (base σ) (hbase σ).toFinset σ - F (base σ) (hbase σ).toFinset (base σ)
    -- Any larger finite set of players gives the same value.
    have hΦ (σ : G.Profile) (s : Finset N) (hs : (hbase σ).toFinset ⊆ s) :
        Φ σ = F (base σ) s σ - F (base σ) s (base σ) := by
      rw [← sub_eq_sub_iff_sub_eq_sub]
      refine sub_eq_sub_of_eq_off (s := (hbase σ).toFinset)
        (fun τ i hi a => (hF _ _ τ i hi a).trans (hF _ _ τ i (hs hi) a).symm) fun i hi => ?_
      simpa using hi
    refine ⟨Φ, fun σ i a => ?_⟩
    have hb : base (deviate σ i a) = base σ := by
      refine congrArg Quotient.out (Quotient.sound (s := r) ?_)
      refine (Set.finite_singleton i).subset fun j hj => ?_
      by_contra hji
      exact hj (deviate_of_ne σ a hji)
    let s := insert i ((hbase σ).toFinset ∪ (hbase (deviate σ i a)).toFinset)
    rw [hΦ σ s (Finset.subset_union_left.trans (Finset.subset_insert _ _)),
      hΦ (deviate σ i a) s (Finset.subset_union_right.trans (Finset.subset_insert _ _)), hb,
      sub_sub_sub_cancel_right]
    exact hF _ s σ i (Finset.mem_insert_self _ _) a

/-- A game has an exact potential if and only if the movers' payoff changes cancel
along every closed path of unilateral moves.

Reference: Monderer & Shapley, *Potential Games* (1996), Theorem 2.8. -/
theorem isExactPotentialGame_iff_closed_path :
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
