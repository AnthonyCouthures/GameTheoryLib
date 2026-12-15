module

public import Mathlib.Data.Set.Card

import Mathlib.Order.Iterate

/-!
# Controlled invariance, safety and reachability sets

For a stationary transition `f : X → U → W → X`, the controlled predecessor
collects states from which one control forces every disturbance successor into
a given set. Iterating backward defines the finite-horizon safety and
reachability sets. Finiteness of the safe set alone bounds the number of rounds
needed to reach its greatest controlled invariant subset.
-/

namespace GameTheoryLib.Invariance

@[expose] public section

variable {X U W : Type*} (f : X → U → W → X)

/-- States from which a single control forces the next state into `K`.
The disturbance may observe that control before choosing its response.

Reference: Blanchini & Miani, *Set-Theoretic Methods in Control* (2nd ed.), §5.1. -/
def controlledPre (K : Set X) : Set X :=
  {x | ∃ u, ∀ w, f x u w ∈ K}

/-- At every state in `K`, some control keeps all possible successors in `K`.

Reference: Tomar, Rungger & Zamani, *Invariance Feedback Entropy of Uncertain
Control Systems* (2019), §4.3. -/
def IsControlledInvariant (K : Set X) : Prop :=
  K ⊆ controlledPre f K

/-- Work backward from `S` for `n` moves, requiring safety also at the current state.

Reference: Blanchini & Miani, *Set-Theoretic Methods in Control* (2nd ed.), §5.1. -/
def safetySet (S : Set X) (n : ℕ) : Set X :=
  (fun K => S ∩ controlledPre f K)^[n] S

/-- States from which the controller can force arrival in `D` within `n` moves,
staying in `S` before arrival. A state already in `D` needs no further move. -/
def reachSet (S D : Set X) (n : ℕ) : Set X :=
  (fun R => D ∪ (S ∩ controlledPre f R))^[n] D

variable (S D : Set X)

/-- A control forcing entry into a smaller set also works for a larger one. -/
theorem controlledPre_mono : Monotone (controlledPre f) := by
  rintro K L h x ⟨u, hu⟩
  exact ⟨u, fun w => h (hu w)⟩

@[simp]
theorem safetySet_zero : safetySet f S 0 = S := rfl

/-- One extra move requires safety now and a control that forces the
next state into the previous safety set.

Reference: Blanchini & Miani, *Set-Theoretic Methods in Control* (2nd ed.), §5.1. -/
theorem safetySet_succ (n : ℕ) :
    safetySet f S (n + 1) = S ∩ controlledPre f (safetySet f S n) :=
  Function.iterate_succ_apply' (fun K => S ∩ controlledPre f K) n S

@[simp]
theorem reachSet_zero : reachSet f S D 0 = D := rfl

/-- Stop at the target, or stay safe now and force arrival within the
remaining budget of moves. -/
theorem reachSet_succ (n : ℕ) :
    reachSet f S D (n + 1) = D ∪ (S ∩ controlledPre f (reachSet f S D n)) :=
  Function.iterate_succ_apply' (fun R => D ∪ (S ∩ controlledPre f R)) n D

/-- A longer safety requirement can only remove states. -/
theorem safetySet_antitone : Antitone (safetySet f S) := by
  have h : Monotone (fun K => S ∩ controlledPre f K) :=
    fun _ _ hKL => Set.inter_subset_inter_right S (controlledPre_mono f hKL)
  exact h.antitone_iterate_of_map_le Set.inter_subset_left

/-- Extra time to reach the target can only add states. -/
theorem reachSet_monotone : Monotone (reachSet f S D) := by
  have h : Monotone (fun R => D ∪ (S ∩ controlledPre f R)) :=
    fun _ _ hKL => Set.union_subset_union_right D
      (Set.inter_subset_inter_right S (controlledPre_mono f hKL))
  exact h.monotone_iterate_of_le_map Set.subset_union_left

/-- Every controlled invariant subset of the constraint survives every
finite horizon, with no restriction on the state or action types. -/
theorem IsControlledInvariant.subset_safetySet {f : X → U → W → X} {S K : Set X}
    (h : IsControlledInvariant f K) (hK : K ⊆ S) (n : ℕ) : K ⊆ safetySet f S n := by
  induction n with
  | zero => exact hK
  | succ n ih =>
    rw [safetySet_succ]
    exact Set.subset_inter hK (h.trans (controlledPre_mono f ih))

/-- Each strict decrease removes at least one safe state. Once two
successive sets agree, the recursion repeats that set forever. -/
theorem safetySet_stabilizes (hS : S.Finite) :
    ∃ n ≤ S.ncard, ∀ m ≥ n, safetySet f S m = safetySet f S n := by
  have anti := safetySet_antitone f S
  have fin (n : ℕ) : (safetySet f S n).Finite := hS.subset (anti (Nat.zero_le n))
  have card : Antitone (fun n => (safetySet f S n).ncard) :=
    fun i _ hij => Set.ncard_le_ncard (anti hij) (fin i)
  have step (i : ℕ) (he : (safetySet f S i).ncard = (safetySet f S (i + 1)).ncard) :
      (safetySet f S (i + 1)).ncard = (safetySet f S (i + 2)).ncard := by
    have eq := Set.eq_of_subset_of_ncard_le (anti (Nat.le_succ i)) he.le (fin i)
    simpa only [← safetySet_succ] using
      congrArg (fun K => (S ∩ controlledPre f K).ncard) eq.symm
  obtain ⟨n, hn, hm⟩ := Nat.stabilises_of_antitone card step
  exact ⟨n, hn, fun m hmn =>
    Set.eq_of_subset_of_ncard_le (anti hmn) (hm m hmn).ge (fin n)⟩

/-- After at most the number of safe states, the safety set is the greatest
controlled invariant subset of `S`. The ambient state space may be infinite.

Reference: Blanchini & Miani, *Set-Theoretic Methods in Control* (2nd ed.), §§5.1 and 5.3. -/
theorem isGreatest_safetySet (hS : S.Finite) :
    IsGreatest {K | K ⊆ S ∧ IsControlledInvariant f K} (safetySet f S S.ncard) := by
  obtain ⟨n, hn, hm⟩ := safetySet_stabilizes f S hS
  have fixed := (hm _ hn).trans (hm _ (hn.trans (Nat.le_succ _))).symm
  rw [safetySet_succ] at fixed
  exact ⟨⟨fixed.subset.trans Set.inter_subset_left, fixed.subset.trans Set.inter_subset_right⟩,
    fun _ h => h.2.subset_safetySet h.1 _⟩

end

end GameTheoryLib.Invariance
