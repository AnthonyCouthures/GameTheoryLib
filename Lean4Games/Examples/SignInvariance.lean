module

public import Lean4Games.Information.InvariantCover

import Lean4Games.Dynamic.Reachability

/-!
# Keeping an integer state at either sign

Both actions are signs. Adding the control and the disturbance to the
state can take it outside the two safe integers. Sending the current sign
lets the controller cancel it. The disturbance then chooses the next sign,
so preserving the pair does not guarantee a visit to a particular sign.
-/

namespace Lean4Games.Examples.SignInvariance

@[expose] public section

open DynamicGame

/-- The two safe integers also form the control and disturbance spaces. -/
def safe : Set ℤ := {-1, 1}

/-- The state evolves in all of `ℤ`, so a bad action can leave the safe set. -/
def transition (x : ℤ) (u w : safe) : ℤ := x + u.val + w.val

/-- Each action protects exactly the opposite sign. Testing both extremes
of the disturbance forces the state and the control to cancel. -/
theorem safeRegion_eq (u : safe) : safeRegion transition safe u = {-u.val} := by
  ext x
  rw [Set.mem_singleton_iff]
  constructor
  · intro hx
    have lo := hx.2 ⟨-1, by simp [safe]⟩
    have hi := hx.2 ⟨1, by simp [safe]⟩
    simp only [transition, safe, Set.mem_insert_iff, Set.mem_singleton_iff] at lo hi
    omega
  · rintro rfl
    refine ⟨?_, fun w => ?_⟩
    · have hu := u.property
      simp only [safe, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
      omega
    · simp [transition]

/-- With one message both signs would have to belong to the same singleton. -/
theorem one_message_fails : ¬ CanMaintainWith transition safe 1 := by
  rw [canMaintainWith_iff_cover _ _ _ Nat.zero_lt_one]
  rintro ⟨u, h⟩
  have forced (x : ℤ) (hx : x ∈ safe) : x = -(u 0).val := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (h hx)
    rwa [Subsingleton.elim j 0, safeRegion_eq, Set.mem_singleton_iff] at hj
  exact (by decide : (-1 : ℤ) ≠ 1)
    ((forced (-1) (by simp [safe])).trans (forced 1 (by simp [safe])).symm)

/-- Message zero reports the negative sign. -/
def encode (x : ℤ) : Fin 2 := if x = -1 then 0 else 1

/-- The decoder applies the opposite sign. -/
def decode (j : Fin 2) : safe :=
  if j = 0 then ⟨1, by simp [safe]⟩ else ⟨-1, by simp [safe]⟩

/-- The code realizes the control `u = -x` on both safe states. -/
theorem decode_encode {x : ℤ} (hx : x ∈ safe) : (decode (encode x)).val = -x := by
  simp only [safe, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl <;> decide

/-- After cancellation the next state equals the disturbance. -/
theorem transition_encode {x : ℤ} (hx : x ∈ safe) (w : safe) :
    transition x (decode (encode x)) w = w.val := by
  simp [transition, decode_encode hx]

/-- Two messages suffice to keep the state safe against either disturbance. -/
theorem two_messages_suffice : CanMaintainWith transition safe 2 := by
  refine ⟨encode, decode, fun x hx w => ?_⟩
  rw [transition_encode hx]
  exact w.property

/-- Both signs survive every round of the safety recursion. -/
theorem safetySet_eq (n : ℕ) : safetySet transition safe n = safe :=
  Set.Subset.antisymm (safetySet_antitone transition safe (Nat.zero_le n))
    (two_messages_suffice.isControlledInvariant.subset_safetySet Set.Subset.rfl n)

/-- No control forces a particular next state. For a singleton target the
only winning start is the target itself, regardless of the horizon. -/
theorem reachSet_singleton (a : ℤ) (n : ℕ) :
    reachSet transition safe {a} n = {a} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [reachSet_succ, ih]
    refine Set.Subset.antisymm (Set.union_subset Set.Subset.rfl ?_) Set.subset_union_left
    rintro x ⟨_, u, hu⟩
    have lo := hu ⟨-1, by simp [safe]⟩
    have hi := hu ⟨1, by simp [safe]⟩
    simp only [transition, Set.mem_singleton_iff] at lo hi
    omega

end

end Lean4Games.Examples.SignInvariance
