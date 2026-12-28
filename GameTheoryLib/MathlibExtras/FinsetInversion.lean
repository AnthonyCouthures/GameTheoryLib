module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Sum

/-!
# Inversion of sums over subsets

A function on finite sets is determined by its sums over the subsets of each finite set, and
alternating sums recover it. This is Möbius inversion for inclusion, with explicit signs.
-/

namespace GameTheoryLib.MathlibExtras

public section

variable {α M : Type*}

/-- Two functions on finite sets are equal if their sums over the subsets of each finite set
are equal. -/
theorem eq_of_sum_powerset_eq [AddCancelCommMonoid M] {f g : Finset α → M}
    (h : ∀ s : Finset α, ∑ t ∈ s.powerset, f t = ∑ t ∈ s.powerset, g t) : f = g := by
  classical
  funext s
  induction s using Finset.strongInduction with
  | H s ih =>
    have hs := h s
    rw [← Finset.add_sum_erase _ f (Finset.mem_powerset_self s),
      ← Finset.add_sum_erase _ g (Finset.mem_powerset_self s),
      Finset.sum_congr rfl fun t ht => ih t (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.mem_powerset.mp (Finset.mem_of_mem_erase ht), Finset.ne_of_mem_erase ht⟩)] at hs
    exact add_right_cancel hs

/-- The signed number of sets between `r` and `s` is zero unless `r = s`. -/
private theorem sum_Icc_neg_one_pow [DecidableEq α] {r s : Finset α} (h : r ⊆ s) :
    ∑ t ∈ Finset.Icc r s, (-1 : ℤ) ^ (t.card - r.card) = if r = s then 1 else 0 := by
  have hd (t : Finset α) (ht : t ∈ (s \ r).powerset) : Disjoint r t :=
    Finset.disjoint_of_subset_right (Finset.mem_powerset.mp ht) Finset.disjoint_sdiff
  rw [Finset.Icc_eq_image_powerset h, Finset.sum_image]
  · rw [Finset.sum_congr rfl fun t ht => by
      rw [Finset.card_union_of_disjoint (hd t ht), Nat.add_sub_cancel_left],
      Finset.sum_powerset_neg_one_pow_card]
    exact if_congr (Finset.sdiff_eq_empty_iff_subset.trans
      ⟨fun h' => h.antisymm h', fun e => e.symm.subset⟩) rfl rfl
  · intro t ht t' ht' e
    have e' := congrArg (· \ r) e
    simpa only [Finset.union_sdiff_cancel_left (hd t ht),
      Finset.union_sdiff_cancel_left (hd t' ht')] using e'

/-- Summing the alternating sums over the subsets of `s` returns the original value at `s`. -/
theorem sum_powerset_sum_powerset_neg_one_pow [AddCommGroup M] (f : Finset α → M)
    (s : Finset α) :
    ∑ t ∈ s.powerset, ∑ r ∈ t.powerset, (-1 : ℤ) ^ (t.card - r.card) • f r = f s := by
  classical
  rw [Finset.sum_comm' (t' := s.powerset) (s' := fun r => Finset.Icc r s) fun t r => by
    simp only [Finset.mem_powerset, Finset.mem_Icc]
    exact ⟨fun ⟨hts, hrt⟩ => ⟨⟨hrt, hts⟩, hrt.trans hts⟩, fun ⟨⟨hrt, hts⟩, _⟩ => ⟨hts, hrt⟩⟩]
  rw [Finset.sum_congr rfl fun r hr => by
    rw [← Finset.sum_smul, sum_Icc_neg_one_pow (Finset.mem_powerset.mp hr), ite_smul, one_smul,
      zero_smul]]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_powerset_self s)]

end

end GameTheoryLib.MathlibExtras
