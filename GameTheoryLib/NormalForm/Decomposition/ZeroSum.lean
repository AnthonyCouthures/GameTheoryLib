module

public import GameTheoryLib.NormalForm.Decomposition.Bimatrix
public import GameTheoryLib.NormalForm.Decomposition.Dimensions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Zero-sum and identical-interest games in payoff space

Splitting a bimatrix into its mean and half-difference gives a second
direct sum. Its intersections with the full potential and harmonic spaces
give [CMOP11], Table 4. We retain rectangular action sets wherever possible.
-/

namespace GameTheoryLib

public section

open TwoPlayer Module

namespace PayoffSpace

section General

variable {N : Type*} (A : N → Type*)

/-- Games in which every player receives the same function of the profile.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Definition 5.3. -/
@[expose] def identicalInterestSubspace : Submodule ℝ (PayoffSpace A ℝ) :=
  (identicalInterest A).range

/-- The common payoff is itself an exact potential. -/
theorem identicalInterestSubspace_le_potential [DecidableEq N] :
    identicalInterestSubspace A ≤ potentialSubspace A := by
  rintro _ ⟨φ, rfl⟩
  exact ⟨φ, by ext p i a; rfl⟩

/-- Games with zero total payoff at each profile.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Definition 5.3 and footnote 8. -/
@[expose] def zeroSumSubspace [Fintype N] : Submodule ℝ (PayoffSpace A ℝ) where
  carrier := {u | ∀ p, ∑ i, u p i = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv p := by
    simp only [add_apply, Finset.sum_add_distrib, hu p, hv p, add_zero]
  smul_mem' r u hu p := by simp only [smul_apply, ← Finset.mul_sum, hu p, mul_zero]

/-- With equal action counts every normalized harmonic game has zero total payoff.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), footnote 8. -/
theorem normalizedHarmonicSubspace_le_zeroSum [Fintype N] [DecidableEq N]
    [∀ i, Fintype (A i)] {h : ℕ} (hc : ∀ i, Fintype.card (A i) = h) :
    normalizedHarmonicSubspace A ≤ zeroSumSubspace A :=
  fun _ hu => ((mem_normalizedHarmonicSubspace_iff_of_card_eq A hc).mp hu).2

end General

variable (F : TwoPlayer → Type*) {u : PayoffSpace F ℝ}

/-- The two payoff arrays agree pointwise. -/
theorem mem_identicalInterestSubspace_iff :
    u ∈ identicalInterestSubspace F ↔ ∀ p, u p row = u p col := by
  constructor
  · rintro ⟨φ, rfl⟩ p
    rfl
  · intro h
    refine ⟨playerPayoff F row u, ?_⟩
    ext p i
    cases i
    · rfl
    · exact h p

/-- The two payoff arrays sum to zero pointwise. -/
theorem mem_zeroSumSubspace_iff :
    u ∈ zeroSumSubspace F ↔ ∀ p, u p row + u p col = 0 := by
  change (∀ p, ∑ i, u p i = 0) ↔ _
  simp only [TwoPlayer.sum_eq]

/-- The common mean of the two payoff arrays.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 5.3. -/
@[expose] noncomputable def identicalInterestComponent :
    PayoffSpace F ℝ →ₗ[ℝ] PayoffSpace F ℝ :=
  identicalInterest F ∘ₗ ((2 : ℝ)⁻¹ • (playerPayoff F row + playerPayoff F col))

/-- The residual pair of opposite half-differences.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 5.3. -/
@[expose] noncomputable def zeroSumComponent : PayoffSpace F ℝ →ₗ[ℝ] PayoffSpace F ℝ :=
  LinearMap.id - identicalInterestComponent F

@[simp] theorem identicalInterestComponent_apply (u : PayoffSpace F ℝ)
    (p : ∀ i, F i) (i : TwoPlayer) :
    identicalInterestComponent F u p i = (u p row + u p col) / 2 := by
  change (2 : ℝ)⁻¹ * (u p row + u p col) = _
  rw [div_eq_mul_inv, mul_comm]

@[simp] theorem zeroSumComponent_apply (u : PayoffSpace F ℝ) (p : ∀ i, F i) (i : TwoPlayer) :
    zeroSumComponent F u p i = u p i - (u p row + u p col) / 2 := by
  rw [← identicalInterestComponent_apply F u p i]
  rfl

/-- The mean component is an identical-interest game. -/
theorem identicalInterestComponent_mem (u : PayoffSpace F ℝ) :
    identicalInterestComponent F u ∈ identicalInterestSubspace F :=
  ⟨_, rfl⟩

/-- The half-differences form a zero-sum game. -/
theorem zeroSumComponent_mem (u : PayoffSpace F ℝ) :
    zeroSumComponent F u ∈ zeroSumSubspace F := by
  rw [mem_zeroSumSubspace_iff]
  intro p
  simp only [zeroSumComponent_apply]
  ring

/-- The two components reconstruct the payoff vector. -/
theorem zeroSum_add_identicalInterest (u : PayoffSpace F ℝ) :
    zeroSumComponent F u + identicalInterestComponent F u = u :=
  sub_add_cancel u _

/-- Zero-sum and identical-interest games are complementary, even for
infinite or unequal action sets.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Lemma 5.3. -/
theorem isCompl_zeroSum_identicalInterest :
    IsCompl (zeroSumSubspace F) (identicalInterestSubspace F) := by
  refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩
  · intro v hz hi
    ext p i
    have hs := (mem_zeroSumSubspace_iff F).mp hz p
    have he := (mem_identicalInterestSubspace_iff F).mp hi p
    cases i <;> rw [zero_apply] <;> linarith
  · intro v _
    exact Submodule.mem_sup.mpr ⟨_, zeroSumComponent_mem F v, _,
      identicalInterestComponent_mem F v, zeroSum_add_identicalInterest F v⟩

/-- A fixed nonzero ratio between the payoffs forces the nonstrategic
games in this subspace to be constant. This covers both signs at once. -/
private theorem finrank_nonStrategic_inf [∀ i, Nonempty (F i)]
    (S : Submodule ℝ (PayoffSpace F ℝ)) (k : ℝ) (hk : k ≠ 0)
    (hs : ∀ v, v ∈ S ↔ ∀ p, v p col = k * v p row) :
    finrank ℝ (nonStrategicSubspace F ⊓ S : Submodule ℝ (PayoffSpace F ℝ)) = 1 := by
  let e : PayoffSpace F ℝ := ofFun fun _ i => match i with
    | row => 1
    | col => k
  have he : e ∈ nonStrategicSubspace F ⊓ S := by
    refine ⟨(mem_nonStrategicSubspace_iff F).mpr fun _ _ _ => rfl, (hs e).mpr ?_⟩
    exact fun _ => (mul_one k).symm
  have hspan : nonStrategicSubspace F ⊓ S = Submodule.span ℝ {e} := by
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem ..).mpr he)
    intro v hv
    have hn := (mem_nonStrategicSubspace_iff F).mp hv.1
    have hc := (hs v).mp hv.2
    have hker : playerPayoff F row v ∈ (coboundary F).ker := by
      rw [LinearMap.mem_ker, FlowSpace.ext_iff]
      intro p i a
      rw [coboundary_apply, FlowSpace.zero_apply, sub_eq_zero, playerPayoff_apply,
        playerPayoff_apply]
      cases i
      · exact hn p row a
      · apply mul_left_cancel₀ hk
        rw [← hc, ← hc, hn]
    obtain ⟨c, h⟩ := (mem_ker_coboundary_iff F).mp hker
    refine Submodule.mem_span_singleton.mpr ⟨c, ?_⟩
    ext p i
    have hp : v p row = c := h p
    cases i <;> simp [e, hc, hp, mul_comm]
  rw [hspan]
  apply finrank_span_singleton
  intro hz
  exact one_ne_zero (show (1 : ℝ) = 0 from
    congrArg (fun v : PayoffSpace F ℝ => v (Classical.arbitrary (∀ i, F i)) row) hz)

/-- Harmonic games with identical interests are precisely the constant common payoffs.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 5.7, Table 4. -/
theorem finrank_harmonic_inf_identicalInterest [∀ i, Fintype (F i)] [∀ i, Nonempty (F i)] :
    finrank ℝ (harmonicSubspace F ⊓ identicalInterestSubspace F :
      Submodule ℝ (PayoffSpace F ℝ)) = 1 := by
  have he : harmonicSubspace F ⊓ identicalInterestSubspace F =
      nonStrategicSubspace F ⊓ identicalInterestSubspace F := by
    refine le_antisymm ?_ (inf_le_inf_right _ ?_)
    · intro v hv
      have h := hodge_add F v
      rw [(potentialComponent_eq_zero_iff F v).mpr hv.1,
        (harmonicComponent_eq_zero_iff F v).mpr (identicalInterestSubspace_le_potential F hv.2),
        zero_add, zero_add] at h
      exact ⟨h ▸ nonStrategicComponent_mem F v, hv.2⟩
    · rw [harmonicSubspace_eq_sup]
      exact le_sup_right
  rw [he]
  apply finrank_nonStrategic_inf F _ 1 one_ne_zero
  intro v
  simp only [mem_identicalInterestSubspace_iff, one_mul]
  exact forall_congr' fun _ => eq_comm

end PayoffSpace

namespace TwoPlayerGame

open PayoffSpace

universe u

variable (A B : Type u) [Fintype A] [Fintype B]

private theorem prod_card_action :
    ∏ i, Fintype.card (action A B i) = Fintype.card A * Fintype.card B := by
  rw [← Fintype.card_pi, ← Fintype.card_congr (profileEquiv A B), Fintype.card_prod]

/-- The ambient bimatrix space has two payoffs per profile. -/
theorem finrank_bimatrix :
    finrank ℝ (PayoffSpace (action A B) ℝ) = 2 * (Fintype.card A * Fintype.card B) := by
  rw [finrank_payoffSpace, prod_card_action, show Fintype.card TwoPlayer = 2 by decide]

/-- Identical-interest games have one independent payoff per profile. -/
theorem finrank_identicalInterest :
    finrank ℝ (identicalInterestSubspace (action A B)) = Fintype.card A * Fintype.card B := by
  have hi : Function.Injective (identicalInterest (action A B)) := by
    intro φ ψ h
    ext p
    exact congrArg (fun v : PayoffSpace (action A B) ℝ => v p row) h
  rw [identicalInterestSubspace, LinearMap.finrank_range_of_inj hi, finrank_euclideanSpace,
    Fintype.card_pi, prod_card_action]

/-- Zero-sum games have one independent payoff per profile. -/
theorem finrank_zeroSum :
    finrank ℝ (zeroSumSubspace (action A B)) = Fintype.card A * Fintype.card B := by
  have h := Submodule.finrank_add_eq_of_isCompl
    (isCompl_zeroSum_identicalInterest (action A B))
  rw [finrank_bimatrix, finrank_identicalInterest] at h
  omega

/-- Intersecting with the potential games retains all identical-interest games.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 5.7, Table 4. -/
theorem finrank_potential_inf_identicalInterest :
    finrank ℝ (potentialSubspace (action A B) ⊓ identicalInterestSubspace (action A B) :
      Submodule ℝ (PayoffSpace (action A B) ℝ)) = Fintype.card A * Fintype.card B := by
  rw [inf_eq_right.mpr (identicalInterestSubspace_le_potential _), finrank_identicalInterest]

variable [Nonempty A] [Nonempty B]

/-- Dimension of the full potential space of a rectangular bimatrix. -/
theorem finrank_potential :
    finrank ℝ (potentialSubspace (action A B)) =
      Fintype.card A * Fintype.card B + (Fintype.card A + Fintype.card B) - 1 := by
  rw [finrank_potentialSubspace, prod_card_action, TwoPlayer.sum_eq,
    show (Finset.univ : Finset TwoPlayer) = {row, col} from rfl,
    show ({row, col} : Finset TwoPlayer).erase row = {col} by decide,
    show ({row, col} : Finset TwoPlayer).erase col = {row} by decide,
    Finset.prod_singleton, Finset.prod_singleton, add_comm (Fintype.card A)]
  rfl

/-- Dimension of the full harmonic space of a rectangular bimatrix. -/
theorem finrank_harmonic :
    finrank ℝ (harmonicSubspace (action A B)) = Fintype.card A * Fintype.card B + 1 := by
  have : Nonempty TwoPlayer := ⟨row⟩
  rw [finrank_harmonicSubspace, prod_card_action, show Fintype.card TwoPlayer = 2 by decide,
    show 2 - 1 = (1 : ℕ) by decide, one_mul]

/-- Zero-sum potential games have one parameter per row and column up to
one common shift. This gives `2h - 1` for square games.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 5.7, Table 4. -/
theorem finrank_potential_inf_zeroSum :
    finrank ℝ (potentialSubspace (action A B) ⊓ zeroSumSubspace (action A B) :
      Submodule ℝ (PayoffSpace (action A B) ℝ)) = Fintype.card A + Fintype.card B - 1 := by
  have hs : potentialSubspace (action A B) ⊔ zeroSumSubspace (action A B) = ⊤ := by
    rw [eq_top_iff, ← (isCompl_zeroSum_identicalInterest (action A B)).symm.sup_eq_top]
    exact sup_le_sup (identicalInterestSubspace_le_potential _) le_rfl
  have h := Submodule.finrank_sup_add_finrank_inf_eq
    (potentialSubspace (action A B)) (zeroSumSubspace (action A B))
  rw [hs, finrank_top, finrank_bimatrix, finrank_potential, finrank_zeroSum] at h
  have ha := Fintype.card_pos (α := A)
  omega

/-- For equal action counts the zero-sum harmonic intersection consists of
the normalized harmonic space and a line of constant opposite payoffs.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Theorem 5.7, Table 4. -/
theorem finrank_harmonic_inf_zeroSum (hc : Fintype.card A = Fintype.card B) :
    finrank ℝ (harmonicSubspace (action A B) ⊓ zeroSumSubspace (action A B) :
      Submodule ℝ (PayoffSpace (action A B) ℝ)) = (Fintype.card A - 1) ^ 2 + 1 := by
  have he : ∀ i, Fintype.card (action A B i) = Fintype.card A := by
    intro i
    cases i
    · rfl
    · exact hc.symm
  have hn := normalizedHarmonicSubspace_le_zeroSum (action A B) he
  have hz := finrank_nonStrategic_inf (action A B) (zeroSumSubspace (action A B))
    (-1) (neg_ne_zero.mpr one_ne_zero) (by
      intro v
      rw [mem_zeroSumSubspace_iff]
      refine forall_congr' fun p => ?_
      constructor <;> intro h <;> linarith)
  have hd : Disjoint (normalizedHarmonicSubspace (action A B))
      (nonStrategicSubspace (action A B) ⊓ zeroSumSubspace (action A B)) :=
    (isOrtho_normalizedHarmonic_nonStrategic (action A B)).disjoint.mono_right inf_le_left
  have h := Submodule.finrank_sup_add_finrank_inf_eq (normalizedHarmonicSubspace (action A B))
    (nonStrategicSubspace (action A B) ⊓ zeroSumSubspace (action A B))
  rw [hd.eq_bot, finrank_bot, add_zero, hz, finrank_normalizedHarmonic, ← hc, ← sq] at h
  rw [harmonicSubspace_eq_sup, sup_inf_assoc_of_le _ hn, h]

end TwoPlayerGame

end

end GameTheoryLib
