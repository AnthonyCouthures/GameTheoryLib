module

public import GameTheoryLib.NormalForm.Decomposition.Operators
public import Mathlib.LinearAlgebra.StdBasis

import GameTheoryLib.NormalForm.Potential.Exact
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimensions of game subspaces

An indicator for each opponents' profile gives the kernel basis of a
player gradient. The full scalar gradient kills just constants. These
facts, rank-nullity and the orthogonal Hodge decomposition give the
dimensions, with additive identities valid even for zero players.
-/

namespace GameTheoryLib.PayoffSpace

@[expose] public section

open Module
open scoped RealInnerProductSpace

variable {N : Type*} (A : N → Type*)

/-- Opponents' pure actions, indexed by all players other than `i`. -/
abbrev OpponentProfile (i : N) := ∀ j : {j // j ≠ i}, A j

variable [DecidableEq N]

/-- Pull a function of the opponents back to a profile function independent
of player `i`'s action. A single action of `i` suffices to read it back.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.2. -/
noncomputable def playerKernelEquiv (i : N) [Nonempty (A i)] :
    (OpponentProfile A i → ℝ) ≃ₗ[ℝ] (playerDiff A i).ker where
  toFun f := ⟨WithLp.toLp 2 fun a => f (fun j => a j), by
    rw [mem_ker_playerDiff_iff]
    intro a b
    change f (fun j => Function.update a i b j) = f (fun j => a j)
    exact congrArg f (funext fun j => Function.update_of_ne j.property _ _)⟩
  invFun φ q := φ.val ((Equiv.piSplitAt i A).symm (Classical.arbitrary (A i), q))
  left_inv f := by
    funext q
    exact congrArg f (congrArg Prod.snd
      ((Equiv.piSplitAt i A).apply_symm_apply (Classical.arbitrary (A i), q)))
  right_inv φ := by
    apply Subtype.ext
    ext a
    let x := Classical.arbitrary (A i)
    have he : (Equiv.piSplitAt i A).symm (x, fun j => a j) = Function.update a i x := by
      apply (Equiv.piSplitAt i A).injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (Function.update_self _ _ _).symm
        (funext fun j => (Function.update_of_ne j.property _ _).symm)
    change φ.val ((Equiv.piSplitAt i A).symm (x, fun j => a j)) = φ.val a
    rw [he]
    exact (mem_ker_playerDiff_iff A i).mp φ.property a x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Non-strategic games form the product of the player kernels. -/
def nonStrategicEquivPlayerKernels :
    nonStrategicSubspace A ≃ₗ[ℝ] ∀ i, (playerDiff A i).ker where
  toFun u i := ⟨playerPayoff A i u.val,
    (mem_nonStrategicSubspace_iff_playerPayoff A).mp u.property i⟩
  invFun f := ⟨ofFun fun a i => (f i).val a, (mem_nonStrategicSubspace_iff_playerPayoff A).mpr
    fun i => (f i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype N] [∀ i, Fintype (A i)]

/-- The basis of the player kernel indexed by opponents' profiles.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.2. -/
noncomputable def playerKernelBasis (i : N) [Nonempty (A i)] :
    Basis (OpponentProfile A i) ℝ (playerDiff A i).ker :=
  (Pi.basisFun ℝ _).map (playerKernelEquiv A i)

/-- The basis vector for `q` indicates the fiber of profiles with opponents `q`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (27). -/
theorem playerKernelBasis_apply (i : N) [Nonempty (A i)] [DecidableEq (OpponentProfile A i)]
    (q : OpponentProfile A i) (a : ∀ j, A j) :
    (playerKernelBasis A i q).val a =
      if (fun j : {j // j ≠ i} => a j.val) = q then 1 else 0 := by
  rw [playerKernelBasis, Basis.map_apply, Pi.basisFun_apply]
  exact Pi.single_apply _ _ _

omit [Fintype N] [∀ i, Fintype (A i)] in
/-- Exactly the constant functions have vanishing scalar gradient. -/
theorem mem_ker_coboundary_iff [Finite N] {φ : PotentialSpace A} :
    φ ∈ (coboundary A).ker ↔ ∃ c : ℝ, ∀ a, φ a = c := by
  rw [LinearMap.mem_ker, FlowSpace.ext_iff]
  constructor
  · intro h
    let G := StrategicGame.ofPayoff A (0 : PayoffSpace A ℝ)
    have hφ : G.IsExactPotential (fun a => φ a) := by
      intro a i b
      change φ (Function.update a i b) - φ a = (0 : ℝ) - 0
      rw [sub_zero]
      exact h a i b
    have hz : G.IsExactPotential (fun _ => 0) := fun _ _ _ => rfl
    obtain ⟨c, hc⟩ := hφ.exists_eq_add_const hz
    exact ⟨c, fun a => (hc a).trans (zero_add _)⟩
  · rintro ⟨c, hc⟩ a i b
    simp [hc]

/-- Zero-Laplacian potentials are exactly the constants.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.3. -/
theorem ker_laplacian₀ : (laplacian₀ A).ker = (coboundary A).ker := by
  rw [laplacian₀_def, ← adjoint_coboundary, LinearMap.ker_adjoint_comp_self]

/-- Normalized exact potentials correspond bijectively to gradient flows. -/
noncomputable def normalizedPotentialEquivRange :
    normalizedPotentialSubspace A ≃ₗ[ℝ] (coboundary A).range where
  toFun p := ⟨payoffDiff A p.val, p.property.2⟩
  invFun X := ⟨MathlibExtras.pinv (payoffDiff A) X.val,
    MathlibExtras.pinv_apply_mem _ _, by
      change payoffDiff A (MathlibExtras.pinv (payoffDiff A) X.val) ∈ (coboundary A).range
      rw [MathlibExtras.apply_pinv_apply, Submodule.starProjection_eq_self_iff.mpr
        (range_coboundary_le_range_payoffDiff A X.property)]
      exact X.property⟩
  left_inv p := Subtype.ext ((MathlibExtras.pinv_apply_apply _ p.val).trans
    (Submodule.starProjection_eq_self_iff.mpr p.property.1))
  right_inv X := Subtype.ext ((MathlibExtras.apply_pinv_apply _ X.val).trans
    (Submodule.starProjection_eq_self_iff.mpr (range_coboundary_le_range_payoffDiff A X.property)))
  map_add' _ _ := Subtype.ext (map_add (payoffDiff A) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (payoffDiff A) _ _)

omit [DecidableEq N] in
/-- The ambient game space has one payoff for every player and profile. -/
theorem finrank_payoffSpace :
    finrank ℝ (PayoffSpace A ℝ) = Fintype.card N * ∏ i, Fintype.card (A i) := by
  classical
  rw [linearEquivFun.finrank_eq, Module.finrank_pi_fintype]
  simp [Fintype.card_pi, mul_comm]

/-- The player kernel has one dimension per choice of opponents' actions.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix A, eq. (A4). -/
theorem finrank_ker_playerDiff (i : N) [Nonempty (A i)] :
    finrank ℝ (playerDiff A i).ker = ∏ j ∈ Finset.univ.erase i, Fintype.card (A j) := by
  rw [← (playerKernelEquiv A i).finrank_eq, Module.finrank_pi, Fintype.card_pi]
  exact (Finset.prod_subtype (p := fun j => j ≠ i) _ (by simp) (fun j => Fintype.card (A j))).symm

/-- The constant one function spans the zero eigenspace, including when
there are no profiles and the span is trivial.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.3. -/
theorem ker_laplacian₀_eq_span :
    (laplacian₀ A).ker = Submodule.span ℝ {WithLp.toLp 2 (fun _ : ∀ i, A i => (1 : ℝ))} := by
  rw [ker_laplacian₀]
  ext φ
  rw [mem_ker_coboundary_iff, Submodule.mem_span_singleton]
  refine exists_congr fun c => ⟨fun h => ?_, fun h a => ?_⟩
  · ext a
    simp [h]
  · rw [← h]
    simp

variable [∀ i, Nonempty (A i)]

/-- Zero has multiplicity one for the scalar Laplacian: its kernel is
spanned by the constant function one.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.3. -/
theorem finrank_ker_laplacian₀ : finrank ℝ (laplacian₀ A).ker = 1 := by
  let e : PotentialSpace A := WithLp.toLp 2 fun _ => 1
  have he : e ≠ 0 := by
    intro h
    have h1 := congrArg (fun φ : PotentialSpace A => φ (Classical.arbitrary (∀ i, A i))) h
    exact one_ne_zero (show (1 : ℝ) = 0 from h1)
  rw [ker_laplacian₀_eq_span]
  exact finrank_span_singleton he

/-- Non-strategic games have one degree of freedom per player and opponents' profile.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Proposition 4.1(iii). -/
theorem finrank_nonStrategicSubspace :
    finrank ℝ (nonStrategicSubspace A) =
      ∑ i, ∏ j ∈ Finset.univ.erase i, Fintype.card (A j) := by
  rw [(nonStrategicEquivPlayerKernels A).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [finrank_ker_playerDiff]

/-- Normalization leaves one degree of freedom per profile, up to a constant
in the potential.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Proposition 4.1(i). -/
theorem finrank_normalizedPotentialSubspace_add_one :
    finrank ℝ (normalizedPotentialSubspace A) + 1 = ∏ i, Fintype.card (A i) := by
  have h := (coboundary A).finrank_range_add_finrank_ker
  rw [← ker_laplacian₀, finrank_ker_laplacian₀, finrank_euclideanSpace, Fintype.card_pi] at h
  rw [(normalizedPotentialEquivRange A).finrank_eq]
  exact h

/-- Dimension of the normalized potential summand.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Proposition 4.1(i). -/
theorem finrank_normalizedPotentialSubspace :
    finrank ℝ (normalizedPotentialSubspace A) = (∏ i, Fintype.card (A i)) - 1 := by
  rw [← finrank_normalizedPotentialSubspace_add_one, Nat.add_sub_cancel]

/-- The non-strategic and normalized potential dimensions add without overlap. -/
theorem finrank_potentialSubspace_add_one :
    finrank ℝ (potentialSubspace A) + 1 =
      (∏ i, Fintype.card (A i)) + ∑ i, ∏ j ∈ Finset.univ.erase i, Fintype.card (A j) := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (normalizedPotentialSubspace A) (nonStrategicSubspace A)
  rw [← potentialSubspace_eq_sup, (isOrtho_normalizedPotential_nonStrategic A).disjoint.eq_bot,
    finrank_bot, add_zero, finrank_nonStrategicSubspace] at he
  rw [he, add_right_comm, finrank_normalizedPotentialSubspace_add_one]

/-- Dimension of all exact potential games, including non-strategic payoffs.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.1, Corollary 5.1. -/
theorem finrank_potentialSubspace :
    finrank ℝ (potentialSubspace A) = (∏ i, Fintype.card (A i)) +
      (∑ i, ∏ j ∈ Finset.univ.erase i, Fintype.card (A j)) - 1 := by
  rw [← finrank_potentialSubspace_add_one, Nat.add_sub_cancel]

/-- Counting profiles on the left avoids natural-number subtraction and
includes the game with no players.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2, Theorem 5.4. -/
theorem finrank_harmonicSubspace_add_profiles :
    finrank ℝ (harmonicSubspace A) + (∏ i, Fintype.card (A i)) =
      Fintype.card N * (∏ i, Fintype.card (A i)) + 1 := by
  have hc : IsCompl (normalizedPotentialSubspace A) (harmonicSubspace A) := by
    rw [harmonicSubspace_eq_sup]
    refine ⟨Submodule.IsOrtho.disjoint (Submodule.isOrtho_sup_right.mpr
      ⟨isOrtho_normalizedPotential_normalizedHarmonic A,
       isOrtho_normalizedPotential_nonStrategic A⟩), codisjoint_iff.mpr ?_⟩
    rw [← sup_assoc, sup_hodge_subspaces]
  rw [← finrank_payoffSpace, ← Submodule.finrank_add_eq_of_isCompl hc,
    ← finrank_normalizedPotentialSubspace_add_one]
  omega

/-- Additive form of the normalized harmonic dimension for any finite player set.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Proposition 4.1(ii). -/
theorem finrank_normalizedHarmonicSubspace_add :
    finrank ℝ (normalizedHarmonicSubspace A) +
        (∑ i, ∏ j ∈ Finset.univ.erase i, Fintype.card (A j)) + (∏ i, Fintype.card (A i)) =
      Fintype.card N * (∏ i, Fintype.card (A i)) + 1 := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq
    (normalizedHarmonicSubspace A) (nonStrategicSubspace A)
  rw [← harmonicSubspace_eq_sup, (isOrtho_normalizedHarmonic_nonStrategic A).disjoint.eq_bot,
    finrank_bot, add_zero, finrank_nonStrategicSubspace] at he
  rw [← he, finrank_harmonicSubspace_add_profiles]

variable [Nonempty N]

/-- Dimension of all harmonic games, including non-strategic payoffs.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2, Theorem 5.4. -/
theorem finrank_harmonicSubspace :
    finrank ℝ (harmonicSubspace A) = (Fintype.card N - 1) * (∏ i, Fintype.card (A i)) + 1 := by
  have h := finrank_harmonicSubspace_add_profiles A
  have hc : 1 ≤ Fintype.card N := Fintype.card_pos
  rw [Nat.sub_mul, one_mul]
  have hle := Nat.mul_le_mul_right (∏ i, Fintype.card (A i)) hc
  rw [one_mul] at hle
  omega

/-- Dimension of the normalized harmonic summand. The final subtraction
takes place after adding one, so truncation does not affect the result.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Proposition 4.1(ii). -/
theorem finrank_normalizedHarmonicSubspace :
    finrank ℝ (normalizedHarmonicSubspace A) =
      (Fintype.card N - 1) * (∏ i, Fintype.card (A i)) + 1 -
        ∑ i, ∏ j ∈ Finset.univ.erase i, Fintype.card (A j) := by
  rw [← finrank_harmonicSubspace]
  have h := finrank_normalizedHarmonicSubspace_add A
  have h' := finrank_harmonicSubspace_add_profiles A
  omega

end

end GameTheoryLib.PayoffSpace
