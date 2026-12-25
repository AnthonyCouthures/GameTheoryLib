module

public import GameTheoryLib.NormalForm.Decomposition.FlowGraph
public import GameTheoryLib.NormalForm.Potential.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Potential, harmonic, and non-strategic game subspaces

Inside `PayoffSpace A ℝ`, the non-strategic subspace `𝒩 = ker D` consists of
games whose payoffs do not depend on a player's own action. Its orthogonal
projection is own-action averaging (`nonStrategicProj`), and on `𝒩ᗮ` the
payoff-difference operator `D` is a linear isometry into `FlowSpace A`.
This module characterizes normalized potential games `𝒫_norm`, exact potential
games `𝒫 = 𝒫_norm ⊔ 𝒩`, normalized harmonic games `ℋ_norm`, and harmonic games
`ℋ = ℋ_norm ⊔ 𝒩`, without depending on mixed strategies.
-/

namespace GameTheoryLib.PayoffSpace

@[expose] public section

open scoped RealInnerProductSpace

variable {N : Type*} (A : N → Type*)

/-! ### Subspace definitions -/

section Subspaces

variable [DecidableEq N]

/-- Non-strategic games `𝒩 = ker D`: each player's payoff is independent of
their own action, leaving every unilateral payoff difference zero.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
def nonStrategicSubspace : Submodule ℝ (PayoffSpace A ℝ) :=
  LinearMap.ker (payoffDiff A)

/-- A game is non-strategic if and only if unilateral deviations leave the
deviating player's payoff unchanged. -/
theorem mem_nonStrategicSubspace_iff {u : PayoffSpace A ℝ} :
    u ∈ nonStrategicSubspace A ↔
      ∀ (a : ∀ i, A i) (i : N) (b : A i), u (Function.update a i b) i = u a i := by
  simp only [nonStrategicSubspace, LinearMap.mem_ker, FlowSpace.ext_iff,
    payoffDiff_apply, FlowSpace.zero_apply, sub_eq_zero]

/-- Exact potential games `𝒫 = D⁻¹(im δ₀)` inside `PayoffSpace A ℝ`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
def potentialSubspace : Submodule ℝ (PayoffSpace A ℝ) :=
  (LinearMap.range (coboundary A)).comap (payoffDiff A)

/-- Membership in `potentialSubspace A` coincides with `IsExactPotentialGame`
for the induced strategic game `StrategicGame.ofPayoff A u`. -/
theorem mem_potentialSubspace_iff_isExactPotentialGame {u : PayoffSpace A ℝ} :
    u ∈ potentialSubspace A ↔ (StrategicGame.ofPayoff A u).IsExactPotentialGame := by
  simp only [potentialSubspace, Submodule.mem_comap, LinearMap.mem_range,
    StrategicGame.IsExactPotentialGame, StrategicGame.IsExactPotential]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨fun a => φ a, fun a i b => ?_⟩
    exact congrArg (fun X : FlowSpace A => X a i b) hφ
  · rintro ⟨Φ, hΦ⟩
    refine ⟨WithLp.toLp 2 Φ, ?_⟩
    ext a i b
    exact hΦ a i b

variable [Fintype N] [∀ i, Fintype (A i)]

/-- Normalized potential games `𝒫_norm = 𝒩ᗮ ∩ 𝒫`, consisting of exact potential
games whose payoffs sum to zero over each player's own action set.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
noncomputable def normalizedPotentialSubspace : Submodule ℝ (PayoffSpace A ℝ) :=
  (nonStrategicSubspace A)ᗮ ⊓ potentialSubspace A

/-- Harmonic games `ℋ = ker(δ₀* ∘ D)`, whose unilateral payoff-difference flows
are divergence-free at every profile.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
noncomputable def harmonicSubspace : Submodule ℝ (PayoffSpace A ℝ) :=
  (LinearMap.ker (divergence A)).comap (payoffDiff A)

/-- A game is harmonic if and only if its payoff-difference flow has zero divergence. -/
theorem mem_harmonicSubspace_iff {u : PayoffSpace A ℝ} :
    u ∈ harmonicSubspace A ↔ divergence A (payoffDiff A u) = 0 :=
  Iff.rfl

/-- Normalized harmonic games `ℋ_norm = 𝒩ᗮ ∩ ℋ`, consisting of normalized games
with divergence-free unilateral payoff flows.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
noncomputable def normalizedHarmonicSubspace : Submodule ℝ (PayoffSpace A ℝ) :=
  (nonStrategicSubspace A)ᗮ ⊓ harmonicSubspace A

end Subspaces

/-! ### Non-strategic projection, isometry on `𝒩ᗮ`, and divergence identity -/

section Isometry

variable [DecidableEq N] [∀ i, Fintype (A i)]

/-- Own-action averaging operator `Π_𝒩`: replaces player `i`'s payoff at `a`
with its uniform average over all actions `b : A i`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
noncomputable def nonStrategicProj : PayoffSpace A ℝ →ₗ[ℝ] PayoffSpace A ℝ where
  toFun u := ofFun fun a i =>
    (Fintype.card (A i) : ℝ)⁻¹ * ∑ b : A i, u (Function.update a i b) i
  map_add' u v := by
    ext a i
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' r u := by
    ext a i
    simp only [ofFun_apply, smul_apply, RingHom.id_apply, ← Finset.mul_sum]
    ring

@[simp]
theorem nonStrategicProj_apply (u : PayoffSpace A ℝ) (a : ∀ i, A i) (i : N) :
    nonStrategicProj A u a i =
      (Fintype.card (A i) : ℝ)⁻¹ * ∑ b : A i, u (Function.update a i b) i := rfl

/-- Own-action averaging always produces a non-strategic game. -/
theorem nonStrategicProj_mem (u : PayoffSpace A ℝ) :
    nonStrategicProj A u ∈ nonStrategicSubspace A := by
  rw [mem_nonStrategicSubspace_iff]
  intro a i b
  simp only [nonStrategicProj_apply, Function.update_idem]

/-- Subtracting the own-action average leaves unilateral payoff differences unchanged. -/
theorem payoffDiff_sub_nonStrategicProj (u : PayoffSpace A ℝ) :
    payoffDiff A (u - nonStrategicProj A u) = payoffDiff A u := by
  rw [map_sub, LinearMap.mem_ker.mp (nonStrategicProj_mem A u), sub_zero]

variable [Fintype N]

private theorem mem_orthogonal_of_sum_eq_zero {u : PayoffSpace A ℝ}
    (hu : ∀ (a : ∀ j, A j) (i : N), ∑ b : A i, u (Function.update a i b) i = 0) :
    u ∈ (nonStrategicSubspace A)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro n hn
  rw [mem_nonStrategicSubspace_iff] at hn
  rw [inner_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  calc
    (Fintype.card (A i) : ℝ) * ∑ a, n a i * u a i =
        ∑ a, ∑ _b : A i, n a i * u a i := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    _ = ∑ a, ∑ b : A i, n (Function.update a i b) i * u (Function.update a i b) i :=
      (sum_update_swap (A := A) i (fun a _ => n a i * u a i)).symm
    _ = 0 := by simp_rw [hn, ← Finset.mul_sum, hu, mul_zero, Finset.sum_const_zero]

/-- Subtracting the own-action average yields a normalized game in `𝒩ᗮ`. -/
theorem sub_nonStrategicProj_mem_orthogonal (u : PayoffSpace A ℝ) :
    u - nonStrategicProj A u ∈ (nonStrategicSubspace A)ᗮ := by
  apply mem_orthogonal_of_sum_eq_zero
  intro a i
  have : Nonempty (A i) := ⟨a i⟩
  have hcard : (Fintype.card (A i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [sub_apply, nonStrategicProj_apply, Function.update_idem,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]

/-- The orthogonal projection onto `𝒩` equals the own-action averaging map `Π_𝒩`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
theorem starProjection_nonStrategicSubspace (u : PayoffSpace A ℝ) :
    (nonStrategicSubspace A).starProjection u = nonStrategicProj A u :=
  Submodule.eq_starProjection_of_mem_orthogonal (nonStrategicProj_mem A u)
    (sub_nonStrategicProj_mem_orthogonal A u)

private theorem nonStrategicProj_eq_zero_of_mem_orthogonal {u : PayoffSpace A ℝ}
    (hu : u ∈ (nonStrategicSubspace A)ᗮ) : nonStrategicProj A u = 0 := by
  rw [← starProjection_nonStrategicSubspace]
  exact (nonStrategicSubspace A).starProjection_apply_eq_zero_iff.mpr hu

/-- A game lies in `𝒩ᗮ` if and only if each player's own-action sum vanishes
for every choice of opponents' actions.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4, Lemma 4.5. -/
theorem mem_orthogonal_nonStrategicSubspace_iff {u : PayoffSpace A ℝ} :
    u ∈ (nonStrategicSubspace A)ᗮ ↔
      ∀ (a : ∀ j, A j) (i : N), ∑ b : A i, u (Function.update a i b) i = 0 := by
  refine ⟨fun hu a i => ?_, mem_orthogonal_of_sum_eq_zero A⟩
  have : Nonempty (A i) := ⟨a i⟩
  have h := congrArg (fun v : PayoffSpace A ℝ => v a i)
    (nonStrategicProj_eq_zero_of_mem_orthogonal A hu)
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- Exact potential games split as `𝒫 = 𝒫_norm ⊔ 𝒩`. -/
theorem potentialSubspace_eq_sup :
    potentialSubspace A = normalizedPotentialSubspace A ⊔ nonStrategicSubspace A := by
  apply le_antisymm
  · intro u hu
    rw [Submodule.mem_sup]
    refine ⟨u - nonStrategicProj A u, ?_, nonStrategicProj A u, nonStrategicProj_mem A u,
      sub_add_cancel _ _⟩
    refine ⟨sub_nonStrategicProj_mem_orthogonal A u, ?_⟩
    change payoffDiff A (u - nonStrategicProj A u) ∈ LinearMap.range (coboundary A)
    rw [payoffDiff_sub_nonStrategicProj]
    exact hu
  · refine sup_le inf_le_right ?_
    intro n hn
    change payoffDiff A n ∈ LinearMap.range (coboundary A)
    rw [LinearMap.mem_ker.mp hn]
    exact Submodule.zero_mem _

/-- Harmonic games split as `ℋ = ℋ_norm ⊔ 𝒩`. -/
theorem harmonicSubspace_eq_sup :
    harmonicSubspace A = normalizedHarmonicSubspace A ⊔ nonStrategicSubspace A := by
  apply le_antisymm
  · intro u hu
    rw [Submodule.mem_sup]
    refine ⟨u - nonStrategicProj A u, ?_, nonStrategicProj A u, nonStrategicProj_mem A u,
      sub_add_cancel _ _⟩
    refine ⟨sub_nonStrategicProj_mem_orthogonal A u, ?_⟩
    change divergence A (payoffDiff A (u - nonStrategicProj A u)) = 0
    rw [payoffDiff_sub_nonStrategicProj]
    exact hu
  · refine sup_le inf_le_right ?_
    intro n hn
    change divergence A (payoffDiff A n) = 0
    rw [LinearMap.mem_ker.mp hn, map_zero]

/-- The payoff-difference operator preserves the inner product whenever the
second game is normalized. The first game's non-strategic part contributes zero.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §6, Theorem 6.1. -/
theorem inner_payoffDiff_of_mem_orthogonal (u : PayoffSpace A ℝ) {v : PayoffSpace A ℝ}
    (hv : v ∈ (nonStrategicSubspace A)ᗮ) :
    ⟪payoffDiff A u, payoffDiff A v⟫ = ⟪u, v⟫ := by
  rw [mem_orthogonal_nonStrategicSubspace_iff] at hv
  rw [FlowSpace.inner_eq_sum, inner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [payoffDiff_apply A u]
  rw [sum_diff_mul_flow A (payoffDiff A v) i (fun a => u a i)]
  simp only [payoffDiff_apply, Function.update_idem, Function.update_eq_self,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hv, sub_zero]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0),
    one_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- The payoff-difference operator restricted to normalized games `𝒩ᗮ`, bundled
as a `LinearIsometry` into `FlowSpace A`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4, Theorem 4.1. -/
noncomputable def payoffDiffIsometry :
    (nonStrategicSubspace A)ᗮ →ₗᵢ[ℝ] FlowSpace A :=
  ((payoffDiff A).comp (nonStrategicSubspace A)ᗮ.subtype).isometryOfInner
    fun u v => inner_payoffDiff_of_mem_orthogonal A u.val v.property

/-- The isometric isomorphism `𝒩ᗮ ≃ₗᵢ[ℝ] im(D)` induced by `payoffDiff A`. -/
noncomputable def payoffDiffEquiv :
    (nonStrategicSubspace A)ᗮ ≃ₗᵢ[ℝ] LinearMap.range (payoffDiff A) :=
  ((payoffDiff A).kerComplementEquivRange
    (nonStrategicSubspace A).isCompl_orthogonal.symm).isometryOfInner
      fun u v => inner_payoffDiff_of_mem_orthogonal A u.val v.property

@[simp]
theorem payoffDiffEquiv_apply (u : (nonStrategicSubspace A)ᗮ) :
    (payoffDiffEquiv A u : FlowSpace A) = payoffDiff A u.val := rfl

/-- Net inflow is the action-count weighted sum of centered payoffs. -/
theorem divergence_payoffDiff_apply (u : PayoffSpace A ℝ) (a : ∀ i, A i) :
    divergence A (payoffDiff A u) a =
      ∑ i, (Fintype.card (A i) : ℝ) * (u a i - nonStrategicProj A u a i) := by
  rw [divergence_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Nonempty (A i) := ⟨a i⟩
  have hcard : (Fintype.card (A i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [payoffDiff_apply, Function.update_idem, Function.update_eq_self,
    nonStrategicProj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]

/-- For a normalized game `u ∈ 𝒩ᗮ`, the divergence of `D u` at profile `a` is
the action-count weighted sum of all players' payoffs at `a`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5, Theorem 5.6. -/
theorem divergence_payoffDiff_of_mem_orthogonal {u : PayoffSpace A ℝ}
    (hu : u ∈ (nonStrategicSubspace A)ᗮ) (a : ∀ i, A i) :
    divergence A (payoffDiff A u) a = ∑ i, (Fintype.card (A i) : ℝ) * u a i := by
  rw [divergence_payoffDiff_apply, nonStrategicProj_eq_zero_of_mem_orthogonal A hu]
  simp

/-- A game lies in `ℋ_norm` if and only if it is normalized (`u ∈ 𝒩ᗮ`) and
the action-count weighted sum of payoffs vanishes at every profile.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5, Theorem 5.6. -/
theorem mem_normalizedHarmonicSubspace_iff_sum_eq_zero {u : PayoffSpace A ℝ} :
    u ∈ normalizedHarmonicSubspace A ↔
      u ∈ (nonStrategicSubspace A)ᗮ ∧ ∀ a, ∑ i, (Fintype.card (A i) : ℝ) * u a i = 0 := by
  constructor
  · rintro ⟨hu, hharm⟩
    refine ⟨hu, fun a => ?_⟩
    have hdiv : divergence A (payoffDiff A u) = 0 := hharm
    rw [← divergence_payoffDiff_of_mem_orthogonal A hu a, hdiv]
    rfl
  · rintro ⟨hu, hsum⟩
    refine ⟨hu, ?_⟩
    change divergence A (payoffDiff A u) = 0
    ext a
    rw [divergence_payoffDiff_of_mem_orthogonal A hu a, hsum a]
    rfl

/-! ### Normalized representatives -/

/-- Each game has a unique normalized representative with the same unilateral
differences. It is obtained by subtracting the own-action averages.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Lemma 4.6. -/
theorem existsUnique_normalized_of_payoffDiff (u : PayoffSpace A ℝ) :
    ∃! v : PayoffSpace A ℝ, payoffDiff A v = payoffDiff A u ∧ v ∈ (nonStrategicSubspace A)ᗮ := by
  refine ⟨u - nonStrategicProj A u, ⟨payoffDiff_sub_nonStrategicProj A u,
    sub_nonStrategicProj_mem_orthogonal A u⟩, ?_⟩
  rintro v ⟨he, hv⟩
  have h : payoffDiffEquiv A ⟨v, hv⟩ =
      payoffDiffEquiv A ⟨u - nonStrategicProj A u, sub_nonStrategicProj_mem_orthogonal A u⟩ :=
    Subtype.ext (he.trans (payoffDiff_sub_nonStrategicProj A u).symm)
  exact congrArg Subtype.val ((payoffDiffEquiv A).injective h)

/-- Harmonicity is equivalent to zero total payoff loss over unilateral
deviations from each profile. This test applies before normalization.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2, Theorem 5.3. -/
theorem mem_harmonicSubspace_iff_sum_sub_eq_zero {u : PayoffSpace A ℝ} :
    u ∈ harmonicSubspace A ↔
      ∀ a, ∑ i, ∑ b : A i, (u a i - u (Function.update a i b) i) = 0 := by
  rw [mem_harmonicSubspace_iff]
  have h (a : ∀ i, A i) : divergence A (payoffDiff A u) a =
      ∑ i, ∑ b : A i, (u a i - u (Function.update a i b) i) := by
    simp only [divergence_apply, payoffDiff_apply, Function.update_idem, Function.update_eq_self]
  simp_rw [← h]
  exact ⟨fun he a => by rw [he]; rfl, fun he => by ext a; exact he a⟩

/-- With equally many actions per player, a normalized game is harmonic
exactly when the payoffs sum to zero at each profile.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2, Theorem 5.6. -/
theorem mem_normalizedHarmonicSubspace_iff_of_card_eq {h : ℕ}
    (hc : ∀ i, Fintype.card (A i) = h) {u : PayoffSpace A ℝ} :
    u ∈ normalizedHarmonicSubspace A ↔
      u ∈ (nonStrategicSubspace A)ᗮ ∧ ∀ a, ∑ i, u a i = 0 := by
  rw [mem_normalizedHarmonicSubspace_iff_sum_eq_zero]
  simp_rw [hc, ← Finset.mul_sum]
  refine and_congr_right fun _ => forall_congr' fun a => ?_
  rcases isEmpty_or_nonempty N with hN | ⟨⟨i⟩⟩
  · simp
  · have : Nonempty (A i) := ⟨a i⟩
    rw [← hc i, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end Isometry

end

end GameTheoryLib.PayoffSpace
