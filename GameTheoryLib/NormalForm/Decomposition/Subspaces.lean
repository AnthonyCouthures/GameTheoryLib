module

public import GameTheoryLib.NormalForm.Decomposition.FlowGraph
public import GameTheoryLib.NormalForm.Potential.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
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

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]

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
    simp only [ofFun_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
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

variable [∀ i, Nonempty (A i)]

/-- A game lies in `𝒩ᗮ` (normalized games) if and only if each player's payoff
sums to zero over their own action set for every choice of opponents' actions.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4, Theorem 4.1. -/
theorem mem_orthogonal_nonStrategicSubspace_iff {u : PayoffSpace A ℝ} :
    u ∈ (nonStrategicSubspace A)ᗮ ↔
      ∀ (a : ∀ j, A j) (i : N), ∑ b : A i, u (Function.update a i b) i = 0 := by
  classical
  rw [Submodule.mem_orthogonal]
  constructor
  · intro hu a₀ i₀
    let n : PayoffSpace A ℝ := ofFun fun a i =>
      if i = i₀ ∧ ∀ j, j ≠ i₀ → a j = a₀ j then 1 else 0
    have hn : n ∈ nonStrategicSubspace A := by
      rw [mem_nonStrategicSubspace_iff]
      intro a i b
      simp only [n, ofFun_apply]
      by_cases hi : i = i₀
      · subst hi
        have hiff : (∀ j, j ≠ i → Function.update a i b j = a₀ j) ↔
            (∀ j, j ≠ i → a j = a₀ j) :=
          forall_congr' fun j => imp_congr_right fun hji => by
            rw [Function.update_of_ne hji]
        simp only [true_and, hiff]
      · simp [hi]
    have hinner := hu n hn
    rw [inner_eq_sum] at hinner
    have hsum :
        ∑ a : ∀ j, A j, ∑ i : N, n a i * u a i =
          ∑ b : A i₀, u (Function.update a₀ i₀ b) i₀ := by
      have h1 :
          ∑ a : ∀ j, A j, ∑ i : N, n a i * u a i =
            ∑ a ∈ Finset.univ.filter (fun a : ∀ j, A j => ∀ j, j ≠ i₀ → a j = a₀ j),
              u a i₀ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single i₀]
        · simp only [n, ofFun_apply, true_and]
          split_ifs <;> simp
        · intro i _ hi
          simp [n, hi]
        · intro h; exact (h (Finset.mem_univ i₀)).elim
      rw [h1]
      symm
      refine Finset.sum_nbij (fun b : A i₀ => Function.update a₀ i₀ b) ?_ ?_ ?_ ?_
      · intro b _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro j hji
        exact Function.update_of_ne hji b a₀
      · intro b₁ _ b₂ _ heq
        have h := congrFun heq i₀
        simpa only [Function.update_self] using h
      · intro a ha
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        refine ⟨a i₀, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
        funext j
        dsimp only
        by_cases hj : j = i₀
        · subst hj; simp
        · rw [Function.update_of_ne hj, ha j hj]
      · intro _ _; rfl
    exact hsum.symm.trans hinner
  · intro hu n hn
    rw [mem_nonStrategicSubspace_iff] at hn
    rw [inner_eq_sum, Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hcard : (Fintype.card (A i) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hmul : (Fintype.card (A i) : ℝ) * ∑ a : ∀ j, A j, n a i * u a i = 0 := by
      calc
        (Fintype.card (A i) : ℝ) * ∑ a : ∀ j, A j, n a i * u a i
          = ∑ a : ∀ j, A j, ∑ _b : A i, n a i * u a i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ a : ∀ j, A j, ∑ b : A i,
              n (Function.update a i b) i * u (Function.update a i b) i :=
            (sum_update_swap (A := A) i (fun a _ => n a i * u a i)).symm
        _ = ∑ a : ∀ j, A j, n a i * ∑ b : A i, u (Function.update a i b) i := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hn a i b]
        _ = 0 := by
            simp [hu]
    exact (mul_eq_zero.mp hmul).resolve_left hcard

private theorem nonStrategicProj_eq_zero_of_mem_orthogonal {u : PayoffSpace A ℝ}
    (hu : u ∈ (nonStrategicSubspace A)ᗮ) : nonStrategicProj A u = 0 := by
  rw [mem_orthogonal_nonStrategicSubspace_iff] at hu
  ext a i
  simp [nonStrategicProj_apply, hu a i]

/-- Subtracting the own-action average yields a normalized game in `𝒩ᗮ`. -/
theorem sub_nonStrategicProj_mem_orthogonal (u : PayoffSpace A ℝ) :
    u - nonStrategicProj A u ∈ (nonStrategicSubspace A)ᗮ := by
  rw [mem_orthogonal_nonStrategicSubspace_iff]
  intro a i
  have hcard : (Fintype.card (A i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [PiLp.sub_apply, nonStrategicProj_apply, Function.update_idem,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]

/-- The orthogonal projection onto `𝒩` equals the own-action averaging map `Π_𝒩`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
theorem starProjection_nonStrategicSubspace (u : PayoffSpace A ℝ) :
    (nonStrategicSubspace A).starProjection u = nonStrategicProj A u := by
  have hdecomp : u = nonStrategicProj A u + (u - nonStrategicProj A u) :=
    (add_sub_cancel _ _).symm
  conv_lhs => rw [hdecomp]
  rw [map_add,
    Submodule.starProjection_eq_self_iff.mpr (nonStrategicProj_mem A u),
    (nonStrategicSubspace A).starProjection_apply_eq_zero_iff.mpr
      (sub_nonStrategicProj_mem_orthogonal A u),
    add_zero]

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

/-- On normalized games `𝒩ᗮ`, the payoff-difference operator `D` preserves the
inner product: `⟪D u, D v⟫ = ⟪u, v⟫`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4, Theorem 4.1. -/
theorem inner_payoffDiff_of_mem_orthogonal {u v : PayoffSpace A ℝ}
    (hu : u ∈ (nonStrategicSubspace A)ᗮ) (hv : v ∈ (nonStrategicSubspace A)ᗮ) :
    ⟪payoffDiff A u, payoffDiff A v⟫ = ⟪u, v⟫ := by
  rw [mem_orthogonal_nonStrategicSubspace_iff] at hu hv
  rw [FlowSpace.inner_eq_sum, inner_eq_sum]
  have hterm (i : N) :
      ∑ a : ∀ j, A j, ∑ b : A i,
          (u (Function.update a i b) i - u a i) * (v (Function.update a i b) i - v a i) =
        2 * (Fintype.card (A i) : ℝ) * ∑ a : ∀ j, A j, u a i * v a i := by
    have hexpand :
        ∑ a : ∀ j, A j, ∑ b : A i,
            (u (Function.update a i b) i - u a i) * (v (Function.update a i b) i - v a i) =
          (∑ a : ∀ j, A j, ∑ b : A i,
            u (Function.update a i b) i * v (Function.update a i b) i) -
          (∑ a : ∀ j, A j, ∑ b : A i, u (Function.update a i b) i * v a i) -
          (∑ a : ∀ j, A j, ∑ b : A i, u a i * v (Function.update a i b) i) +
          (∑ a : ∀ j, A j, ∑ _b : A i, u a i * v a i) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    have h1 :
        ∑ a : ∀ j, A j, ∑ b : A i, u (Function.update a i b) i * v (Function.update a i b) i =
          (Fintype.card (A i) : ℝ) * ∑ a : ∀ j, A j, u a i * v a i := by
      rw [sum_update_swap (A := A) i (fun a _ => u a i * v a i)]
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h2 : ∑ a : ∀ j, A j, ∑ b : A i, u (Function.update a i b) i * v a i = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_mul, hu a i, zero_mul]
    have h3 : ∑ a : ∀ j, A j, ∑ b : A i, u a i * v (Function.update a i b) i = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.mul_sum, hv a i, mul_zero]
    have h4 :
        ∑ a : ∀ j, A j, ∑ _b : A i, u a i * v a i =
          (Fintype.card (A i) : ℝ) * ∑ a : ∀ j, A j, u a i * v a i := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    rw [hexpand, h1, h2, h3, h4]
    ring
  simp_rw [payoffDiff_apply, hterm]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcard : (Fintype.card (A i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    (1 / 2 : ℝ) * ((Fintype.card (A i) : ℝ)⁻¹ *
        (2 * (Fintype.card (A i) : ℝ) * ∑ a : ∀ j, A j, u a i * v a i))
      = ((Fintype.card (A i) : ℝ)⁻¹ * (Fintype.card (A i) : ℝ)) *
          ∑ a : ∀ j, A j, u a i * v a i := by ring
    _ = ∑ a : ∀ j, A j, u a i * v a i := by rw [inv_mul_cancel₀ hcard, one_mul]

/-- The payoff-difference operator restricted to normalized games `𝒩ᗮ`, bundled
as a `LinearIsometry` into `FlowSpace A`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4, Theorem 4.1. -/
noncomputable def payoffDiffIsometry :
    (nonStrategicSubspace A)ᗮ →ₗᵢ[ℝ] FlowSpace A where
  toLinearMap := (payoffDiff A).comp (nonStrategicSubspace A)ᗮ.subtype
  norm_map' u := by
    change ‖payoffDiff A u.val‖ = ‖u‖
    have hsq : ‖payoffDiff A u.val‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact inner_payoffDiff_of_mem_orthogonal A u.property u.property
    nlinarith [norm_nonneg (payoffDiff A u.val), norm_nonneg u]

/-- The isometric isomorphism `𝒩ᗮ ≃ₗᵢ[ℝ] im(D)` induced by `payoffDiff A`. -/
noncomputable def payoffDiffEquiv :
    (nonStrategicSubspace A)ᗮ ≃ₗᵢ[ℝ] LinearMap.range (payoffDiff A) :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (payoffDiff A).rangeRestrict.comp (nonStrategicSubspace A)ᗮ.subtype
      norm_map' := fun u => (payoffDiffIsometry A).norm_map' u }
    (fun ⟨_, u, hu⟩ =>
      ⟨⟨u - nonStrategicProj A u, sub_nonStrategicProj_mem_orthogonal A u⟩,
        Subtype.ext (by
          change payoffDiff A (u - nonStrategicProj A u) = _
          rw [payoffDiff_sub_nonStrategicProj, hu])⟩)

@[simp]
theorem payoffDiffEquiv_apply (u : (nonStrategicSubspace A)ᗮ) :
    (payoffDiffEquiv A u : FlowSpace A) = payoffDiff A u.val := rfl

/-- The divergence of `D u` at profile `a` equals the sum over players of their
centered payoffs `u a i - (Π_𝒩 u) a i`. -/
theorem divergence_payoffDiff_apply (u : PayoffSpace A ℝ) (a : ∀ i, A i) :
    divergence A (payoffDiff A u) a = ∑ i : N, (u a i - nonStrategicProj A u a i) := by
  rw [divergence_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcard : (Fintype.card (A i) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [payoffDiff_apply, Function.update_idem, Function.update_eq_self,
    nonStrategicProj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_sub]
  rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- For a normalized game `u ∈ 𝒩ᗮ`, the divergence of `D u` at profile `a` is
simply the sum of all players' payoffs at `a`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4, Theorem 4.1. -/
theorem divergence_payoffDiff_of_mem_orthogonal {u : PayoffSpace A ℝ}
    (hu : u ∈ (nonStrategicSubspace A)ᗮ) (a : ∀ i, A i) :
    divergence A (payoffDiff A u) a = ∑ i : N, u a i := by
  rw [divergence_payoffDiff_apply, nonStrategicProj_eq_zero_of_mem_orthogonal A hu]
  simp

/-- A game lies in `ℋ_norm` if and only if it is normalized (`u ∈ 𝒩ᗮ`) and
zero-sum across players (`∑ i, u a i = 0` at every profile `a`).

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4, Theorem 4.1. -/
theorem mem_normalizedHarmonicSubspace_iff_sum_eq_zero {u : PayoffSpace A ℝ} :
    u ∈ normalizedHarmonicSubspace A ↔
      u ∈ (nonStrategicSubspace A)ᗮ ∧ ∀ a : ∀ i, A i, ∑ i : N, u a i = 0 := by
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

end Isometry

end

end GameTheoryLib.PayoffSpace
