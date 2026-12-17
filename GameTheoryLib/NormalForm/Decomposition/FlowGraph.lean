module

public import GameTheoryLib.NormalForm.Decomposition.PayoffSpace
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unilateral-deviation flow graph and coboundary operators

On a fixed finite family of nonempty action sets `A : N → Type*`, profiles form
the vertices of the unilateral-deviation graph, with directed edges connecting
profiles that differ in a single player's action. Skew-symmetric pairwise flows
`FlowSpace A` carry the player-normalized edge inner product of Candogan,
Menache, Ozdaglar, and Parrilo. The combinatorial gradient (coboundary) operator
`coboundary` is adjoint to `divergence`, and `payoffDiff` maps games to their
unilateral payoff-difference flows.
-/

namespace GameTheoryLib.PayoffSpace

@[expose] public section

open scoped RealInnerProductSpace

variable {N : Type*} {A : N → Type*}

/-! ### Unilateral-deviation graph and potential space -/

/-- Two profiles form a directed edge of the unilateral-deviation graph when
they differ in exactly one player's action.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §2. -/
def IsUnilateralEdge [DecidableEq N] (a b : ∀ i, A i) : Prop :=
  ∃ i : N, b = Function.update a i (b i) ∧ b i ≠ a i

/-- A unilateral edge uniquely determines the deviating player. -/
theorem IsUnilateralEdge.existsUnique_player [DecidableEq N] {a b : ∀ i, A i}
    (h : IsUnilateralEdge a b) :
    ∃! i : N, b = Function.update a i (b i) ∧ b i ≠ a i := by
  obtain ⟨i, hi, hne⟩ := h
  refine ⟨i, ⟨hi, hne⟩, ?_⟩
  rintro j ⟨hj, hjne⟩
  by_contra hji
  have := congrFun (hi.symm.trans hj) j
  simp [Function.update_of_ne hji] at this
  exact hjne this.symm

/-- The unilateral-deviation graph is symmetric. -/
theorem IsUnilateralEdge.symm [DecidableEq N] {a b : ∀ i, A i}
    (h : IsUnilateralEdge a b) : IsUnilateralEdge b a := by
  obtain ⟨i, hi, hne⟩ := h
  refine ⟨i, ?_, hne.symm⟩
  rw [hi, Function.update_idem, Function.update_eq_self]

/-- The unilateral-deviation graph has no self-loops. -/
theorem IsUnilateralEdge.irrefl [DecidableEq N] (a : ∀ i, A i) :
    ¬ IsUnilateralEdge a a := by
  rintro ⟨_, _, hne⟩
  exact hne rfl

/-- The space `C₀ = ℝ^A` of potential functions over profiles, carrying the
standard Euclidean inner product.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3. -/
abbrev PotentialSpace {N : Type*} (A : N → Type*) :=
  EuclideanSpace ℝ (∀ i, A i)

private theorem PotentialSpace.inner_eq_sum [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]
    (φ ψ : PotentialSpace A) :
    ⟪φ, ψ⟫ = ∑ a : ∀ i, A i, φ a * ψ a := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ### Skew-symmetric pairwise flows -/

/-- Skew-symmetric pairwise flows `C₁` on the unilateral-deviation graph of `A`.
The value `X a i b` represents the directed flow from profile `a` to
`Function.update a i b`; skew-symmetry automatically forces diagonal entries
`X a i (a i)` to vanish.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §§2–3. -/
structure FlowSpace [DecidableEq N] (A : N → Type*) where
  /-- Flow along player `i`'s unilateral deviation from `a` to `b`. -/
  toFun : (∀ j, A j) → (i : N) → A i → ℝ
  /-- Reversing a unilateral edge negates the flow. -/
  skew : ∀ (a : ∀ j, A j) (i : N) (b : A i),
    toFun (Function.update a i b) i (a i) = - toFun a i b

namespace FlowSpace

section Algebra

variable [DecidableEq N]

/-- View a skew-symmetric flow as a function of `(profile, player, action)`. -/
instance : CoeFun (FlowSpace A) (fun _ => (∀ j, A j) → (i : N) → A i → ℝ) :=
  ⟨FlowSpace.toFun⟩

/-- Two flows agree if they assign the same value to every unilateral deviation. -/
@[ext (iff := false)]
theorem ext {X Y : FlowSpace A} (h : ∀ a i b, X a i b = Y a i b) : X = Y := by
  cases X
  cases Y
  congr 1
  funext a i b
  exact h a i b

/-- Two flows are equal if and only if they agree on every unilateral deviation. -/
theorem ext_iff {X Y : FlowSpace A} : X = Y ↔ ∀ a i b, X a i b = Y a i b :=
  ⟨fun h _ _ _ => h ▸ rfl, ext⟩

/-- Skew-symmetry forces every self-loop flow `X a i (a i)` to vanish. -/
@[simp]
theorem apply_self (X : FlowSpace A) (a : ∀ j, A j) (i : N) : X a i (a i) = 0 := by
  have h := X.skew a i (a i)
  rw [Function.update_eq_self] at h
  linarith

/-- Zero pairwise flow. -/
instance : Zero (FlowSpace A) :=
  ⟨⟨fun _ _ _ => 0, fun _ _ _ => by simp⟩⟩

/-- Pointwise addition of pairwise flows. -/
instance : Add (FlowSpace A) :=
  ⟨fun X Y => ⟨fun a i b => X a i b + Y a i b, fun a i b => by
    rw [X.skew, Y.skew, neg_add]⟩⟩

/-- Pointwise negation of pairwise flows. -/
instance : Neg (FlowSpace A) :=
  ⟨fun X => ⟨fun a i b => - X a i b, fun a i b => by rw [X.skew]⟩⟩

/-- Pointwise subtraction of pairwise flows. -/
instance : Sub (FlowSpace A) :=
  ⟨fun X Y => ⟨fun a i b => X a i b - Y a i b, fun a i b => by
    rw [X.skew, Y.skew]; ring⟩⟩

/-- Pointwise real scalar multiplication on pairwise flows. -/
instance : SMul ℝ (FlowSpace A) :=
  ⟨fun r X => ⟨fun a i b => r * X a i b, fun a i b => by rw [X.skew, mul_neg]⟩⟩

@[simp]
theorem zero_apply (a : ∀ j, A j) (i : N) (b : A i) : (0 : FlowSpace A) a i b = 0 := rfl

@[simp]
theorem add_apply (X Y : FlowSpace A) (a : ∀ j, A j) (i : N) (b : A i) :
    (X + Y) a i b = X a i b + Y a i b := rfl

@[simp]
theorem neg_apply (X : FlowSpace A) (a : ∀ j, A j) (i : N) (b : A i) :
    (-X) a i b = - X a i b := rfl

@[simp]
theorem sub_apply (X Y : FlowSpace A) (a : ∀ j, A j) (i : N) (b : A i) :
    (X - Y) a i b = X a i b - Y a i b := rfl

@[simp]
theorem smul_apply (r : ℝ) (X : FlowSpace A) (a : ∀ j, A j) (i : N) (b : A i) :
    (r • X) a i b = r * X a i b := rfl

/-- Additive commutative group structure on pairwise flows, defined pointwise. -/
instance : AddCommGroup (FlowSpace A) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc X Y Z := by ext a i b; exact add_assoc _ _ _
  zero_add X := by ext a i b; exact zero_add _
  add_zero X := by ext a i b; exact add_zero _
  add_comm X Y := by ext a i b; exact add_comm _ _
  neg_add_cancel X := by ext a i b; exact neg_add_cancel _
  sub_eq_add_neg X Y := by ext a i b; exact sub_eq_add_neg _ _

/-- Real vector space structure on pairwise flows, defined pointwise. -/
instance : Module ℝ (FlowSpace A) where
  one_smul X := by ext a i b; exact one_mul _
  mul_smul r s X := by ext a i b; exact mul_assoc _ _ _
  smul_zero r := by ext a i b; exact mul_zero _
  smul_add r X Y := by ext a i b; exact mul_add _ _ _
  add_smul r s X := by ext a i b; exact add_mul _ _ _
  zero_smul X := by ext a i b; exact zero_mul _

/-- The linear embedding of `FlowSpace A` into raw edge functions. -/
private def toFunLinearMap : FlowSpace A →ₗ[ℝ] (∀ j, A j) → (i : N) → A i → ℝ where
  toFun X := X.toFun
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `FlowSpace A` is finite-dimensional over `ℝ` when players and actions are finite. -/
instance instFiniteDimensional [Finite N] [∀ i, Finite (A i)] :
    FiniteDimensional ℝ (FlowSpace A) := by
  have := Fintype.ofFinite N
  have := fun i => Fintype.ofFinite (A i)
  exact FiniteDimensional.of_injective (toFunLinearMap (A := A)) fun X Y h =>
    FlowSpace.ext fun a i b => congrFun (congrFun (congrFun h a) i) b

end Algebra

section InnerProduct

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]

/-- Player-normalized edge inner product core on `FlowSpace A`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
noncomputable instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ (FlowSpace A) where
  inner X Y := (1 / 2 : ℝ) * ∑ i : N, (Fintype.card (A i) : ℝ)⁻¹ *
    ∑ a : ∀ j, A j, ∑ b : A i, X a i b * Y a i b
  conj_inner_symm X Y := by
    simp only [conj_trivial]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => mul_comm _ _
  re_inner_nonneg X := by
    simp only [RCLike.re_to_real]
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _)
  definite X hX := by
    have hsum : ∑ i : N, (Fintype.card (A i) : ℝ)⁻¹ *
        ∑ a : ∀ j, A j, ∑ b : A i, X a i b * X a i b = 0 := by
      have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hX).resolve_left hhalf
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_self_nonneg _)] at hsum
    ext a i b
    have hi := hsum i (Finset.mem_univ i)
    have hcard : (Fintype.card (A i) : ℝ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have ha := (mul_eq_zero.mp hi).resolve_left hcard
    rw [Finset.sum_eq_zero_iff_of_nonneg fun a' _ =>
      Finset.sum_nonneg fun b' _ => mul_self_nonneg _] at ha
    have hb := ha a (Finset.mem_univ a)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun b' _ => mul_self_nonneg _] at hb
    exact mul_self_eq_zero.mp (hb b (Finset.mem_univ b))
  add_left X Y Z := by
    simp only [add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  smul_left X Y r := by
    simp only [conj_trivial, smul_apply]
    have h (i : N) :
        (Fintype.card (A i) : ℝ)⁻¹ * ∑ a : ∀ j, A j, ∑ b : A i, r * X a i b * Y a i b =
          r * ((Fintype.card (A i) : ℝ)⁻¹ *
            ∑ a : ∀ j, A j, ∑ b : A i, X a i b * Y a i b) := by
      simp only [mul_assoc, ← Finset.mul_sum]
      ring
    simp_rw [h, ← Finset.mul_sum]
    ring

/-- Normed additive group structure induced by the player-normalized flow inner product. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (FlowSpace A) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Real inner product space structure on skew-symmetric pairwise flows. -/
noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (FlowSpace A) :=
  InnerProductSpace.ofCore _

/-- Explicit formula for the player-normalized edge inner product on `FlowSpace A`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
theorem inner_eq_sum (X Y : FlowSpace A) :
    ⟪X, Y⟫ = (1 / 2 : ℝ) * ∑ i : N, (Fintype.card (A i) : ℝ)⁻¹ *
      ∑ a : ∀ j, A j, ∑ b : A i, X a i b * Y a i b := rfl

/-- Equivalent edge inner product summed strictly over non-trivial unilateral
edges `b ≠ a i` (since diagonal entries vanish by skew-symmetry). -/
theorem inner_eq_sum_ne [∀ i, DecidableEq (A i)] (X Y : FlowSpace A) :
    ⟪X, Y⟫ = (1 / 2 : ℝ) * ∑ i : N, (Fintype.card (A i) : ℝ)⁻¹ *
      ∑ a : ∀ j, A j, ∑ b ∈ Finset.univ.filter (· ≠ a i), X a i b * Y a i b := by
  rw [inner_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
  rw [hb, apply_self, zero_mul]

/-- `FlowSpace A` is complete as a finite-dimensional real inner product space. -/
instance instCompleteSpace : CompleteSpace (FlowSpace A) :=
  FiniteDimensional.completeSpace ℝ (FlowSpace A)

end InnerProduct

end FlowSpace

/-! ### Coboundary, divergence, and pairwise payoff-difference operators -/

section Operators

variable (A : N → Type*)

/-- The identical-interest game assigning the common potential `φ a` to every
player at profile `a`. -/
def identicalInterest : PotentialSpace A →ₗ[ℝ] PayoffSpace A ℝ where
  toFun φ := ofFun fun a _ => φ a
  map_add' _ _ := by ext a i; rfl
  map_smul' _ _ := by ext a i; rfl

@[simp]
theorem identicalInterest_apply (φ : PotentialSpace A) (a : ∀ j, A j) (i : N) :
    identicalInterest A φ a i = φ a := rfl

variable [DecidableEq N]

/-- The combinatorial gradient (coboundary) operator `δ₀ : C₀ → C₁` mapping a
potential function `φ` to its pairwise differences along unilateral edges.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3. -/
def coboundary : PotentialSpace A →ₗ[ℝ] FlowSpace A where
  toFun φ :=
    { toFun := fun a i b => φ (Function.update a i b) - φ a
      skew := fun a i b => by
        rw [Function.update_idem, Function.update_eq_self]
        ring }
  map_add' φ ψ := by
    ext a i b
    change (φ + ψ) (Function.update a i b) - (φ + ψ) a =
      (φ (Function.update a i b) - φ a) + (ψ (Function.update a i b) - ψ a)
    simp only [PiLp.add_apply]
    ring
  map_smul' r φ := by
    ext a i b
    change (r • φ) (Function.update a i b) - (r • φ) a =
      r * (φ (Function.update a i b) - φ a)
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

@[simp]
theorem coboundary_apply (φ : PotentialSpace A) (a : ∀ j, A j) (i : N) (b : A i) :
    coboundary A φ a i b = φ (Function.update a i b) - φ a := rfl

/-- The pairwise payoff-difference operator `D : PayoffSpace A ℝ → C₁` mapping a
game to its unilateral payoff differences.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3. -/
def payoffDiff : PayoffSpace A ℝ →ₗ[ℝ] FlowSpace A where
  toFun u :=
    { toFun := fun a i b => u (Function.update a i b) i - u a i
      skew := fun a i b => by
        rw [Function.update_idem, Function.update_eq_self]
        ring }
  map_add' u v := by
    ext a i b
    exact (sub_add_sub_comm (u (Function.update a i b) i) (u a i)
      (v (Function.update a i b) i) (v a i)).symm
  map_smul' r u := by
    ext a i b
    exact (mul_sub r (u (Function.update a i b) i) (u a i)).symm

@[simp]
theorem payoffDiff_apply (u : PayoffSpace A ℝ) (a : ∀ j, A j) (i : N) (b : A i) :
    payoffDiff A u a i b = u (Function.update a i b) i - u a i := rfl

private theorem payoffDiff_identicalInterest (φ : PotentialSpace A) :
    payoffDiff A (identicalInterest A φ) = coboundary A φ := by
  ext a i b
  rfl

/-- Every gradient flow `δ₀ φ` lies in the range of the payoff-difference operator `D`. -/
theorem range_coboundary_le_range_payoffDiff :
    LinearMap.range (coboundary A) ≤ LinearMap.range (payoffDiff A) := by
  rintro _ ⟨φ, rfl⟩
  exact ⟨identicalInterest A φ, payoffDiff_identicalInterest A φ⟩

variable [Fintype N] [∀ i, Fintype (A i)]

/-- The player-normalized divergence operator `δ₀* : C₁ → C₀`, measuring the net
weighted inflow into each profile `a`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §§3–4. -/
noncomputable def divergence : FlowSpace A →ₗ[ℝ] PotentialSpace A where
  toFun X := WithLp.toLp 2 fun a =>
    ∑ i : N, (Fintype.card (A i) : ℝ)⁻¹ * ∑ b : A i, X (Function.update a i b) i (a i)
  map_add' X Y := by
    ext a
    simp [Finset.sum_add_distrib, mul_add]
  map_smul' r X := by
    ext a
    simp only [FlowSpace.smul_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

@[simp]
theorem divergence_apply (X : FlowSpace A) (a : ∀ j, A j) :
    divergence A X a =
      ∑ i : N, (Fintype.card (A i) : ℝ)⁻¹ *
        ∑ b : A i, X (Function.update a i b) i (a i) := rfl

private theorem divergence_apply_eq_neg_sum (X : FlowSpace A) (a : ∀ j, A j) :
    divergence A X a =
      - ∑ i : N, (Fintype.card (A i) : ℝ)⁻¹ * ∑ b : A i, X a i b := by
  simp only [divergence_apply, X.skew, Finset.sum_neg_distrib, mul_neg]

/-- Equivalent divergence formula summed strictly over non-trivial neighbors `b ≠ a i`. -/
theorem divergence_apply_eq_sum_ne [∀ i, DecidableEq (A i)] (X : FlowSpace A) (a : ∀ j, A j) :
    divergence A X a =
      ∑ i : N, (Fintype.card (A i) : ℝ)⁻¹ *
        ∑ b ∈ Finset.univ.filter (· ≠ a i), X (Function.update a i b) i (a i) := by
  simp only [divergence_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hb
  rw [hb, Function.update_eq_self, FlowSpace.apply_self]

variable [∀ i, Nonempty (A i)]

/-- Adjointness relation `⟪δ₀ φ, X⟫ = ⟪φ, δ₀* X⟫` between coboundary and
divergence.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
theorem inner_coboundary_left (φ : PotentialSpace A) (X : FlowSpace A) :
    ⟪coboundary A φ, X⟫ = ⟪φ, divergence A X⟫ := by
  rw [FlowSpace.inner_eq_sum, PotentialSpace.inner_eq_sum]
  have hinner (i : N) :
      ∑ a : ∀ j, A j, ∑ b : A i, (φ (Function.update a i b) - φ a) * X a i b =
        2 * ∑ a : ∀ j, A j, φ a * ∑ b : A i, X (Function.update a i b) i (a i) := by
    have hsplit :
        ∑ a : ∀ j, A j, ∑ b : A i, (φ (Function.update a i b) - φ a) * X a i b =
          (∑ a : ∀ j, A j, ∑ b : A i, φ (Function.update a i b) * X a i b) -
            (∑ a : ∀ j, A j, ∑ b : A i, φ a * X a i b) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    have hfirst :
        ∑ a : ∀ j, A j, ∑ b : A i, φ (Function.update a i b) * X a i b =
          ∑ a : ∀ j, A j, ∑ b : A i, φ a * X (Function.update a i b) i (a i) := by
      simpa only [Function.update_idem, Function.update_eq_self, Function.update_self] using
        sum_update_swap (A := A) i (fun a b => φ a * X (Function.update a i b) i (a i))
    have hsecond :
        - ∑ a : ∀ j, A j, ∑ b : A i, φ a * X a i b =
          ∑ a : ∀ j, A j, ∑ b : A i, φ a * X (Function.update a i b) i (a i) := by
      simp only [← Finset.sum_neg_distrib, ← mul_neg, ← X.skew]
    rw [hsplit, sub_eq_add_neg, hfirst, hsecond, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  simp_rw [coboundary_apply, hinner]
  calc
    (1 / 2 : ℝ) * ∑ i : N, (Fintype.card (A i) : ℝ)⁻¹ *
        (2 * ∑ a : ∀ j, A j, φ a * ∑ b : A i, X (Function.update a i b) i (a i))
      = ∑ i : N, (Fintype.card (A i) : ℝ)⁻¹ *
          ∑ a : ∀ j, A j, φ a * ∑ b : A i, X (Function.update a i b) i (a i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = ∑ i : N, ∑ a : ∀ j, A j,
          φ a * ((Fintype.card (A i) : ℝ)⁻¹ *
            ∑ b : A i, X (Function.update a i b) i (a i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = ∑ a : ∀ j, A j, φ a * divergence A X a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [divergence_apply, Finset.mul_sum]

/-- `divergence A` is the Hilbert-space adjoint of `coboundary A`. -/
theorem adjoint_coboundary : (coboundary A).adjoint = divergence A := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro X φ
  calc
    ⟪divergence A X, φ⟫ = ⟪φ, divergence A X⟫ := real_inner_comm _ _
    _ = ⟪coboundary A φ, X⟫ := (inner_coboundary_left A φ X).symm
    _ = ⟪X, coboundary A φ⟫ := real_inner_comm _ _

/-- The orthogonal complement of gradient flows `im(δ₀)` is precisely the space
of divergence-free flows `ker(δ₀*)`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
theorem orthogonal_range_coboundary :
    (LinearMap.range (coboundary A))ᗮ = LinearMap.ker (divergence A) := by
  rw [LinearMap.orthogonal_range, adjoint_coboundary]

end Operators

end

end GameTheoryLib.PayoffSpace
