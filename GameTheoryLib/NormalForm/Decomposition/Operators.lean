module

public import GameTheoryLib.NormalForm.Decomposition.Helmholtz
public import GameTheoryLib.NormalForm.Decomposition.Hodge

import Mathlib.Tactic.Ring

/-!
# Player operators and explicit Hodge components

The edge coordinates split by deviator. Each player gradient has its own
complete-graph Laplacian on each fiber of the opponents' actions. The
pseudoinverse reassembles from those blocks in both payoff geometries:
the ordinary product of profile spaces in §4.1 and the action-count
weighted `PayoffSpace` in §6 of [CMOP11].
-/

namespace GameTheoryLib.PayoffSpace

@[expose] public section

open MathlibExtras
open scoped RealInnerProductSpace

variable {N : Type*} (A : N → Type*)

/-- Player `i`'s payoff as a scalar function on the profile space. -/
def playerPayoff (i : N) : PayoffSpace A ℝ →ₗ[ℝ] PotentialSpace A where
  toFun u := WithLp.toLp 2 fun a => u a i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem playerPayoff_apply (i : N) (u : PayoffSpace A ℝ) (a : ∀ j, A j) :
    playerPayoff A i u a = u a i := rfl

variable [DecidableEq N]

/-- Restrict a flow to deviations of player `i` (the operator Λᵢ).

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, after eq. (22). -/
def playerEdges (i : N) : FlowSpace A →ₗ[ℝ] FlowSpace A where
  toFun X := ⟨fun a j b => if i = j then X a j b else 0, fun a j b => by
    by_cases h : i = j <;> simp [h, X.skew]⟩
  map_add' X Y := by
    ext a j b
    by_cases h : i = j <;> simp [h]
  map_smul' r X := by
    ext a j b
    by_cases h : i = j <;> simp [h]

@[simp] theorem playerEdges_apply (i : N) (X : FlowSpace A) (a : ∀ k, A k) (j : N) (b : A j) :
    playerEdges A i X a j b = if i = j then X a j b else 0 := rfl

/-- Each player edge mask is idempotent. -/
theorem playerEdges_idempotent (i : N) : playerEdges A i ∘ₗ playerEdges A i = playerEdges A i := by
  ext X a j b
  by_cases h : i = j <;> simp [h]

/-- Different players have disjoint edge masks. -/
theorem playerEdges_comp_of_ne {i j : N} (h : i ≠ j) :
    playerEdges A i ∘ₗ playerEdges A j = 0 := by
  ext X a k b
  by_cases hk : j = k
  · subst k
    simp [h]
  · simp [hk]

/-- The player gradient `Dᵢ = Λᵢ δ₀` records only changes along player `i`'s moves.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (21). -/
def playerDiff (i : N) : PotentialSpace A →ₗ[ℝ] FlowSpace A :=
  playerEdges A i ∘ₗ coboundary A

@[simp] theorem playerDiff_apply (i : N) (φ : PotentialSpace A) (a : ∀ k, A k)
    (j : N) (b : A j) :
    playerDiff A i φ a j b = if i = j then φ (Function.update a j b) - φ a else 0 := rfl

/-- The player gradient vanishes precisely on functions of the opponents alone. -/
theorem mem_ker_playerDiff_iff (i : N) {φ : PotentialSpace A} :
    φ ∈ (playerDiff A i).ker ↔ ∀ a b, φ (Function.update a i b) = φ a := by
  rw [LinearMap.mem_ker, FlowSpace.ext_iff]
  constructor
  · intro h a b
    simpa [sub_eq_zero] using h a i b
  · intro h a j b
    by_cases e : i = j
    · subst j
      simp [h]
    · simp [e]

/-- Extracting the edges of one player retains just that player's payoff differences. -/
theorem playerEdges_payoffDiff (i : N) (u : PayoffSpace A ℝ) :
    playerEdges A i (payoffDiff A u) = playerDiff A i (playerPayoff A i u) := by
  ext a j b
  by_cases e : i = j
  · subst j
    simp
  · simp [e]

/-- The image of each player gradient is contained in the image of the game operator. -/
theorem range_playerDiff_le_range_payoffDiff (i : N) :
    (playerDiff A i).range ≤ (payoffDiff A).range := by
  rintro _ ⟨φ, rfl⟩
  refine ⟨ofFun fun a j => if i = j then φ a else 0, ?_⟩
  ext a j b
  by_cases e : i = j <;> simp [e]

variable [Fintype N]

/-- The edge masks resolve the identity. -/
theorem sum_playerEdges : ∑ i, playerEdges A i = LinearMap.id := by
  ext X a j b
  let ev : FlowSpace A →ₗ[ℝ] ℝ :=
    { toFun := fun Y => Y a j b
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [LinearMap.sum_apply]
  change ev (∑ i, playerEdges A i X) = X a j b
  rw [map_sum]
  change ∑ i, playerEdges A i X a j b = _
  simp

/-- Every payoff-difference flow is the sum of the player gradients.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (22). -/
theorem payoffDiff_eq_sum (u : PayoffSpace A ℝ) :
    payoffDiff A u = ∑ i, playerDiff A i (playerPayoff A i u) := by
  simp_rw [← playerEdges_payoffDiff]
  rw [← LinearMap.sum_apply, sum_playerEdges, LinearMap.id_apply]

/-- The scalar gradient is the sum of the player gradients. -/
theorem sum_playerDiff : ∑ i, playerDiff A i = coboundary A := by
  apply LinearMap.ext
  intro φ
  rw [LinearMap.sum_apply]
  change ∑ i, playerEdges A i (coboundary A φ) = _
  rw [← LinearMap.sum_apply, sum_playerEdges, LinearMap.id_apply]

variable [∀ i, Fintype (A i)]

/-- Restricting to one player's edges is self-adjoint. -/
theorem adjoint_playerEdges (i : N) : (playerEdges A i).adjoint = playerEdges A i := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro X Y
  rw [FlowSpace.inner_eq_sum, FlowSpace.inner_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : i = j <;> simp [h]

/-- The adjoint of a player gradient takes net inflow along that player's edges. -/
theorem adjoint_playerDiff (i : N) :
    (playerDiff A i).adjoint = divergence A ∘ₗ playerEdges A i := by
  rw [playerDiff, LinearMap.adjoint_comp, adjoint_playerEdges, adjoint_coboundary]

/-- Coordinate formula for the adjoint gradient on a player fiber.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (23). -/
theorem adjoint_playerDiff_apply (i : N) (X : FlowSpace A) (a : ∀ j, A j) :
    (playerDiff A i).adjoint X a = ∑ b : A i, X (Function.update a i b) i (a i) := by
  rw [adjoint_playerDiff, LinearMap.comp_apply, divergence_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

/-- The adjoint player gradients sum to the divergence.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (24). -/
theorem sum_adjoint_playerDiff : ∑ i, (playerDiff A i).adjoint = divergence A := by
  apply LinearMap.ext
  intro X
  simp only [LinearMap.sum_apply, adjoint_playerDiff, LinearMap.comp_apply]
  rw [← map_sum, ← LinearMap.sum_apply, sum_playerEdges, LinearMap.id_apply]

/-- Cross terms of distinct player gradients vanish. -/
theorem adjoint_playerDiff_comp_of_ne {i j : N} (h : i ≠ j) :
    (playerDiff A i).adjoint ∘ₗ playerDiff A j = 0 := by
  rw [adjoint_playerDiff, playerDiff, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (coboundary A) (playerEdges A j), playerEdges_comp_of_ne A h,
    LinearMap.zero_comp, LinearMap.comp_zero]

/-- Player gradients have orthogonal ranges. -/
theorem isOrtho_range_playerDiff {i j : N} (h : i ≠ j) :
    (playerDiff A i).range ⟂ (playerDiff A j).range := by
  rw [Submodule.IsOrtho, LinearMap.orthogonal_range, LinearMap.range_le_ker_iff]
  exact adjoint_playerDiff_comp_of_ne A h.symm

/-- A player pseudoinverse annihilates every other player's gradient. -/
theorem pinv_playerDiff_comp_of_ne {i j : N} (h : i ≠ j) :
    pinv (playerDiff A i) ∘ₗ playerDiff A j = 0 :=
  pinv_comp_eq_zero_of_isOrtho_range (isOrtho_range_playerDiff A h)

/-- Each player gradient has zero circulation on triangles.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (26). -/
theorem curl_comp_playerDiff (i : N) : curl A ∘ₗ playerDiff A i = 0 := by
  rw [← LinearMap.range_le_ker_iff]
  exact (range_playerDiff_le_range_payoffDiff A i).trans
    (LinearMap.range_le_ker_iff.mpr (curl_comp_payoffDiff A))

/-! ### Fiber Laplacians and centering -/

/-- The scalar Laplacian on the complete fibers of player `i`'s actions.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (25). -/
noncomputable def playerLaplacian (i : N) : PotentialSpace A →ₗ[ℝ] PotentialSpace A :=
  (playerDiff A i).adjoint ∘ₗ playerDiff A i

/-- Projection Πᵢ onto the orthogonal complement of the player kernel.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.1. -/
noncomputable def playerProjection (i : N) : PotentialSpace A →ₗ[ℝ] PotentialSpace A :=
  pinv (playerDiff A i) ∘ₗ playerDiff A i

/-- The player projection agrees with orthogonal projection off the kernel. -/
theorem playerProjection_eq_starProjection (i : N) :
    playerProjection A i = (playerDiff A i).kerᗮ.starProjection.toLinearMap :=
  pinv_comp _

/-- The player Laplacian takes differences from all alternative actions. -/
theorem playerLaplacian_apply (i : N) (φ : PotentialSpace A) (a : ∀ j, A j) :
    playerLaplacian A i φ a = (Fintype.card (A i) : ℝ) * φ a -
      ∑ b, φ (Function.update a i b) := by
  rw [playerLaplacian, LinearMap.comp_apply, adjoint_playerDiff_apply]
  simp [Finset.sum_sub_distrib, nsmul_eq_mul]

/-- Restricting divergence to a player gradient gives that player's Laplacian. -/
theorem divergence_comp_playerDiff (i : N) :
    divergence A ∘ₗ playerDiff A i = playerLaplacian A i := by
  rw [playerLaplacian, adjoint_playerDiff, playerDiff, LinearMap.comp_assoc,
    ← LinearMap.comp_assoc (coboundary A) (playerEdges A i) (playerEdges A i),
    playerEdges_idempotent]

/-- The game Laplacian is the sum of its player Laplacians.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (25). -/
theorem laplacian₀_eq_sum : laplacian₀ A = ∑ i, playerLaplacian A i := by
  apply LinearMap.ext
  intro φ
  simp only [LinearMap.sum_apply, ← divergence_comp_playerDiff, LinearMap.comp_apply]
  rw [← map_sum, ← LinearMap.sum_apply, sum_playerDiff, laplacian₀_def, LinearMap.comp_apply]

/-- The divergence of a game flow is the sum of the player Laplacians of the payoffs. -/
theorem divergence_payoffDiff_eq_sum (u : PayoffSpace A ℝ) :
    divergence A (payoffDiff A u) = ∑ i, playerLaplacian A i (playerPayoff A i u) := by
  rw [payoffDiff_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    LinearMap.congr_fun (divergence_comp_playerDiff A i) _

/-- The complete-graph Laplacian is the action count times the centering
projection, even when the profile type is empty.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.1. -/
theorem playerLaplacian_eq_smul_projection (i : N) :
    playerLaplacian A i = (Fintype.card (A i) : ℝ) • playerProjection A i := by
  apply LinearMap.ext
  intro φ
  have hm : playerLaplacian A i φ ∈ (playerDiff A i).kerᗮ := by
    rw [LinearMap.orthogonal_ker]
    exact ⟨playerDiff A i φ, rfl⟩
  have hd : playerDiff A i (playerLaplacian A i φ) =
      (Fintype.card (A i) : ℝ) • playerDiff A i φ := by
    ext a j b
    by_cases h : i = j
    · subst j
      simp only [playerDiff_apply, ite_true, playerLaplacian_apply, Function.update_idem,
        FlowSpace.smul_apply, mul_sub, sub_sub_sub_cancel_right]
    · simp [h]
  have he := congrArg (pinv (playerDiff A i)) hd
  rw [pinv_apply_apply, Submodule.starProjection_eq_self_iff.mpr hm, map_smul] at he
  exact he

/-- All three operators annihilate precisely the functions constant on
each player fiber.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.2. -/
theorem ker_playerLaplacian (i : N) :
    (playerLaplacian A i).ker = (playerDiff A i).ker :=
  LinearMap.ker_adjoint_comp_self _

/-- The player projection and the player gradient have identical kernels.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.2. -/
theorem ker_playerProjection (i : N) :
    (playerProjection A i).ker = (playerDiff A i).ker := by
  ext φ
  rw [LinearMap.mem_ker, playerProjection_eq_starProjection]
  exact (Submodule.starProjection_apply_eq_zero_iff _).trans
    (by rw [Submodule.orthogonal_orthogonal])

/-- Centering subtracts the average over the player's actions. -/
theorem playerProjection_apply (i : N) (φ : PotentialSpace A) (a : ∀ j, A j) :
    playerProjection A i φ a = φ a -
      (Fintype.card (A i) : ℝ)⁻¹ * ∑ b, φ (Function.update a i b) := by
  have : Nonempty (A i) := ⟨a i⟩
  have hc : (Fintype.card (A i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hc
  change ((Fintype.card (A i) : ℝ) • playerProjection A i) φ a = _
  rw [← playerLaplacian_eq_smul_projection, playerLaplacian_apply, mul_sub, mul_inv_cancel_left₀ hc]

/-- The player pseudoinverse is the adjoint divided by the number of actions.
The reciprocal follows from Lemma 4.1 and agrees with the lemma statement
despite the missing reciprocal in the proof in Appendix A.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.4(i). -/
theorem pinv_playerDiff (i : N) :
    pinv (playerDiff A i) = (Fintype.card (A i) : ℝ)⁻¹ • (playerDiff A i).adjoint := by
  apply LinearMap.ext
  intro X
  have hm : (playerDiff A i).adjoint X ∈ (playerDiff A i).kerᗮ := by
    rw [LinearMap.orthogonal_ker]
    exact ⟨X, rfl⟩
  rw [LinearMap.smul_apply]
  apply pinv_eq_of_mem_orthogonal _ (Submodule.smul_mem _ _ hm)
  rw [LinearMap.orthogonal_range, LinearMap.mem_ker, map_sub, sub_eq_zero,
    map_smul, map_smul, ← LinearMap.comp_apply (playerDiff A i).adjoint (playerDiff A i)]
  change _ = _ • playerLaplacian A i _
  rw [playerLaplacian_eq_smul_projection, LinearMap.smul_apply, playerProjection,
    LinearMap.comp_apply, pinv_apply_apply, Submodule.starProjection_eq_self_iff.mpr hm]
  ext a
  have : Nonempty (A i) := ⟨a i⟩
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (A i) : ℝ) ≠ 0)]

/-- Applying the gradient pseudoinverse to a player gradient can be
computed with the scalar Laplacian alone.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.4(ii). -/
theorem pinv_coboundary_comp_playerDiff (i : N) :
    pinv (coboundary A) ∘ₗ playerDiff A i = pinv (laplacian₀ A) ∘ₗ playerLaplacian A i := by
  rw [← pinv_adjoint_comp_self_comp_adjoint, adjoint_coboundary, LinearMap.comp_assoc,
    divergence_comp_playerDiff, laplacian₀_def]

/-! ### The two products on games -/

/-- The weighted pseudoinverse stacks the player pseudoinverses. In particular
the weighted adjoint has the same blocks as the unweighted pseudoinverse.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.4(iii) and §6, eq. (44). -/
theorem pinv_payoffDiff_eq (X : FlowSpace A) :
    pinv (payoffDiff A) X = ofFun fun a i => pinv (playerDiff A i) X a := by
  rw [pinv_payoffDiff]
  refine ext_inner_left ℝ fun u => ?_
  rw [LinearMap.adjoint_inner_right, FlowSpace.inner_eq_sum, inner_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [payoffDiff_apply]
  rw [sum_diff_mul_flow A X i (fun a => u a i), ← mul_assoc, one_div,
    inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : Nonempty (A i) := ⟨a i⟩
  have hc : (Fintype.card (A i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ofFun_apply, pinv_playerDiff, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    adjoint_playerDiff_apply, mul_left_comm (Fintype.card (A i) : ℝ), mul_inv_cancel_left₀ hc]

/-- The player block of the inverse is precisely the inverse of that player's gradient. -/
theorem playerPayoff_pinv_payoffDiff (i : N) (X : FlowSpace A) :
    playerPayoff A i (pinv (payoffDiff A) X) = pinv (playerDiff A i) X := by
  rw [pinv_payoffDiff_eq]
  rfl

/-- Player-first coordinates for the ordinary, unweighted product of profile
spaces used in §4.1. The equivalence preserves the linear structure. -/
def payoffBlocks : PayoffSpace A ℝ ≃ₗ[ℝ] PiLp 2 (fun _ : N => PotentialSpace A) where
  toFun u := WithLp.toLp 2 fun i => playerPayoff A i u
  invFun v := ofFun fun a i => v i a
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The row of player gradients on the unweighted product of profile spaces.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (22). -/
def unweightedPayoffDiff : PiLp 2 (fun _ : N => PotentialSpace A) →ₗ[ℝ] FlowSpace A :=
  payoffDiff A ∘ₗ (payoffBlocks A).symm.toLinearMap

omit [Fintype N] [∀ i, Fintype (A i)] in
/-- Changing the payoff product does not change any unilateral differences. -/
@[simp] theorem unweightedPayoffDiff_blocks (u : PayoffSpace A ℝ) :
    unweightedPayoffDiff A (payoffBlocks A u) = payoffDiff A u := rfl

omit [Fintype N] [∀ i, Fintype (A i)] in
/-- A non-strategic game has each payoff in the corresponding player kernel. -/
theorem mem_nonStrategicSubspace_iff_playerPayoff {u : PayoffSpace A ℝ} :
    u ∈ nonStrategicSubspace A ↔ ∀ i, playerPayoff A i u ∈ (playerDiff A i).ker := by
  simp only [mem_nonStrategicSubspace_iff, mem_ker_playerDiff_iff, playerPayoff_apply]
  exact ⟨fun h i a => h a i, fun h a i => h i a⟩

/-- The same stack solves the ordinary product least-squares problem.
Its residual is unchanged and each solution block is perpendicular to
the corresponding player kernel.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.4(iii). -/
theorem pinv_unweightedPayoffDiff (X : FlowSpace A) :
    pinv (unweightedPayoffDiff A) X = payoffBlocks A (pinv (payoffDiff A) X) := by
  apply pinv_eq_of_mem_orthogonal
  · rw [Submodule.mem_orthogonal]
    intro v hv
    have hk : (payoffBlocks A).symm v ∈ nonStrategicSubspace A := hv
    rw [mem_nonStrategicSubspace_iff_playerPayoff] at hk
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    change ⟪playerPayoff A i ((payoffBlocks A).symm v),
      playerPayoff A i (pinv (payoffDiff A) X)⟫ = 0
    rw [playerPayoff_pinv_payoffDiff]
    exact (Submodule.mem_orthogonal _ _).mp (pinv_apply_mem _ _) _ (hk i)
  · rw [unweightedPayoffDiff_blocks, apply_pinv_apply, Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    exact (Submodule.mem_orthogonal _ _).mp
      (Submodule.sub_starProjection_mem_orthogonal (K := (payoffDiff A).range) X)
      _ ⟨(payoffBlocks A).symm v, rfl⟩

/-- The product projection Π acts by centering each payoff over its own actions.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.4(iv). -/
theorem pinv_payoffDiff_apply_payoffDiff (u : PayoffSpace A ℝ) :
    pinv (payoffDiff A) (payoffDiff A u) = u - nonStrategicProj A u := by
  rw [pinv_apply_apply, Submodule.starProjection_orthogonal_val]
  exact congrArg (u - ·) (starProjection_nonStrategicSubspace A u)

/-- The diagonal blocks of the product projection are the player projections. -/
theorem playerPayoff_pinv_payoffDiff_apply_payoffDiff (u : PayoffSpace A ℝ) (i : N) :
    playerPayoff A i (pinv (payoffDiff A) (payoffDiff A u)) =
      playerProjection A i (playerPayoff A i u) := by
  rw [pinv_payoffDiff_apply_payoffDiff]
  ext a
  rw [playerProjection_apply]
  rfl

/-- On the ordinary product, the same composition acts by the diagonal projections.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.4(iv). -/
theorem pinv_unweightedPayoffDiff_apply (v : PiLp 2 (fun _ : N => PotentialSpace A)) (i : N) :
    pinv (unweightedPayoffDiff A) (unweightedPayoffDiff A v) i = playerProjection A i (v i) := by
  rw [pinv_unweightedPayoffDiff]
  exact playerPayoff_pinv_payoffDiff_apply_payoffDiff A ((payoffBlocks A).symm v) i

/-- Normalization is equivalent to being fixed by all the player projections.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Lemma 4.5. -/
theorem mem_orthogonal_nonStrategicSubspace_iff_playerProjection {u : PayoffSpace A ℝ} :
    u ∈ (nonStrategicSubspace A)ᗮ ↔
      ∀ i, playerProjection A i (playerPayoff A i u) = playerPayoff A i u := by
  simp_rw [← playerPayoff_pinv_payoffDiff_apply_payoffDiff, pinv_apply_apply]
  refine ⟨fun hu i => congrArg (playerPayoff A i)
    (Submodule.starProjection_eq_self_iff.mpr hu), fun h => ?_⟩
  apply Submodule.starProjection_eq_self_iff.mp
  ext a i
  exact congrArg (fun φ : PotentialSpace A => φ a) (h i)

/-- The projection onto game flows fixes every gradient.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, Lemma 4.4(v). -/
theorem payoffDiff_pinv_coboundary (φ : PotentialSpace A) :
    payoffDiff A (pinv (payoffDiff A) (coboundary A φ)) = coboundary A φ := by
  rw [apply_pinv_apply]
  exact Submodule.starProjection_eq_self_iff.mpr
    (range_coboundary_le_range_payoffDiff A (LinearMap.mem_range_self _ φ))

/-! ### Explicit components -/

/-- Minimum-norm potential of the gradient part of a game flow.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Theorem 4.1. -/
noncomputable def hodgePotential : PayoffSpace A ℝ →ₗ[ℝ] PotentialSpace A :=
  pinv (coboundary A) ∘ₗ payoffDiff A

/-- Compute the potential using only scalar Laplacians on profiles.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, after Theorem 4.1. -/
theorem hodgePotential_eq_laplacian (u : PayoffSpace A ℝ) :
    hodgePotential A u = pinv (laplacian₀ A) (∑ i, playerLaplacian A i (playerPayoff A i u)) := by
  rw [hodgePotential, LinearMap.comp_apply, ← pinv_adjoint_comp_self_comp_adjoint,
    adjoint_coboundary, LinearMap.comp_apply, divergence_payoffDiff_eq_sum, laplacian₀_def]

/-- The computed potential generates the differences of the potential component.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Theorem 4.1. -/
theorem coboundary_hodgePotential (u : PayoffSpace A ℝ) :
    coboundary A (hodgePotential A u) = payoffDiff A (potentialComponent A u) := by
  rw [hodgePotential, LinearMap.comp_apply, apply_pinv_apply]
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · exact (potentialComponent_mem A u).2
  have he := congrArg (payoffDiff A) (hodge_add A u)
  rw [map_add, map_add, LinearMap.mem_ker.mp (nonStrategicComponent_mem A u), add_zero] at he
  rw [orthogonal_range_coboundary, ← he, add_sub_cancel_left]
  exact (harmonicComponent_mem A u).2

/-- The potential component is the pullback of the closest gradient.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Theorem 4.1. -/
theorem potentialComponent_eq_pinv (u : PayoffSpace A ℝ) :
    potentialComponent A u = pinv (payoffDiff A) (coboundary A (hodgePotential A u)) := by
  rw [coboundary_hodgePotential, pinv_apply_apply]
  exact (Submodule.starProjection_eq_self_iff.mpr (potentialComponent_mem A u).1).symm

/-- The non-strategic component is the part discarded by the product projection.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Theorem 4.1. -/
theorem nonStrategicComponent_eq_sub_pinv (u : PayoffSpace A ℝ) :
    nonStrategicComponent A u = u - pinv (payoffDiff A) (payoffDiff A u) := by
  rw [pinv_payoffDiff_apply_payoffDiff, sub_sub_cancel]
  exact nonStrategicComponent_eq_nonStrategicProj A u

/-- The harmonic component is the pullback of the residual after fitting the gradient.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.2, Theorem 4.1. -/
theorem harmonicComponent_eq_pinv (u : PayoffSpace A ℝ) :
    harmonicComponent A u =
      pinv (payoffDiff A) (payoffDiff A u - coboundary A (hodgePotential A u)) := by
  rw [map_sub, ← potentialComponent_eq_pinv]
  have he := hodge_add A u
  rw [nonStrategicComponent_eq_sub_pinv] at he
  exact eq_sub_of_add_eq' (add_right_cancel
    (he.trans (add_sub_cancel _ _).symm))

/-- The potential component gives each player the centered potential. -/
theorem playerPayoff_potentialComponent (i : N) (u : PayoffSpace A ℝ) :
    playerPayoff A i (potentialComponent A u) =
      playerProjection A i (hodgePotential A u) := by
  rw [potentialComponent_eq_pinv]
  exact playerPayoff_pinv_payoffDiff_apply_payoffDiff A (identicalInterest A (hodgePotential A u)) i

/-- The harmonic payoff is the centered residual from the potential. -/
theorem playerPayoff_harmonicComponent (i : N) (u : PayoffSpace A ℝ) :
    playerPayoff A i (harmonicComponent A u) =
      playerProjection A i (playerPayoff A i u) - playerProjection A i (hodgePotential A u) := by
  rw [harmonicComponent_eq_pinv, map_sub, map_sub, ← potentialComponent_eq_pinv,
    playerPayoff_pinv_payoffDiff_apply_payoffDiff, playerPayoff_potentialComponent]

/-- The non-strategic payoff is the discarded own-action mean. -/
theorem playerPayoff_nonStrategicComponent (i : N) (u : PayoffSpace A ℝ) :
    playerPayoff A i (nonStrategicComponent A u) =
      playerPayoff A i u - playerProjection A i (playerPayoff A i u) := by
  rw [nonStrategicComponent_eq_sub_pinv, map_sub, playerPayoff_pinv_payoffDiff_apply_payoffDiff]

end

end GameTheoryLib.PayoffSpace
