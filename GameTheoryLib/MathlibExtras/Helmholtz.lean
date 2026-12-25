module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Tactic.Ring

/-!
# Helmholtz decomposition of finite graph flows

For a three-term complex the middle Laplacian detects the simultaneous
kernel of the outgoing map and the adjoint of the incoming map. We apply
this to the gradient and triangle curl on any finite simple graph.

Ordered edges and triangles are counted with weights `1/2` and `1/6`.
The latter divides the triangle product printed in [CMOP11] (8) by six.
It makes the adjoint curl a sum over the third vertex. Positive rescaling
leaves the kernel of curl and the range of its adjoint unchanged, hence
also all three Helmholtz summands.
-/

namespace GameTheoryLib.MathlibExtras

@[expose] public section

open LinearMap
open scoped InnerProductSpace

section Complex

variable {𝕜 E F H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]

/-- Three pairwise orthogonal subspaces spanning the ambient space. -/
structure IsOrthogonalDecomposition (U V W : Submodule 𝕜 F) : Prop where
  /-- The first and second subspaces are orthogonal. -/
  first_second : U ⟂ V
  /-- The first and third subspaces are orthogonal. -/
  first_third : U ⟂ W
  /-- The second and third subspaces are orthogonal. -/
  second_third : V ⟂ W
  /-- The three summands exhaust the ambient space. -/
  span : U ⊔ V ⊔ W = ⊤

/-- Each vector has a unique expression as a sum of the three components. -/
theorem IsOrthogonalDecomposition.existsUnique {U V W : Submodule 𝕜 F}
    (h : IsOrthogonalDecomposition U V W) (x : F) :
    ∃! c : U × V × W, (c.1 : F) + c.2.1 + c.2.2 = x := by
  have hx : x ∈ U ⊔ V ⊔ W := h.span.symm ▸ Submodule.mem_top
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
  refine ⟨(⟨u, hu⟩, ⟨v, hv⟩, ⟨w, hw⟩), rfl, ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ he
  change a + b + c = u + v + w at he
  have ha' := congrArg U.starProjection he
  have hc' := congrArg W.starProjection he
  simp only [map_add, Submodule.starProjection_eq_self_iff.mpr ha,
    Submodule.starProjection_eq_self_iff.mpr hu,
    U.starProjection_apply_eq_zero_iff.mpr (h.first_second.symm hb),
    U.starProjection_apply_eq_zero_iff.mpr (h.first_second.symm hv),
    U.starProjection_apply_eq_zero_iff.mpr (h.first_third.symm hc),
    U.starProjection_apply_eq_zero_iff.mpr (h.first_third.symm hw), add_zero] at ha'
  simp only [map_add, Submodule.starProjection_eq_self_iff.mpr hc,
    Submodule.starProjection_eq_self_iff.mpr hw,
    W.starProjection_apply_eq_zero_iff.mpr (h.first_third ha),
    W.starProjection_apply_eq_zero_iff.mpr (h.first_third hu),
    W.starProjection_apply_eq_zero_iff.mpr (h.second_third hb),
    W.starProjection_apply_eq_zero_iff.mpr (h.second_third hv), zero_add] at hc'
  subst a c
  have hb' := add_left_cancel (add_right_cancel he)
  subst b
  rfl

/-- The middle Laplacian of a pair of composable linear maps.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, eq. (17). -/
noncomputable def hodgeLaplacian (d₀ : E →ₗ[𝕜] F) (d₁ : F →ₗ[𝕜] H) : F →ₗ[𝕜] F :=
  (d₁.adjoint ∘ₗ d₁) + (d₀ ∘ₗ d₀.adjoint)

/-- A vector is harmonic exactly when both energy terms vanish, even without
the complex condition.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, Theorem 3.1. -/
theorem ker_hodgeLaplacian (d₀ : E →ₗ[𝕜] F) (d₁ : F →ₗ[𝕜] H) :
    (hodgeLaplacian d₀ d₁).ker = d₁.ker ⊓ d₀.adjoint.ker := by
  ext x
  change d₁.adjoint (d₁ x) + d₀ (d₀.adjoint x) = 0 ↔ d₁ x = 0 ∧ d₀.adjoint x = 0
  constructor
  · intro hx
    have he := congrArg (fun z => RCLike.re ⟪x, z⟫_𝕜) hx
    simp only [inner_add_right, adjoint_inner_right d₁, ← adjoint_inner_left d₀,
      inner_zero_right, map_add, map_zero, inner_self_eq_norm_sq] at he
    simpa only [sq_eq_zero_iff, norm_eq_zero] using
      (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he
  · rintro ⟨h₁, h₀⟩
    rw [h₁, h₀, map_zero, map_zero, add_zero]

/-- Abstract Helmholtz decomposition for a finite-dimensional three-term complex.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, Theorem 3.1. -/
theorem helmholtz {d₀ : E →ₗ[𝕜] F} {d₁ : F →ₗ[𝕜] H} (h : d₁ ∘ₗ d₀ = 0) :
    IsOrthogonalDecomposition d₀.range (hodgeLaplacian d₀ d₁).ker d₁.adjoint.range := by
  have hker : (hodgeLaplacian d₀ d₁).ker = (d₀.range ⊔ d₁.adjoint.range)ᗮ := by
    rw [ker_hodgeLaplacian, ← Submodule.inf_orthogonal, orthogonal_range,
      orthogonal_range, adjoint_adjoint, inf_comm]
  rw [hker]
  have ho := (d₀.range ⊔ d₁.adjoint.range).isOrtho_orthogonal_right
  refine ⟨ho.mono_left le_sup_left, ?_, (ho.mono_left le_sup_right).symm, ?_⟩
  · rw [Submodule.IsOrtho, orthogonal_range, adjoint_adjoint]
    exact LinearMap.range_le_ker_iff.mpr h
  · rw [sup_right_comm, Submodule.sup_orthogonal_of_hasOrthogonalProjection]

end Complex

namespace GraphFlow

open scoped RealInnerProductSpace

/-- A linear space of real arrays whose coordinates count each geometric
simplex `m` times. We keep the support and alternation laws in `S`. -/
structure Cochain {ι : Type*} (S : Submodule ℝ (ι → ℝ)) (m : ℕ+) where
  /-- Coordinates satisfying the subspace constraints. -/
  val : S

namespace Cochain

variable {ι : Type*} {S : Submodule ℝ (ι → ℝ)} {m : ℕ+}

/-- Forget the multiplicity used to normalize the inner product. -/
def equiv : Cochain S m ≃ S := ⟨val, mk, fun _ => rfl, fun _ => rfl⟩

instance : AddCommGroup (Cochain S m) := equiv.addCommGroup

/-- The cochain operations are pointwise. -/
def addEquiv : Cochain S m ≃+ S where
  __ := equiv
  map_add' _ _ := rfl

instance : Module ℝ (Cochain S m) := addEquiv.module ℝ

instance [Finite ι] : FiniteDimensional ℝ (Cochain S m) := by
  let e : Cochain S m ≃ₗ[ℝ] S := { addEquiv with map_smul' := fun _ _ => rfl }
  exact e.symm.finiteDimensional

variable [Fintype ι]

noncomputable instance : InnerProductSpace.Core ℝ (Cochain S m) where
  inner X Y := (1 / (m : ℕ) : ℝ) * ∑ i, X.val.1 i * Y.val.1 i
  conj_inner_symm X Y := by
    simp only [conj_trivial]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  re_inner_nonneg X := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  definite X h := by
    have hm : (1 / (m : ℕ) : ℝ) ≠ 0 := by positivity
    have hs := (mul_eq_zero.mp h).resolve_left hm
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _] at hs
    apply equiv.injective
    exact Subtype.ext (funext fun i => mul_self_eq_zero.mp (hs i (Finset.mem_univ _)))
  add_left X Y Z := by
    change (1 / (m : ℕ) : ℝ) * ∑ i, (X.val.1 i + Y.val.1 i) * Z.val.1 i = _
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
  smul_left X Y r := by
    change (1 / (m : ℕ) : ℝ) * ∑ i, r * X.val.1 i * Y.val.1 i = _
    simp only [conj_trivial, mul_assoc, ← Finset.mul_sum]
    exact mul_left_comm _ _ _

noncomputable instance : NormedAddCommGroup (Cochain S m) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (Cochain S m) :=
  InnerProductSpace.ofCore _

/-- The normalized coordinate sum on cochains. -/
theorem inner_eq_sum (X Y : Cochain S m) :
    ⟪X, Y⟫ = (1 / (m : ℕ) : ℝ) * ∑ i, X.val.1 i * Y.val.1 i := rfl

end Cochain

variable {V : Type*} (G : SimpleGraph V)

/-- Skew arrays supported on edges. -/
def edgeSubmodule : Submodule ℝ (V × V → ℝ) where
  carrier := {f | (∀ p q, f (q, p) = -f (p, q)) ∧ ∀ p q, ¬ G.Adj p q → f (p, q) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hf'⟩ ⟨hg, hg'⟩
    exact ⟨fun p q => by simp only [Pi.add_apply, hf p q, hg p q, neg_add],
      fun p q h => by simp [hf' p q h, hg' p q h]⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    exact ⟨fun p q => by simp [hf p q], fun p q h => by simp [hf' p q h]⟩

/-- An edge flow is a skew function on ordered pairs, zero away from edges.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, eqs. (6) and (8). -/
abbrev EdgeFlow := Cochain (edgeSubmodule G) 2

/-- Three vertices in cyclic order form a triangle if they are pairwise adjacent. -/
def IsTriangle (p q r : V) : Prop := G.Adj p q ∧ G.Adj q r ∧ G.Adj r p

/-- Alternating arrays supported on ordered triangles. -/
def triangleSubmodule : Submodule ℝ (V × V × V → ℝ) where
  carrier := {f | (∀ p q r, f (q, r, p) = f (p, q, r)) ∧
    (∀ p q r, f (q, p, r) = -f (p, q, r)) ∧
    ∀ p q r, ¬ IsTriangle G p q r → f (p, q, r) = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, hf', hf''⟩ ⟨hg, hg', hg''⟩
    exact ⟨fun p q r => by simp only [Pi.add_apply, hf p q r, hg p q r],
      fun p q r => by simp only [Pi.add_apply, hf' p q r, hg' p q r, neg_add],
      fun p q r h => by simp [hf'' p q r h, hg'' p q r h]⟩
  smul_mem' := by
    rintro c f ⟨hf, hf', hf''⟩
    exact ⟨fun p q r => by simp [hf p q r], fun p q r => by simp [hf' p q r],
      fun p q r h => by simp [hf'' p q r h]⟩

/-- A triangle flow is alternating and vanishes on triples that are not cliques.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, eq. (7). -/
abbrev TriangleFlow := Cochain (triangleSubmodule G) 6

section Coordinates

variable {G}

instance : CoeFun (EdgeFlow G) (fun _ => V → V → ℝ) :=
  ⟨fun X p q => X.val.1 (p, q)⟩

instance : CoeFun (TriangleFlow G) (fun _ => V → V → V → ℝ) :=
  ⟨fun T p q r => T.val.1 (p, q, r)⟩

/-- An edge flow is determined by its values on ordered pairs. -/
theorem EdgeFlow.ext {X Y : EdgeFlow G} (h : ∀ p q, X p q = Y p q) : X = Y :=
  Cochain.equiv.injective (Subtype.ext (funext fun i => h i.1 i.2))

/-- A triangle flow is determined by its values on ordered triples. -/
theorem TriangleFlow.ext {S T : TriangleFlow G} (h : ∀ p q r, S p q r = T p q r) : S = T :=
  Cochain.equiv.injective (Subtype.ext (funext fun i => h i.1 i.2.1 i.2.2))

/-- Reversing an edge negates the flow. -/
theorem EdgeFlow.skew (X : EdgeFlow G) (p q : V) : X q p = -X p q := X.val.2.1 p q

/-- An edge flow vanishes off the graph. -/
theorem EdgeFlow.of_not_adj (X : EdgeFlow G) {p q : V} (h : ¬ G.Adj p q) :
    X p q = 0 := X.val.2.2 p q h

@[simp] theorem EdgeFlow.apply_self (X : EdgeFlow G) (p : V) : X p p = 0 :=
  X.of_not_adj (G.loopless.irrefl p)

/-- A cyclic permutation preserves a triangle flow. -/
theorem TriangleFlow.rotate (T : TriangleFlow G) (p q r : V) :
    T q r p = T p q r := T.val.2.1 p q r

/-- A transposition reverses the orientation of a triangle. -/
theorem TriangleFlow.skew (T : TriangleFlow G) (p q r : V) :
    T q p r = -T p q r := T.val.2.2.1 p q r

/-- A triangle flow vanishes off the triangles. -/
theorem TriangleFlow.of_not_triangle (T : TriangleFlow G) {p q r : V}
    (h : ¬ IsTriangle G p q r) : T p q r = 0 := T.val.2.2.2 p q r h

@[simp] theorem EdgeFlow.zero_apply (p q : V) : (0 : EdgeFlow G) p q = 0 := rfl
@[simp] theorem EdgeFlow.add_apply (X Y : EdgeFlow G) (p q : V) :
    (X + Y) p q = X p q + Y p q := rfl
@[simp] theorem EdgeFlow.smul_apply (c : ℝ) (X : EdgeFlow G) (p q : V) :
    (c • X) p q = c * X p q := rfl
@[simp] theorem TriangleFlow.zero_apply (p q r : V) : (0 : TriangleFlow G) p q r = 0 := rfl

/-- Each unoriented edge contributes once. -/
theorem EdgeFlow.inner_eq_sum [Fintype V] (X Y : EdgeFlow G) :
    ⟪X, Y⟫ = (1 / 2 : ℝ) * ∑ p, ∑ q, X p q * Y p q := by
  rw [Cochain.inner_eq_sum, Fintype.sum_prod_type]
  norm_num

/-- Each unoriented triangle contributes once, including all six permutations
with weight `1/6`. -/
theorem TriangleFlow.inner_eq_sum [Fintype V] (S T : TriangleFlow G) :
    ⟪S, T⟫ = (1 / 6 : ℝ) * ∑ p, ∑ q, ∑ r, S p q r * T p q r := by
  simp only [Cochain.inner_eq_sum, Fintype.sum_prod_type]
  norm_num

end Coordinates

open Classical in
/-- The difference of vertex potentials along each oriented edge.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, eq. (10). -/
noncomputable def grad : EuclideanSpace ℝ V →ₗ[ℝ] EdgeFlow G where
  toFun f := ⟨⟨fun (p, q) => if G.Adj p q then f q - f p else 0, by
    constructor
    · intro p q
      simp only [G.adj_comm q p]
      split <;> ring
    · intro p q h
      simp [h]⟩⟩
  map_add' f g := by
    apply EdgeFlow.ext
    intro p q
    change (if G.Adj p q then (f q + g q) - (f p + g p) else 0) =
      (if G.Adj p q then f q - f p else 0) + (if G.Adj p q then g q - g p else 0)
    split <;> ring
  map_smul' c f := by
    apply EdgeFlow.ext
    intro p q
    change (if G.Adj p q then c * f q - c * f p else 0) =
      c * (if G.Adj p q then f q - f p else 0)
    split <;> ring

/-- On adjacent vertices the gradient is the terminal minus initial value. -/
theorem grad_apply (f : EuclideanSpace ℝ V) {p q : V} (h : G.Adj p q) :
    grad G f p q = f q - f p := ite_eq_left h

open Classical in
/-- The circulation along an oriented triangle, extended by zero.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, eq. (11). -/
noncomputable def curl : EdgeFlow G →ₗ[ℝ] TriangleFlow G where
  toFun X := ⟨⟨fun (p, q, r) => if IsTriangle G p q r then X p q + X q r + X r p else 0, by
    refine ⟨?_, ?_, ?_⟩
    · intro p q r
      have h : IsTriangle G q r p ↔ IsTriangle G p q r :=
        ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
      simp only [h]
      split <;> ring
    · intro p q r
      have h : IsTriangle G q p r ↔ IsTriangle G p q r :=
        ⟨fun h => ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩,
          fun h => ⟨h.1.symm, h.2.2.symm, h.2.1.symm⟩⟩
      simp only [h, X.skew p q, X.skew r p, X.skew q r]
      split <;> ring
    · intro p q r h
      simp [h]⟩⟩
  map_add' X Y := by
    apply TriangleFlow.ext
    intro p q r
    change (if IsTriangle G p q r then (X + Y) p q + (X + Y) q r + (X + Y) r p else 0) =
      (if IsTriangle G p q r then X p q + X q r + X r p else 0) +
      (if IsTriangle G p q r then Y p q + Y q r + Y r p else 0)
    simp only [EdgeFlow.add_apply]
    split <;> ring
  map_smul' c X := by
    apply TriangleFlow.ext
    intro p q r
    change (if IsTriangle G p q r then (c • X) p q + (c • X) q r + (c • X) r p else 0) =
      c * (if IsTriangle G p q r then X p q + X q r + X r p else 0)
    simp only [EdgeFlow.smul_apply]
    split <;> ring

/-- The curl on a triangle is the sum around its oriented boundary. -/
theorem curl_apply (X : EdgeFlow G) {p q r : V} (h : IsTriangle G p q r) :
    curl G X p q r = X p q + X q r + X r p := ite_eq_left h

/-- A gradient has zero circulation on every triangle. -/
theorem curl_comp_grad : curl G ∘ₗ grad G = 0 := by
  apply LinearMap.ext
  intro f
  apply TriangleFlow.ext
  intro p q r
  change curl G (grad G f) p q r = 0
  by_cases h : IsTriangle G p q r
  · rw [curl_apply G _ h, grad_apply G _ h.1, grad_apply G _ h.2.1, grad_apply G _ h.2.2]
    ring
  · exact (curl G _).of_not_triangle h

variable [Fintype V]

/-- The gradient adjoint adds the incoming edge values.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, eq. (13). -/
theorem adjoint_grad_apply (X : EdgeFlow G) (p : V) :
    (grad G).adjoint X p = ∑ q, X q p := by
  suffices he : (grad G).adjoint X = WithLp.toLp 2 (fun p => ∑ q, X q p) by rw [he]
  refine ext_inner_right ℝ fun f => ?_
  rw [adjoint_inner_left, real_inner_comm _ X, EdgeFlow.inner_eq_sum]
  have hg (p q : V) : grad G f p q * X p q = (f q - f p) * X p q := by
    by_cases h : G.Adj p q
    · rw [grad_apply G _ h]
    · rw [X.of_not_adj h, mul_zero, mul_zero]
  have h₁ : ∑ p, ∑ q, f q * X p q = ∑ p, ∑ q, f p * X q p := Finset.sum_comm
  have h₂ : ∑ p, ∑ q, f p * X p q = -(∑ p, ∑ q, f p * X q p) := by
    simp only [← Finset.sum_neg_distrib, ← mul_neg, ← X.skew]
  simp only [hg, sub_mul, Finset.sum_sub_distrib, h₁, h₂, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  simp only [← Finset.mul_sum]
  ring

/-- Boundary of a triangle flow, summed over the remaining vertex. -/
noncomputable def boundary (T : TriangleFlow G) : EdgeFlow G :=
  ⟨⟨fun (p, q) => ∑ r, T p q r, by
    constructor
    · intro p q
      simp only [T.skew p q, Finset.sum_neg_distrib]
    · intro p q h
      exact Finset.sum_eq_zero fun _ _ => T.of_not_triangle (fun ht => h ht.1)⟩⟩

private theorem sum_rotate (f : V → V → V → ℝ) :
    ∑ p, ∑ q, ∑ r, f q r p = ∑ p, ∑ q, ∑ r, f p q r := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The adjoint of curl is the triangle boundary. Each of the three cyclic
terms contributes the same sum, converting the weight `1/6` into `1/2`. -/
theorem adjoint_curl (T : TriangleFlow G) : (curl G).adjoint T = boundary G T := by
  refine ext_inner_right ℝ fun X => ?_
  rw [adjoint_inner_left, real_inner_comm _ T, real_inner_comm _ (boundary G T),
    TriangleFlow.inner_eq_sum, EdgeFlow.inner_eq_sum]
  have hc (p q r : V) : curl G X p q r * T p q r =
      (X p q + X q r + X r p) * T p q r := by
    by_cases h : IsTriangle G p q r
    · rw [curl_apply G _ h]
    · rw [T.of_not_triangle h, mul_zero, mul_zero]
  have h₂ : ∑ p, ∑ q, ∑ r, X q r * T p q r = ∑ p, ∑ q, ∑ r, X p q * T p q r := by
    refine Eq.trans ?_ (sum_rotate (fun p q r => X p q * T p q r))
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    rw [T.rotate p q r]
  have h₃ : ∑ p, ∑ q, ∑ r, X r p * T p q r = ∑ p, ∑ q, ∑ r, X q r * T p q r := by
    refine Eq.trans ?_ (sum_rotate (fun p q r => X q r * T p q r))
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => ?_
    rw [T.rotate p q r]
  have hb (p q : V) : boundary G T p q = ∑ r, T p q r := rfl
  simp only [hc, add_mul, Finset.sum_add_distrib, h₃, h₂, hb]
  simp only [← Finset.mul_sum]
  ring

/-- In coordinates the adjoint curl sums over the third vertex without any
additional factor. -/
theorem adjoint_curl_apply (T : TriangleFlow G) (p q : V) :
    (curl G).adjoint T p q = ∑ r, T p q r := by rw [adjoint_curl]; rfl

/-- The scalar graph Laplacian `δ₀* δ₀`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, eq. (15). -/
noncomputable def laplacian₀ : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V :=
  (grad G).adjoint ∘ₗ grad G

/-- Each neighbor contributes the drop in potential along its edge. -/
theorem laplacian₀_apply [DecidableRel G.Adj] (f : EuclideanSpace ℝ V) (p : V) :
    laplacian₀ G f p = ∑ q, if G.Adj p q then f p - f q else 0 := by
  rw [laplacian₀, comp_apply, adjoint_grad_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  split
  · next h => exact grad_apply G f h.symm
  · next h => exact (grad G f).of_not_adj fun h' => h h'.symm

/-- The vector graph Laplacian `δ₁* δ₁ + δ₀ δ₀*`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, eq. (17). -/
noncomputable def laplacian₁ : EdgeFlow G →ₗ[ℝ] EdgeFlow G :=
  hodgeLaplacian (grad G) (curl G)

/-- Harmonic graph flows are curl-free and divergence-free.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, Theorem 3.1. -/
theorem ker_laplacian₁ :
    (laplacian₁ G).ker = (curl G).ker ⊓ (grad G).adjoint.ker :=
  ker_hodgeLaplacian _ _

/-- Orthogonal decomposition into gradients, harmonic flows and triangle boundaries.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, Theorem 3.1. -/
theorem helmholtz :
    IsOrthogonalDecomposition (grad G).range (laplacian₁ G).ker (curl G).adjoint.range :=
  MathlibExtras.helmholtz (curl_comp_grad G)

end GraphFlow

end

end GameTheoryLib.MathlibExtras
