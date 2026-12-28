module

public import GameTheoryLib.MathlibExtras.Helmholtz
public import GameTheoryLib.MathlibExtras.Pseudoinverse
public import GameTheoryLib.NormalForm.Decomposition.Subspaces

import Mathlib.Tactic.Ring

/-!
# Helmholtz decomposition on the game graph

The simple graph on profiles has one edge for each nontrivial unilateral
deviation. Its edge flows are isometric to the player-indexed `FlowSpace`.
Every triangle varies only one player's action, so payoff differences have
zero circulation. The general graph construction supplies the triangle
space, curl, its adjoint and the two Laplacians.
-/

namespace GameTheoryLib.PayoffSpace

public section

open MathlibExtras
open MathlibExtras.GraphFlow (EdgeFlow TriangleFlow IsTriangle grad grad_apply curl_comp_grad)
open scoped RealInnerProductSpace

variable {N : Type*} (A : N → Type*) [DecidableEq N]

/-- The simple graph of unilateral deviations.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §2.2. -/
@[expose] def gameGraph : SimpleGraph (∀ i, A i) where
  Adj := IsUnilateralEdge
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨IsUnilateralEdge.irrefl⟩

@[simp] theorem gameGraph_adj (a b : ∀ i, A i) :
    (gameGraph A).Adj a b ↔ IsUnilateralEdge a b := Iff.rfl

private theorem unchanged {a b : ∀ i, A i} {i j : N}
    (h : b = Function.update a i (b i)) (hj : j ≠ i) : b j = a j :=
  (congrFun h j).trans (Function.update_of_ne hj _ _)

/-- The three edges of a game triangle all change the same coordinate.
Conversely three different actions on one fiber form a triangle.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (26). -/
theorem gameGraph_isTriangle_iff (a b c : ∀ i, A i) :
    IsTriangle (gameGraph A) a b c ↔
      ∃ i, b = Function.update a i (b i) ∧ c = Function.update b i (c i) ∧
        a = Function.update c i (a i) ∧ b i ≠ a i ∧ c i ≠ b i ∧ a i ≠ c i := by
  constructor
  · rintro ⟨⟨i, hi, hba⟩, ⟨j, hj, hcb⟩, ⟨k, hk, hac⟩⟩
    have hik : i = k := by
      by_contra hik
      have hij : i = j := by
        by_contra hij
        exact hba ((unchanged A hj hij).symm.trans (unchanged A hk hik).symm)
      subst j
      exact hac ((unchanged A hi (Ne.symm hik)).symm.trans (unchanged A hj (Ne.symm hik)).symm)
    subst k
    have hji : j = i := by
      by_contra hji
      exact hcb ((unchanged A hk hji).symm.trans (unchanged A hi hji).symm)
    subst j
    exact ⟨i, hi, hj, hk, hba, hcb, hac⟩
  · rintro ⟨i, hi, hj, hk, hba, hcb, hac⟩
    exact ⟨⟨i, hi, hba⟩, ⟨i, hj, hcb⟩, ⟨i, hk, hac⟩⟩

/-! ### Reindexing the two edge representations -/

private def readEdges : EdgeFlow (gameGraph A) →ₗ[ℝ] FlowSpace A where
  toFun X := ⟨fun a i b => X a (Function.update a i b), fun a i b => by
    rw [Function.update_idem, Function.update_eq_self, X.skew]⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

open Classical in
private noncomputable def edgeValue (X : FlowSpace A) (a b : ∀ i, A i) : ℝ :=
  if h : IsUnilateralEdge a b then X a h.choose (b h.choose) else 0

private theorem edgeValue_update (X : FlowSpace A) (a : ∀ j, A j) (i : N) (b : A i) :
    edgeValue A X a (Function.update a i b) = X a i b := by
  by_cases hb : b = a i
  · subst b
    simp [edgeValue, IsUnilateralEdge.irrefl]
  · have hi : Function.update a i b = Function.update a i (Function.update a i b i) ∧
        Function.update a i b i ≠ a i := by simp [hb]
    have h : IsUnilateralEdge a (Function.update a i b) := ⟨i, hi⟩
    have he : h.choose = i := h.existsUnique_player.unique h.choose_spec hi
    rw [edgeValue, dite_eq_left h, he, Function.update_self]

private theorem readEdges_surjective : Function.Surjective (readEdges A) := by
  intro X
  have skew (a b : ∀ i, A i) : edgeValue A X b a = -edgeValue A X a b := by
    by_cases h : IsUnilateralEdge a b
    · obtain ⟨i, hi, -⟩ := h
      have hr := edgeValue_update A X (Function.update a i (b i)) i (a i)
      rw [Function.update_idem, Function.update_eq_self] at hr
      rw [hi, hr, edgeValue_update, X.skew]
    · have h' : ¬ IsUnilateralEdge b a := fun e => h e.symm
      simp [edgeValue, h, h']
  refine ⟨⟨⟨fun (a, b) => edgeValue A X a b, skew, ?_⟩⟩, ?_⟩
  · intro a b h
    exact dite_eq_right (show ¬ IsUnilateralEdge a b from h)
  · exact FlowSpace.ext (edgeValue_update A X)

variable [Fintype N] [∀ i, Fintype (A i)]

/-- Reindex a sum supported on neighbors of `a` by player and alternative action.
The diagonal contributes zero, even though several updates may produce `a`. -/
theorem sum_unilateral_updates {M : Type*} [AddCommMonoid M] (a : ∀ i, A i)
    (f : (∀ i, A i) → M) (hf : ∀ b, ¬ IsUnilateralEdge a b → f b = 0) :
    ∑ i, ∑ b : A i, f (Function.update a i b) = ∑ b, f b := by
  rw [← Fintype.sum_sigma (fun p : Σ i, A i => f (Function.update a p.1 p.2))]
  refine Finset.sum_bij_ne_zero (fun p _ _ => Function.update a p.1 p.2)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ _ => rfl)
  · rintro ⟨i, b⟩ _ hb ⟨j, c⟩ _ _ he
    change Function.update a i b = Function.update a j c at he
    have hij : i = j := by
      by_contra hij
      have hbi : b = a i := by simpa [Function.update_of_ne hij] using congrFun he i
      exact hb (by simpa [hbi] using hf a (IsUnilateralEdge.irrefl a))
    subst j
    have hbc : b = c := by simpa using congrFun he i
    subst c
    rfl
  · intro b _ hb
    have h : IsUnilateralEdge a b := Classical.byContradiction fun h => hb (hf b h)
    obtain ⟨i, hi, -⟩ := h
    exact ⟨⟨i, b i⟩, Finset.mem_univ _, by simpa only [← hi] using hb, hi.symm⟩

private theorem readEdges_inner (X Y : EdgeFlow (gameGraph A)) :
    ⟪readEdges A X, readEdges A Y⟫ = ⟪X, Y⟫ := by
  rw [FlowSpace.inner_eq_sum, EdgeFlow.inner_eq_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun a _ => sum_unilateral_updates A a (fun b => X a b * Y a b)
    fun b h => ?_
  rw [X.of_not_adj h, zero_mul]

/-- The player-indexed and graph-indexed spaces of flows are linearly isometric. -/
noncomputable def flowSpaceEquivEdgeFlow : FlowSpace A ≃ₗᵢ[ℝ] EdgeFlow (gameGraph A) :=
  (LinearIsometryEquiv.ofSurjective ((readEdges A).isometryOfInner (readEdges_inner A))
    (readEdges_surjective A)).symm

@[simp] theorem flowSpaceEquivEdgeFlow_symm_apply (X : EdgeFlow (gameGraph A))
    (a : ∀ j, A j) (i : N) (b : A i) :
    (flowSpaceEquivEdgeFlow A).symm X a i b = X a (Function.update a i b) := by
  change readEdges A X a i b = _
  rfl

@[simp] theorem flowSpaceEquivEdgeFlow_apply (X : FlowSpace A)
    (a : ∀ j, A j) (i : N) (b : A i) :
    flowSpaceEquivEdgeFlow A X a (Function.update a i b) = X a i b := by
  rw [← flowSpaceEquivEdgeFlow_symm_apply, LinearIsometryEquiv.symm_apply_apply]

/-- Coboundary is the graph gradient in player coordinates. -/
theorem flowSpaceEquivEdgeFlow_coboundary (φ : PotentialSpace A) :
    flowSpaceEquivEdgeFlow A (coboundary A φ) = grad (gameGraph A) φ := by
  apply (flowSpaceEquivEdgeFlow A).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  ext a i b
  rw [flowSpaceEquivEdgeFlow_symm_apply, coboundary_apply]
  by_cases h : b = a i
  · subst b
    simp
  · exact (grad_apply (gameGraph A) φ (show IsUnilateralEdge a (Function.update a i b)
      from ⟨i, by simp [h]⟩)).symm

/-- Divergence is the adjoint gradient in graph coordinates. -/
theorem adjoint_grad_flowSpaceEquivEdgeFlow (X : FlowSpace A) :
    (grad (gameGraph A)).adjoint (flowSpaceEquivEdgeFlow A X) = divergence A X := by
  refine ext_inner_right ℝ fun φ => ?_
  rw [← adjoint_coboundary, LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_left,
    ← flowSpaceEquivEdgeFlow_coboundary, LinearIsometryEquiv.inner_map_map]

/-- With the action-count weighted payoff product, the adjoint of the
payoff-difference map is its Moore–Penrose pseudoinverse. -/
theorem pinv_payoffDiff : pinv (payoffDiff A) = (payoffDiff A).adjoint :=
  pinv_eq_adjoint_of_isometry _ fun u _ _ hv => inner_payoffDiff_of_mem_orthogonal A u hv

/-! ### Curl, Laplacians and the orthogonal decomposition -/

/-- Triangle curl of unilateral deviations.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, eq. (11). -/
noncomputable def curl : FlowSpace A →ₗ[ℝ] TriangleFlow (gameGraph A) :=
  GraphFlow.curl (gameGraph A) ∘ₗ (flowSpaceEquivEdgeFlow A).toLinearMap

/-- The adjoint of game curl takes the graph boundary back to player coordinates. -/
theorem adjoint_curl :
    (curl A).adjoint = (flowSpaceEquivEdgeFlow A).symm.toLinearMap ∘ₗ
      (GraphFlow.curl (gameGraph A)).adjoint := by
  rw [curl, LinearMap.adjoint_comp, LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]

/-- The adjoint curl on a deviation sums all oriented triangles through it. -/
theorem adjoint_curl_apply (T : TriangleFlow (gameGraph A)) (a : ∀ j, A j) (i : N) (b : A i) :
    (curl A).adjoint T a i b = ∑ c, T a (Function.update a i b) c := by
  rw [adjoint_curl]
  exact GraphFlow.adjoint_curl_apply (gameGraph A) T a (Function.update a i b)

/-- Gradients have zero game curl. -/
theorem curl_comp_coboundary : curl A ∘ₗ coboundary A = 0 := by
  apply LinearMap.ext
  intro φ
  change GraphFlow.curl (gameGraph A) (flowSpaceEquivEdgeFlow A (coboundary A φ)) = 0
  rw [flowSpaceEquivEdgeFlow_coboundary]
  exact LinearMap.congr_fun (curl_comp_grad (gameGraph A)) φ

private theorem payoffDiff_edge (u : PayoffSpace A ℝ) (a b : ∀ i, A i) (i : N)
    (h : b = Function.update a i (b i)) :
    flowSpaceEquivEdgeFlow A (payoffDiff A u) a b = u b i - u a i := by
  rw [h, flowSpaceEquivEdgeFlow_apply, payoffDiff_apply]

/-- Every payoff-difference flow is curl-free. Each triangle telescopes in the
payoff of its single deviator.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4.1, eq. (26). -/
theorem curl_comp_payoffDiff : curl A ∘ₗ payoffDiff A = 0 := by
  apply LinearMap.ext
  intro u
  apply TriangleFlow.ext
  intro a b c
  change GraphFlow.curl (gameGraph A) (flowSpaceEquivEdgeFlow A (payoffDiff A u)) a b c = 0
  by_cases h : IsTriangle (gameGraph A) a b c
  · obtain ⟨i, hab, hbc, hca, -⟩ := (gameGraph_isTriangle_iff A a b c).mp h
    rw [GraphFlow.curl_apply _ _ h, payoffDiff_edge A u a b i hab,
      payoffDiff_edge A u b c i hbc, payoffDiff_edge A u c a i hca]
    ring
  · exact TriangleFlow.of_not_triangle _ h

/-- Scalar Laplacian on strategy profiles. -/
noncomputable def laplacian₀ : PotentialSpace A →ₗ[ℝ] PotentialSpace A :=
  divergence A ∘ₗ coboundary A

/-- The game Laplacian is divergence after the scalar gradient. -/
theorem laplacian₀_def : laplacian₀ A = divergence A ∘ₗ coboundary A := by
  rw [laplacian₀]

/-- The scalar Laplacian agrees with the graph Laplacian on profiles. -/
theorem laplacian₀_eq : laplacian₀ A = GraphFlow.laplacian₀ (gameGraph A) := by
  apply LinearMap.ext
  intro φ
  rw [laplacian₀, GraphFlow.laplacian₀, LinearMap.comp_apply, LinearMap.comp_apply,
    ← adjoint_grad_flowSpaceEquivEdgeFlow, flowSpaceEquivEdgeFlow_coboundary]

/-- Vector Laplacian on unilateral deviations. -/
noncomputable def laplacian₁ : FlowSpace A →ₗ[ℝ] FlowSpace A :=
  hodgeLaplacian (coboundary A) (curl A)

/-- Reindexing unilateral deviations intertwines the two vector Laplacians. -/
theorem flowSpaceEquivEdgeFlow_laplacian₁ (X : FlowSpace A) :
    flowSpaceEquivEdgeFlow A (laplacian₁ A X) =
      GraphFlow.laplacian₁ (gameGraph A) (flowSpaceEquivEdgeFlow A X) := by
  change flowSpaceEquivEdgeFlow A ((curl A).adjoint (curl A X) +
    coboundary A ((coboundary A).adjoint X)) = _
  rw [map_add, adjoint_coboundary, flowSpaceEquivEdgeFlow_coboundary, adjoint_curl,
    ← adjoint_grad_flowSpaceEquivEdgeFlow]
  change flowSpaceEquivEdgeFlow A ((flowSpaceEquivEdgeFlow A).symm
    ((GraphFlow.curl (gameGraph A)).adjoint (curl A X))) + _ = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- Harmonic flows are exactly the simultaneous kernel of curl and divergence.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, Theorem 3.1. -/
theorem ker_laplacian₁ : (laplacian₁ A).ker = (curl A).ker ⊓ (divergence A).ker := by
  rw [laplacian₁, ker_hodgeLaplacian, adjoint_coboundary]

/-- A game is harmonic exactly when its differences are harmonic graph flows. -/
theorem mem_harmonicSubspace_iff_mem_ker_laplacian₁ {u : PayoffSpace A ℝ} :
    u ∈ harmonicSubspace A ↔ payoffDiff A u ∈ (laplacian₁ A).ker := by
  rw [ker_laplacian₁, Submodule.mem_inf, and_iff_right
    (show payoffDiff A u ∈ (curl A).ker from LinearMap.congr_fun (curl_comp_payoffDiff A) u)]
  rfl

/-- Game flows split orthogonally into gradients, harmonic flows and triangle
boundaries. The third component vanishes for payoff differences.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §3, Theorem 3.1. -/
theorem helmholtz :
    IsOrthogonalDecomposition (coboundary A).range (laplacian₁ A).ker (curl A).adjoint.range :=
  MathlibExtras.helmholtz (curl_comp_coboundary A)

end

end GameTheoryLib.PayoffSpace
