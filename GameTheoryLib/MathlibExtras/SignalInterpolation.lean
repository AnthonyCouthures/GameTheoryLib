module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Interpolation of expectations under finite signal laws

Two families of laws with a common mixture have one automatic linear
relation. Omitting a positive-weight row turns interpolation of compatible
expectations into ordinary row independence.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity

variable {A B Y K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {p : StdSimplex K A} {q : StdSimplex K B} {P : A → StdSimplex K Y} {Q : B → StdSimplex K Y}

/-- A missing entry of a finite average is determined if its weight is nonzero. -/
theorem eq_of_iConvexComb_eq_of_eq_except {f g : A → K} {a : A} (ha : a ∈ p.weights.support)
    (he : p.iConvexComb f = p.iConvexComb g) (ho : ∀ i, i ≠ a → f i = g i) : f a = g a := by
  classical
  have h : (fun i => f i - g i) = fun i => if i = a then f a - g a else 0 := by
    funext i
    split
    · subst i
      rfl
    · simp [ho i ‹i ≠ a›]
  have hz : p.iConvexComb (fun i => f i - g i) = 0 := by rw [iConvexComb_sub, he, sub_self]
  rw [h, iConvexComb_ite] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (Finsupp.mem_support_iff.mp ha))

variable [Finite Y]

/-- Independent probability rows can interpolate arbitrary prescribed means. -/
theorem exists_iConvexComb_eq_of_linearIndependent
    (h : LinearIndependent K (fun a y => (P a).weights y)) (u : A → K) :
    ∃ f : Y → K, ∀ a, (P a).iConvexComb f = u a := by
  let := Fintype.ofFinite Y
  let M := Matrix.of (fun a y => (P a).weights y)
  obtain ⟨f, hf⟩ := LinearIndependent.mulVec_surjective (M := M) h u
  refine ⟨f, fun a => ?_⟩
  rw [iConvexComb_eq_univ_sum]
  exact congrFun hf a

/-- Interpolation characterizes linear independence of finite probability rows. -/
theorem linearIndependent_weights_iff [Finite A] :
    LinearIndependent K (fun a y => (P a).weights y) ↔
      ∀ u : A → K, ∃ f : Y → K, ∀ a, (P a).iConvexComb f = u a := by
  refine ⟨exists_iConvexComb_eq_of_linearIndependent, fun h => ?_⟩
  let := Fintype.ofFinite Y
  let := Fintype.ofFinite A
  let M := Matrix.of (fun a y => (P a).weights y)
  have hs : Function.Surjective M.mulVec := by
    intro u
    obtain ⟨f, hf⟩ := h u
    refine ⟨f, funext fun a => ?_⟩
    rw [← hf a, iConvexComb_eq_univ_sum]
    rfl
  change LinearIndependent K M.row
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← M.rank_eq_finrank_span_row]
  exact (Matrix.mulVec_surjective_iff_rank_eq_card.mp hs).symm

/-- If the two mixtures agree, the only compatibility condition is equality
of the two prescribed averages whenever deleting one supported row leaves
an independent family. -/
theorem exists_common_iConvexComb {b : B} (hb : b ∈ q.weights.support)
    (h : LinearIndependent K (Sum.elim (fun a y => (P a).weights y)
      (fun j : {j // j ≠ b} => fun y => (Q j).weights y)))
    (hm : ∀ f : Y → K, (p.iConvexComb fun a => (P a).iConvexComb f) =
      q.iConvexComb fun j => (Q j).iConvexComb f)
    {u : A → K} {v : B → K} (hu : p.iConvexComb u = q.iConvexComb v) :
    ∃ f : Y → K, (∀ a, (P a).iConvexComb f = u a) ∧ ∀ j, (Q j).iConvexComb f = v j := by
  let rows := Sum.elim P (fun j : {j // j ≠ b} => Q j)
  have hl : LinearIndependent K (fun a y => (rows a).weights y) := by
    convert! h using 1
    funext a
    cases a <;> rfl
  obtain ⟨f, hf⟩ := exists_iConvexComb_eq_of_linearIndependent hl
    (Sum.elim u (fun j => v j.val))
  have hi (a) : (P a).iConvexComb f = u a := hf (.inl a)
  have hj (j) (hne : j ≠ b) : (Q j).iConvexComb f = v j := hf (.inr ⟨j, hne⟩)
  refine ⟨f, hi, fun j => ?_⟩
  by_cases he : j = b
  · subst j
    apply eq_of_iConvexComb_eq_of_eq_except hb _ hj
    rw [← hm, funext hi, hu]
  · exact hj j he

end

end GameTheoryLib.MathlibExtras
