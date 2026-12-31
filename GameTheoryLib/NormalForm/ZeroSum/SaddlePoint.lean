module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.SaddlePoint

import Mathlib.Data.Fintype.Lattice

/-!
# Pure saddle points and security values

The row player minimizes cost and the column player maximizes it. Interchanging
components of two saddles needs only a preorder. For finite nonempty action
types, lattice operations suffice to compare the values. A linear order ensures
that each player has an action attaining their security bound.
-/

namespace GameTheoryLib.ZeroSumGame

@[expose] public section

universe u v w u'

variable {U : Type u} {W : Type v} {C : Type w} {G : ZeroSumGame U W C} {u u' : U} {w w' : W}

/-- A pure saddle is a Mathlib saddle on the full action sets. -/
theorem isSaddlePoint_iff_isSaddlePointOn [Preorder C] (G : ZeroSumGame U W C) (u : U) (w : W) :
    G.IsSaddlePoint u w ↔ IsSaddlePointOn Set.univ Set.univ G.cost u w := by
  simp [IsSaddlePoint, IsSaddlePointOn]

/-- The row of either saddle and the column of the other form another saddle.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Corollary 2.1. -/
theorem IsSaddlePoint.interchange [Preorder C] (h : G.IsSaddlePoint u w)
    (h' : G.IsSaddlePoint u' w') : G.IsSaddlePoint u w' ∧ G.IsSaddlePoint u' w := by
  simp only [isSaddlePoint_iff_isSaddlePointOn] at h h' ⊢
  exact ⟨h.swap_left (Set.mem_univ _) (Set.mem_univ _) h',
    h.swap_right (Set.mem_univ _) (Set.mem_univ _) h'⟩

/-- All pure saddles have the same cost, even for infinite action types.

Reference: LaValle, *Planning Algorithms* (2006), §9.3.2. -/
theorem IsSaddlePoint.cost_eq [PartialOrder C] (h : G.IsSaddlePoint u w)
    (h' : G.IsSaddlePoint u' w') : G.cost u w = G.cost u' w' :=
  le_antisymm ((h u' w).trans (h' u' w)) ((h' u w').trans (h u w'))

/-- For any fixed row, the maximizer has a column attaining the maximum cost in that row. -/
theorem exists_max_cost_in_row [Finite W] [Nonempty W] [LinearOrder C]
    (G : ZeroSumGame U W C) (u : U) : ∃ w, ∀ w', G.cost u w' ≤ G.cost u w :=
  Finite.exists_max (G.cost u)

variable [Finite U] [Nonempty U] [Finite W] [Nonempty W]

section Lattice

variable [Lattice C]

attribute [local instance] Fintype.ofFinite

/-- The lower value is the join of the column meets. For linearly ordered costs
this is the maximum, over columns, of the minimum cost in each column. -/
noncomputable def lowerValue (G : ZeroSumGame U W C) : C :=
  Finset.univ.sup' Finset.univ_nonempty fun w =>
    Finset.univ.inf' Finset.univ_nonempty fun u => G.cost u w

/-- The upper value is the meet of the row joins. For linearly ordered costs
this is the minimum, over rows, of the maximum cost in each row. -/
noncomputable def upperValue (G : ZeroSumGame U W C) : C :=
  Finset.univ.inf' Finset.univ_nonempty fun u =>
    Finset.univ.sup' Finset.univ_nonempty (G.cost u)

/-- Mapping actions into another game with no greater costs cannot increase
the upper security value. -/
theorem upperValue_le_of_map {U' : Type u'} [Finite U'] [Nonempty U']
    {H : ZeroSumGame U' W C} (f : U → U')
    (h : ∀ u w, H.cost (f u) w ≤ G.cost u w) :
    H.upperValue ≤ G.upperValue := by
  refine Finset.le_inf' _ _ fun u _ =>
    Finset.inf'_le_of_le _ (Finset.mem_univ (f u))
      (Finset.sup'_le _ _ fun w _ =>
        (h u w).trans (Finset.le_sup' (G.cost u) (Finset.mem_univ w)))

/-- The lower value never exceeds the upper value. Each entry lies between
the meet of its column and the join of its row.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Theorem 2.1(iii). -/
theorem lowerValue_le_upperValue (G : ZeroSumGame U W C) : G.lowerValue ≤ G.upperValue := by
  refine Finset.sup'_le _ _ fun w _ => Finset.le_inf' _ _ fun u _ => ?_
  exact (Finset.inf'_le _ (Finset.mem_univ u)).trans (Finset.le_sup' _ (Finset.mem_univ w))

/-- At a pure saddle both values equal its cost.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Theorem 2.2(iii). -/
theorem IsSaddlePoint.values_eq (h : G.IsSaddlePoint u w) :
    G.lowerValue = G.cost u w ∧ G.upperValue = G.cost u w := by
  have hl : G.cost u w ≤ G.lowerValue :=
    Finset.le_sup'_of_le _ (Finset.mem_univ w) (Finset.le_inf' _ _ fun a _ => h a w)
  have hu : G.upperValue ≤ G.cost u w :=
    Finset.inf'_le_of_le _ (Finset.mem_univ u) (Finset.sup'_le _ _ fun b _ => h u b)
  have hgap := G.lowerValue_le_upperValue
  exact ⟨le_antisymm (hgap.trans hu) hl, le_antisymm hu (hl.trans hgap)⟩

end Lattice

section LinearOrder

variable [LinearOrder C] (G : ZeroSumGame U W C)

/-- The maximizer can guarantee a cost of at least `c` exactly when `c` is at
most the lower value. -/
theorem le_lowerValue_iff {c : C} : c ≤ G.lowerValue ↔ ∃ w, ∀ u, c ≤ G.cost u w := by
  simp [lowerValue]

/-- The minimizer can guarantee a cost of at most `c` exactly when `c` is at
least the upper value. -/
theorem upperValue_le_iff {c : C} : G.upperValue ≤ c ↔ ∃ u, ∀ w, G.cost u w ≤ c := by
  simp [upperValue]

/-- The maximizer has a pure action securing the lower value.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Theorem 2.1(ii). -/
theorem exists_lowerValue_le_cost : ∃ w, ∀ u, G.lowerValue ≤ G.cost u w :=
  G.le_lowerValue_iff.mp le_rfl

/-- The minimizer has a pure action securing the upper value.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), Theorem 2.1(ii). -/
theorem exists_cost_le_upperValue : ∃ u, ∀ w, G.cost u w ≤ G.upperValue :=
  G.upperValue_le_iff.mp le_rfl

/-- The lower and upper values coincide exactly when a pure saddle exists.
When they coincide, any row and column securing the respective bounds work.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.), §2.2, Theorem 2.2. -/
theorem lowerValue_eq_upperValue_iff :
    G.lowerValue = G.upperValue ↔ ∃ u w, G.IsSaddlePoint u w := by
  constructor
  · intro heq
    obtain ⟨u, hu⟩ := G.exists_cost_le_upperValue
    obtain ⟨w, hw⟩ := G.exists_lowerValue_le_cost
    exact ⟨u, w, fun a b => (hu b).trans (heq.ge.trans (hw a))⟩
  · rintro ⟨u, w, h⟩
    obtain ⟨hl, hu⟩ := h.values_eq
    exact hl.trans hu.symm

end LinearOrder

end

end GameTheoryLib.ZeroSumGame
