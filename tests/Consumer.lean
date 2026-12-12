import Lean4Games

open Lean4Games

example {N U : Type*} [DecidableEq N] [LinearOrder U]
    (G : StrategicGame N U) [∀ i, Fintype (G.strategy i)]
    (h : G.IsDominanceSolvable) :
    ∃! σ : G.Profile, ¬ ∃ τ, G.Improves σ τ := by
  simpa only [isNash_iff_no_improvement] using
    existsUnique_nash_of_dominanceSolvable h

example {U W : Type u} {C : Type v} [AddGroup C] [Preorder C] [AddLeftMono C] [AddRightMono C]
    (G : ZeroSumGame U W C) (u : U) (w : W) :
    G.IsSaddlePoint u w ↔
      G.toStrategicGame.IsNashEquilibrium (G.toTwoPlayerGame.profile u w) :=
  G.isSaddlePoint_iff_isNashEquilibrium u w

section ZeroSum

variable {U W : Type u} {C : Type v} (G : ZeroSumGame U W C) {u u' : U} {w w' : W}

example [Preorder C] (h : IsSaddlePointOn Set.univ Set.univ G.cost u w)
    (h' : G.IsSaddlePoint u' w') : G.IsSaddlePoint u w' ∧ G.IsSaddlePoint u' w :=
  ((G.isSaddlePoint_iff_isSaddlePointOn u w).mpr h).interchange h'

example [PartialOrder C] (h : G.IsSaddlePoint u w) (h' : G.IsSaddlePoint u' w') :
    G.cost u w' = G.cost u w :=
  (h.interchange h').1.cost_eq h

variable [Finite U] [Nonempty U] [Finite W] [Nonempty W]

example [Lattice C] (h : G.IsSaddlePoint u w) : G.lowerValue = G.upperValue :=
  h.values_eq.1.trans h.values_eq.2.symm

example [LinearOrder C] : ∃ u w, G.lowerValue ≤ G.cost u w ∧ G.cost u w ≤ G.upperValue := by
  obtain ⟨u, hu⟩ := G.exists_cost_le_upperValue
  obtain ⟨w, hw⟩ := G.exists_lowerValue_le_cost
  exact ⟨u, w, hw u, hu w⟩

example [LinearOrder C] {c : C} (hu : ∃ u, ∀ w, G.cost u w ≤ c)
    (hw : ∃ w, ∀ u, c ≤ G.cost u w) : ∃ u w, G.IsSaddlePoint u w ∧ G.cost u w = c := by
  have hl := G.le_lowerValue_iff.mpr hw
  have hh := G.upperValue_le_iff.mpr hu
  obtain ⟨u, w, h⟩ := G.lowerValue_eq_upperValue_iff.mp
    (le_antisymm G.lowerValue_le_upperValue (hh.trans hl))
  obtain ⟨h₁, h₂⟩ := h.values_eq
  exact ⟨u, w, h, le_antisymm (h₂.ge.trans hh) (hl.trans h₁.le)⟩

end ZeroSum

section Mixed

open Convexity

example {ι R : Type*} [Ring R] [PartialOrder R] [IsStrictOrderedRing R]
    (p q r : StdSimplex R ι) (f : ι → R)
    (hmin : ∀ i ∈ p.weights.support, ∀ j, f i ≤ f j)
    (hmax : ∀ i ∈ q.weights.support, ∀ j, f j ≤ f i) :
    p.iConvexComb f ≤ r.iConvexComb f ∧ r.iConvexComb f ≤ q.iConvexComb f :=
  ⟨(iConvexComb_min_iff p f).mpr hmin r, (iConvexComb_max_iff q f).mpr hmax r⟩

variable {U W : Type u} (G : ZeroSumGame U W ℝ) (p : MixedStrategy U) (q : MixedStrategy W)

example (u : U) (w : W) : G.mixedExtension.cost (.single u) (.single w) = G.cost u w := by
  simp

example [Fintype U] [Fintype W] :
    G.mixedExtension.cost p q = ∑ u, ∑ w, p.weights u * q.weights w * G.cost u w :=
  G.expectedCost_eq_sum p q

example (w : W) : G.expectedCost p (.single w) = p.iConvexComb fun u => G.cost u w := by
  rw [G.expectedCost_eq_iConvexComb_right, iConvexComb_single]

example : G.mixedExtension.IsSaddlePoint p q ↔
    (∀ u ∈ p.weights.support, ∀ u',
      G.expectedCost (.single u) q ≤ G.expectedCost (.single u') q) ∧
    (∀ w ∈ q.weights.support, ∀ w',
      G.expectedCost p (.single w') ≤ G.expectedCost p (.single w)) := by
  rw [G.mixedExtension.isSaddlePoint_iff]
  exact and_congr (G.minimizes_expectedCost_iff p q) (G.maximizes_expectedCost_iff p q)

example (h : G.mixedExtension.IsSaddlePoint p q) {u v : U}
    (hlt : G.expectedCost (.single v) q < G.expectedCost (.single u) q) :
    p.weights u = 0 := by
  have hmin := ((G.mixedExtension.isSaddlePoint_iff p q).mp h).1
  by_contra hu
  exact hlt.not_ge ((G.minimizes_expectedCost_iff p q).mp hmin u
    (Finsupp.mem_support_iff.mpr hu) v)

end Mixed
