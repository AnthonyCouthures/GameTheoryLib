import GameTheoryLib.NormalForm.ZeroSum

open GameTheoryLib

example {U W : Type u} {C : Type v} [AddGroup C] [Preorder C] [AddLeftMono C] [AddRightMono C]
    (G : ZeroSumGame U W C) (u : U) (w : W) :
    G.IsSaddlePoint u w ↔
      G.toStrategicGame.IsNashEquilibrium (G.toTwoPlayerGame.profile u w) :=
  G.isSaddlePoint_iff_isNashEquilibrium u w

section ZeroSum

variable {U : Type u} {W : Type v} {C : Type w} (G : ZeroSumGame U W C) {u u' : U} {w w' : W}

example [Preorder C] (h : IsSaddlePointOn Set.univ Set.univ G.cost u w)
    (h' : G.IsSaddlePoint u' w') : G.IsSaddlePoint u w' ∧ G.IsSaddlePoint u' w :=
  ((G.isSaddlePoint_iff_isSaddlePointOn u w).mpr h).interchange h'

example [PartialOrder C] (h : G.IsSaddlePoint u w) (h' : G.IsSaddlePoint u' w') :
    G.cost u w' = G.cost u w :=
  (h.interchange h').1.cost_eq h

example [PartialOrder C] [Neg C] :
    G.toTwoPlayerGame.IsStackelbergResponse .optimistic u w ↔
      G.toTwoPlayerGame.IsStackelbergResponse .pessimistic u w :=
  (G.isStackelbergResponse_iff _ u w).trans (G.isStackelbergResponse_iff _ u w).symm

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

variable [AddGroup C] [LinearOrder C] [AddLeftMono C] [AddRightMono C]

example (rule : TieBreaking) (h : G.IsSaddlePoint u w) :
    G.toTwoPlayerGame.IsStackelbergEquilibrium rule u w :=
  (G.isStackelbergEquilibrium_iff rule u w).mpr
    ⟨((G.isSaddlePoint_iff u w).mp h).2, h.values_eq.2.symm⟩

-- A Stackelberg commitment secures the upper value against every column.
example {rule : TieBreaking} (h : G.toTwoPlayerGame.IsStackelbergEquilibrium rule u w) :
    ∀ y, G.cost u y ≤ G.upperValue := by
  obtain ⟨hw, heq⟩ := (G.isStackelbergEquilibrium_iff rule u w).mp h
  exact fun y => (hw y).trans_eq heq

example : G.toTwoPlayerGame.stackelbergValue .optimistic =
    G.toTwoPlayerGame.stackelbergValue .pessimistic := by
  rw [G.stackelbergValue_eq_neg_upperValue, G.stackelbergValue_eq_neg_upperValue]

end ZeroSum

section Mixed

open Convexity

variable {U : Type u} {W : Type v} (G : ZeroSumGame U W ℝ) (p : MixedStrategy U) (q : MixedStrategy W)

example (u : U) (w : W) : G.mixedExtension.cost (.single u) (.single w) = G.cost u w := by
  simp

example [Fintype U] [Fintype W] :
    G.mixedExtension.cost p q = ∑ u, ∑ w, p.weights u * q.weights w * G.cost u w :=
  G.expectedCost_eq_sum p q

example (w : W) : G.expectedCost p (.single w) = p.iConvexComb fun u => G.cost u w := by
  rw [G.expectedCost_eq_iConvexComb_right, iConvexComb_single]

example {ι : Type*} (r : MixedStrategy ι) (rows : ι → MixedStrategy U) :
    G.expectedCost (r.iConvexComb rows) q = r.iConvexComb fun i => G.expectedCost (rows i) q :=
  (G.isAffineMap_expectedCost_left q).map_iConvexComb r rows

example {ι : Type*} (r : MixedStrategy ι) (cols : ι → MixedStrategy W) :
    G.expectedCost p (r.iConvexComb cols) = r.iConvexComb fun i => G.expectedCost p (cols i) :=
  (G.isAffineMap_expectedCost_right p).map_iConvexComb r cols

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

section Minimax

variable {U : Type u} {W : Type v}

example {C : Type*} [ConditionallyCompleteLattice C] {G : ZeroSumGame U W C}
    {u : U} {w : W} (h : G.IsSaddlePoint u w)
    (hrow : ∀ x, BddAbove (Set.range (G.cost x)))
    (hcol : ∀ y, BddBelow (Set.range fun x => G.cost x y)) :
    (⨆ y, ⨅ x, G.cost x y) = ⨅ x, ⨆ y, G.cost x y :=
  (h.iSup_iInf_eq hcol).trans (h.iInf_iSup_eq hrow).symm

variable (G : ZeroSumGame U W ℝ)

-- A cost continuous on the feasible product supplies both slice hypotheses.
example [TopologicalSpace U] [AddCommGroup U] [Module ℝ U]
    [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]
    [TopologicalSpace W] [AddCommGroup W] [Module ℝ W]
    [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]
    {X : Set U} {Y : Set W} (hX : X.Nonempty) (kX : IsCompact X)
    (hY : Y.Nonempty) (kY : IsCompact Y)
    (hc : ContinuousOn (Function.uncurry G.cost) (X ×ˢ Y))
    (hconv : ∀ w ∈ Y, ConvexOn ℝ X (fun u => G.cost u w))
    (hconc : ∀ u ∈ X, ConcaveOn ℝ Y (G.cost u)) :
    ∃ u : X, ∃ w : Y, ∀ x : X, ∀ y : Y,
      G.cost u y ≤ G.cost u w ∧ G.cost u w ≤ G.cost x w := by
  obtain ⟨u, hu, w, hw, h⟩ := G.exists_isSaddlePointOn hX kX hY kY
    (fun w hw => hc.comp (Continuous.prodMk_left w).continuousOn fun _ hx => ⟨hx, hw⟩)
    (fun u hu => hc.comp (Continuous.prodMk_right u).continuousOn fun _ hy => ⟨hu, hy⟩)
    hconv hconc
  exact ⟨⟨u, hu⟩, ⟨w, hw⟩, fun x y => ⟨h u hu y y.2, h x x.2 w hw⟩⟩

variable [Finite U] [Finite W]

example (p : MixedStrategy U) : Continuous (G.expectedCost p) :=
  G.continuous_expectedCost.uncurry_left p

example {p : MixedStrategy U} {q : MixedStrategy W} (h : G.mixedExtension.IsSaddlePoint p q) :
    G.expectedCost p q = ⨅ x, ⨆ y, G.expectedCost x y :=
  (G.mixed_values_eq h).2.symm

variable [Nonempty U] [Nonempty W]

example : ∃ p q, ∀ p' q',
    G.expectedCost p q' ≤ G.expectedCost p q ∧ G.expectedCost p q ≤ G.expectedCost p' q := by
  obtain ⟨p, q, h⟩ := G.exists_mixed_saddlePoint
  exact ⟨p, q, fun p' q' => ⟨h p q', h p' q⟩⟩

example : (⨆ q, ⨅ p, G.mixedExtension.cost p q) = ⨅ p, ⨆ q, G.mixedExtension.cost p q :=
  G.mixed_minimax

end Minimax

section Quadratic

open Matrix ZeroSumGame

example {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    IsUnit G.saddleMatrix ∧ G.toZeroSumGame.IsSaddlePoint G.saddleRow G.saddleCol :=
  ⟨G.isUnit_saddleMatrix hR hS, G.isSaddlePoint_saddleRow_saddleCol hR hS⟩

example {m p : Type*} [Fintype m] [Fintype p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    ∃! q : (m → ℝ) × (p → ℝ), G.toZeroSumGame.IsSaddlePoint q.1 q.2 :=
  G.existsUnique_isSaddlePoint hR hS

example {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.cost G.saddleRow G.saddleCol =
      G.const - Sum.elim G.rowLin G.colLin ⬝ᵥ G.saddleMatrix⁻¹ *ᵥ Sum.elim G.rowLin G.colLin :=
  G.cost_saddleRow_saddleCol_eq_sub_inv hR hS

example {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : QuadraticGame m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef) :
    G.saddleCol =
      G.schurComplement⁻¹ *ᵥ (G.colLin - G.crossᵀ *ᵥ (G.rowQuad⁻¹ *ᵥ G.rowLin)) :=
  G.saddleCol_eq_schurComplement hR hS

example {n m p : Type*} [Fintype n] [Fintype m] [Fintype p]
    [DecidableEq n] [DecidableEq m] [DecidableEq p]
    (G : StateQuadraticGame n m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (hQ : G.stateQuad.IsSymm) (x : n → ℝ) :
    (G.atState x).toZeroSumGame.IsSaddlePoint (G.rowGain *ᵥ x) (G.colGain *ᵥ x) ∧
      (G.atState x).cost (G.rowGain *ᵥ x) (G.colGain *ᵥ x) = G.valueMatrix.toQuadraticForm' x ∧
      G.valueMatrix.IsSymm :=
  ⟨G.isSaddlePoint_gains hR hS x,
    G.cost_gains_eq_toQuadraticForm' hR hS x,
    G.isSymm_valueMatrix hR.isHermitian.isSymm hS.isHermitian.isSymm hQ⟩

example {n m p : Type*} [Fintype n] [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    (G : StateQuadraticGame n m p) (hR : G.rowQuad.PosDef) (hS : G.colQuad.PosDef)
    (hQ : G.stateQuad.IsSymm) (hzero : ∀ x u, 0 ≤ (G.atState x).cost u 0) :
    G.valueMatrix.PosSemidef :=
  G.posSemidef_valueMatrix_of_nonneg_zero hR hS hQ hzero

example {m p : Type*} {G₁ G₂ : QuadraticGame m p}
    (hR : G₁.rowQuad = G₂.rowQuad) (hS : G₁.colQuad = G₂.colQuad)
    (hM : G₁.cross = G₂.cross) (hr : G₁.rowLin = G₂.rowLin)
    (hs : G₁.colLin = G₂.colLin) (hc : G₁.const = G₂.const) : G₁ = G₂ := by
  ext1 <;> assumption

example {n m p : Type*} {G₁ G₂ : StateQuadraticGame n m p}
    (hR : G₁.rowQuad = G₂.rowQuad) (hS : G₁.colQuad = G₂.colQuad)
    (hM : G₁.cross = G₂.cross) (hLu : G₁.rowState = G₂.rowState)
    (hLw : G₁.colState = G₂.colState) (hQ : G₁.stateQuad = G₂.stateQuad) : G₁ = G₂ := by
  ext1 <;> assumption

end Quadratic
