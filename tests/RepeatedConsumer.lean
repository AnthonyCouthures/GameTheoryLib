import GameTheoryLib.Repeated

open GameTheoryLib StochasticGame MeasureTheory

section ArbitraryGame

variable {S U W : Type*} (G : StochasticGame S U W) (s : S)
  (σ : Strategy S U W U) (τ : Strategy S U W W) (v : S → ℝ)

example (p : MixedStrategy U) (q : MixedStrategy W) :
    (G.stepDist s p q).iConvexComb (fun z => G.cost s z.row z.col + G.discount * v z.next) =
      (G.auxiliary v s).expectedCost p q :=
  G.stepDist_auxiliary v s p q

variable [Finite U] [Finite W] [Finite S]

example : IsProbabilityMeasure (G.pathMeasure s σ τ) := inferInstance

example : Integrable (G.total s) (G.pathMeasure s σ τ) := G.integrable_total s

example : G.estimate s σ τ v 1 =
    (G.auxiliary v s).expectedCost (σ 0 (s, Fin.elim0)) (τ 0 (s, Fin.elim0)) :=
  G.estimate_one s σ τ v

-- A one-step equation suffices even for two nonstationary strategies.
example (h : ∀ n a, (G.auxiliary v (current a)).expectedCost (σ n a) (τ n a) = v (current a)) :
    G.discountedCost s σ τ = v s :=
  G.discountedCost_eq_of_auxiliary_eq s σ τ v h

variable [Nonempty U] [Nonempty W]

example (h : G.shapley v = v) : v = G.value := (G.value_eq_of_fixedPoint h).symm

-- The same mixtures work against every behavioral deviation in every initial state.
example : ∃ (p : S → MixedStrategy U) (q : S → MixedStrategy W),
    ∀ s σ τ, G.discountedCost s (stationary p) τ ≤ G.value s ∧
      G.value s ≤ G.discountedCost s σ (stationary q) := by
  obtain ⟨p, q, h⟩ := G.exists_auxiliary_saddles G.value
  exact ⟨p, q, fun s σ τ => G.stationary_guarantees s σ τ h⟩

example : ∃ (p : S → MixedStrategy U) (q : S → MixedStrategy W),
    (G.strategyGame s).IsSaddlePoint (stationary p) (stationary q) ∧
      G.discountedCost s (stationary p) (stationary q) = G.value s := by
  obtain ⟨p, q, h⟩ := G.exists_stationary_saddle
  exact ⟨p, q, h s⟩

end ArbitraryGame

section Bounds

variable {S U W : Type*} [Fintype S] [Fintype U] [Fintype W]
  (G : StochasticGame S U W) (s : S) (σ : Strategy S U W U) (τ : Strategy S U W W)

example (n : ℕ) (v : S → ℝ) :
    ‖G.estimate s σ τ v n - G.discountedCost s σ τ‖ ≤
      G.discount ^ n * (‖G.cost‖ / (1 - G.discount) + ‖v‖) :=
  G.estimate_error s σ τ v n

-- At discount zero even a one-step truncation has no error.
example (h : G.discount = 0) (v : S → ℝ) :
    G.discountedCost s σ τ =
      (G.auxiliary v s).expectedCost (σ 0 (s, Fin.elim0)) (τ 0 (s, Fin.elim0)) := by
  have he := G.estimate_error s σ τ v 1
  rw [h, pow_one, zero_mul, norm_le_zero_iff, sub_eq_zero, G.estimate_one] at he
  exact he.symm

example [Nonempty U] [Nonempty W] (v w : S → ℝ) :
    ‖G.shapley v - G.shapley w‖ ≤ G.discount * ‖v - w‖ :=
  G.norm_shapley_sub_le v w

end Bounds
