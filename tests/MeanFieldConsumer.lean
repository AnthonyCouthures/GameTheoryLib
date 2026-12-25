import GameTheoryLib.MeanField

open GameTheoryLib GameTheoryLib.MathlibExtras MeanFieldGame Convexity

variable {T : ℕ} {X A : Type*}

-- With constant payoffs every policy is an equilibrium, even on infinite types.
example (μ : StdSimplex ℝ ℕ) (P : Fin T → ℕ → ℕ → StdSimplex ℝ (ℕ × ℕ) → StdSimplex ℝ ℕ)
    (c : ℝ) (π : Policy T ℕ ℕ) : (MeanFieldGame.mk μ P fun _ _ _ _ => c).IsEquilibrium π := by
  intro π'
  simp only [value, iConvexComb_const, le_refl]

-- With one decision time there are no transitions, and a player's flow is one joint law.
example (G : MeanFieldGame 0 X A) (π : Policy 0 X A) (ν : Flow 0 X A) :
    G.occupation π ν = fun _ => joint G.initial (π 0) := by
  funext t
  obtain rfl : t = 0 := Fin.fin_one_eq_zero t
  exact occupation_zero

-- The state law of a flow follows the transitions, whatever the policy does.
example (G : MeanFieldGame T X A) (π : Policy T X A) (t : Fin T) :
    stateLaw (G.flow π t.succ) = G.nextState t (G.flow π t.castSucc) (G.flow π t.castSucc) := by
  rw [flow_succ, stateLaw_joint]

-- A larger tolerance keeps an approximate equilibrium.
example (G : MeanFieldGame T X A) {π : Policy T X A} (h : G.IsEquilibrium π) {ε : ℝ}
    (hε : 0 ≤ ε) : G.IsApproxEquilibrium ε π :=
  fun π' => (h π').trans (le_add_of_nonneg_right hε)

-- The state laws determine whether a flow comes from a policy, even with coupled transitions.
example (G : MeanFieldGame T X A) (m : Flow T X A) (h0 : stateLaw (m 0) = G.initial)
    (h : ∀ t : Fin T, stateLaw (m t.succ) = G.nextState t (m t.castSucc) (m t.castSucc)) :
    ∃ π, G.flow π = m :=
  self_mem_feasibleFlows_iff.mp ⟨h0, h⟩

-- Changing a policy at a state without mass does not change the joint law.
example [DecidableEq X] (μ : StdSimplex ℝ X) (κ : X → MixedStrategy A) (x : X)
    (hx : μ.weights x = 0) (p : MixedStrategy A) : joint μ (Function.update κ x p) = joint μ κ := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun ⟨y, a⟩ => ?_)
  rw [joint_weights, joint_weights]
  by_cases h : y = x
  · rw [h, hx, zero_mul, zero_mul]
  · rw [Function.update_of_ne h]

-- Two policies with the same flow are equilibria together.
example (G : MeanFieldGame T X A) {π π' : Policy T X A} (h : G.flow π = G.flow π') :
    G.IsEquilibrium π ↔ G.IsEquilibrium π' := by
  rw [isEquilibrium_iff_flow, isEquilibrium_iff_flow, h]

-- Strict monotonicity of the costs gives a unique population flow in equilibrium.
example [Fintype X] [Fintype A] (G : MeanFieldGame T X A) (hG : G.IsDecoupled)
    (h : StrictlyMonotoneOn G.flowSet G.costField) {π π' : Policy T X A}
    (hπ : G.IsEquilibrium π) (hπ' : G.IsEquilibrium π') : G.flow π = G.flow π' :=
  toVec_injective (congrArg Subtype.val
    ((hG.isEquilibrium_iff_solvesVI.mp hπ).unique (hG.isEquilibrium_iff_solvesVI.mp hπ') h))

-- If payoffs do not depend on the population, the game is monotone.
example (G : MeanFieldGame T X A) (h : ∀ t x a ν ν', G.payoff t x a ν = G.payoff t x a ν') :
    G.IsMonotone := by
  intro t ν ν'
  simp [crossGain, h t _ _ ν ν']

-- Strictness in the state law at each time determines all state laws.
example (G : MeanFieldGame T X A) (hG : G.IsDecoupled) (hm : G.IsMonotone)
    (hs : ∀ t, G.IsStrictAt t stateLaw) {π π' : Policy T X A} (h : G.IsEquilibrium π)
    (h' : G.IsEquilibrium π') (t : Fin (T + 1)) :
    stateLaw (G.flow π t) = stateLaw (G.flow π' t) :=
  eq_of_isStrictAt hG hm h h' (hs t)

-- Two equilibria of a monotone game are best replies to each other, in both directions.
example (G : MeanFieldGame T X A) (hG : G.IsDecoupled) (hm : G.IsMonotone)
    {π π' : Policy T X A} (h : G.IsEquilibrium π) (h' : G.IsEquilibrium π') :
    G.value (G.flow π') (G.flow π) = G.value (G.flow π') (G.flow π') :=
  value_eq_of_isMonotone hG hm h' h

-- A constant can be added to a potential.
example {G : MeanFieldGame T X A} {Φ : Fin (T + 1) → StdSimplex ℝ (X × A) → ℝ}
    (h : G.IsPotential Φ) (c : Fin (T + 1) → ℝ) : G.IsPotential fun t ν => Φ t ν + c t :=
  fun t ν ν' => (h t ν ν').add_const (c t)

-- With one decision time, a maximizer over all laws with the initial state law is an equilibrium.
example {G : MeanFieldGame 0 X A} (hG : G.IsDecoupled)
    {Φ : Fin 1 → StdSimplex ℝ (X × A) → ℝ} (h : G.IsPotential Φ) {π : Policy 0 X A}
    (hmax : ∀ ν, stateLaw ν = G.initial → Φ 0 ν ≤ Φ 0 (joint G.initial (π 0))) :
    G.IsEquilibrium π := by
  refine h.isEquilibrium_of_forall_le hG fun π' => ?_
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  exact hmax _ (stateLaw_joint ..)
