import GameTheoryLib.MeanField
import GameTheoryLib.Population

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

-- If payoffs ignore the population, an equilibrium is an exact Nash equilibrium for any number of
-- players, also a single one.
example {G : MeanFieldGame T X A} (hG : G.IsDecoupled)
    (h : ∀ t x a ν ν', G.payoff t x a ν = G.payoff t x a ν') {π : Policy T X A}
    (hπ : G.IsEquilibrium π) (N : ℕ) [NeZero N] :
    (G.withHistory.finiteGame (Fin N)).IsApproxNashEquilibrium 0 fun _ => π.ignoreHistory := by
  have hr : G.IsPayoffLipschitz (fun _ => ()) 0 := fun t x a ν ν' => by simp [h t x a ν ν']
  simpa using hr.isApproxNashEquilibrium (ι := Fin N) le_rfl hG
    (isApproxEquilibrium_zero_iff.mpr hπ)

-- Two players who use the same policy move independently.
example {G : MeanFieldGame T X A} (hG : G.IsDecoupled) (π : Policy T X A) (t : Fin (T + 1))
    (z : Fin 2 → X × A) : (G.playersLaw (fun _ => π) t).weights z =
      (G.flow π t).weights (z 0) * (G.flow π t).weights (z 1) := by
  rw [hG.playersLaw_eq, independentProduct_weights, Fin.prod_univ_two]

-- With continuous payoffs and many players, no policy that uses the player's own state gains more
-- than `ε`.
example [Finite X] [Finite A] {G : MeanFieldGame T X A} (hG : G.IsDecoupled)
    (hc : ∀ t x a, Continuous (G.payoff t x a)) {π : Policy T X A} (hπ : G.IsEquilibrium π)
    {ε : ℝ} (hε : 0 < ε) : ∃ N₀, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      (G.finiteGame (Fin N)).IsApproxNashEquilibrium ε fun _ => π := by
  obtain ⟨N₀, h⟩ := hG.exists_forall_isApproxNashEquilibrium hc
    (isApproxEquilibrium_zero_iff.mpr hπ) hε
  exact ⟨N₀, fun N _ hN => hG.isApproxNashEquilibrium_of_withHistory (h N hN)⟩

-- An affine payoff in one decision time: the error is the oscillation of the coefficients over `N`.
example {G : MeanFieldGame 0 X A} (hG : G.IsDecoupled) (f : X × A → ℝ)
    (hr : ∀ t x a ν, G.payoff t x a ν = ν.iConvexComb f) (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    {π : Policy 0 X A} (hπ : G.IsEquilibrium π) (N : ℕ) [NeZero N] :
    (G.withHistory.finiteGame (Fin N)).IsApproxNashEquilibrium (2 / N)
      fun _ => π.ignoreHistory := by
  have h := hG.isApproxNashEquilibrium_of_affine (ι := Fin N) (C := fun _ _ _ => f) (D := 1) hr
    (fun _ _ _ z z' => abs_sub_le_iff.mpr
      ⟨by linarith [(hf z).2, (hf z').1], by linarith [(hf z').2, (hf z).1]⟩)
    (isApproxEquilibrium_zero_iff.mpr hπ)
  simpa using h

section BestReplyAveraging

variable {G : MeanFieldGame T X A} {Φ : Fin (T + 1) → StdSimplex ℝ (X × A) → ℝ} {γ : ℕ → ℝ}
  {π β : ℕ → Policy T X A}

-- A run that starts in equilibrium has error zero in this round.
example (h : G.IsBestReplyRun γ π β) (h0 : G.IsEquilibrium (π 0)) :
    G.replyGain (π 0) (β 0) ≤ 0 :=
  h.isApproxEquilibrium_iff.mp (isApproxEquilibrium_zero_iff.mpr h0)

-- For each tolerance, some run reaches it, with an explicit number of rounds. Here `L = 1`,
-- there are two decision times, and `1598` rounds give the tolerance `2 / 5`.
example [Fintype X] [Fintype A] {G : MeanFieldGame 1 X A}
    {Φ : Fin 2 → StdSimplex ℝ (X × A) → ℝ} (hG : G.IsDecoupled) (hΦ : G.IsPotential Φ)
    (hc : ∀ t, IsConcaveOnSimplex (Φ t)) (hr : G.IsPayoffLipschitz id 1) (π₀ : Policy 1 X A) :
    ∃ π, G.IsApproxEquilibrium (2 / 5) π := by
  obtain ⟨π, β, -, h⟩ := hG.exists_isBestReplyRun (γ := fun k => 2 / (k + 2))
    (div_add_mem_Icc zero_le_two) π₀
  have hK := h.isApproxEquilibrium_last hG hΦ hr zero_le_one hc (fun _ => rfl) (K := 1598)
    (by norm_num)
  have hsqrt : √((1598 : ℕ) + 2 : ℝ) = 40 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hsqrt] at hK
  norm_num at hK
  exact ⟨_, hK⟩

-- One of the first sixteen rounds is good. It is the round with the smallest gain.
example [Fintype X] [Fintype A] (h : G.IsBestReplyRun γ π β) (hG : G.IsDecoupled)
    (hΦ : G.IsPotential Φ) (hc : ∀ t, IsConcaveOnSimplex (Φ t)) (hr : G.IsPayoffLipschitz id 1)
    (hγ : ∀ k, γ k = 3 / (k + 3)) :
    ∃ k < 16, G.IsApproxEquilibrium ((T + 1) * (48 / 25)) (π k) := by
  obtain ⟨k, hk, hmin⟩ := (Finset.range 16).exists_min_image
    (fun k => G.replyGain (π k) (β k)) ⟨0, by simp⟩
  have hK := h.isApproxEquilibrium_best hG hΦ hr zero_le_one hc hγ (K := 16) (by norm_num)
    fun j hj => hmin j (Finset.mem_range.mpr hj)
  refine ⟨k, Finset.mem_range.mp hk, fun π' => (hK π').trans_eq ?_⟩
  push_cast
  ring

-- Without concavity, constant weights over four rounds also give a bound with `N` players.
example [Fintype X] [Fintype A] (h : G.IsBestReplyRun γ π β) (hG : G.IsDecoupled)
    (hΦ : G.IsPotential Φ) (hr : G.IsPayoffLipschitz id 1) (hγ : ∀ k, γ k = 1 / 2) (N : ℕ)
    [NeZero N] : ∃ k < 4, (G.withHistory.finiteGame (Fin N)).IsApproxNashEquilibrium
      ((∑ t, Φ t (G.flow (π 4) t) - ∑ t, Φ t (G.flow (π 0) t) + 2 * (T + 1)) / 2 +
        (T + 1) * (2 * √(((Fintype.card (X × A) : ℝ) - 1) / N) + 2 / N))
      fun _ => (π k).ignoreHistory := by
  have hs : √((4 : ℕ) : ℝ) = 2 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  obtain ⟨k, hk, hmin⟩ := (Finset.range 4).exists_min_image
    (fun k => G.replyGain (π k) (β k)) ⟨0, by simp⟩
  have hK := h.isApproxNashEquilibrium_of_const (ι := Fin N) hG hΦ hr zero_le_one (K := 4)
    (by norm_num) (by rwa [hs]) fun j hj => hmin j (Finset.mem_range.mpr hj)
  rw [hs, Fintype.card_fin, mul_one, mul_one] at hK
  exact ⟨k, Finset.mem_range.mp hk, hK⟩

end BestReplyAveraging

section Existence

variable [Finite X] [Finite A] [Nonempty A]

-- If transitions do not depend on the population and payoffs are continuous, then many players have
-- an approximate Nash equilibrium in which everybody uses the same policy.
example {G : MeanFieldGame T X A} (hG : G.IsDecoupled) (hc : ∀ t x a, Continuous (G.payoff t x a))
    {ε : ℝ} (hε : 0 < ε) : ∃ (π : Policy T X A) (N₀ : ℕ), ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      (G.withHistory.finiteGame (Fin N)).IsApproxNashEquilibrium ε fun _ => π.ignoreHistory := by
  obtain ⟨π, hπ⟩ := exists_isEquilibrium (G := G)
    (fun t x a => continuous_iff_continuousAt.mpr fun ν =>
      continuousAt_const.congr (.of_forall fun ν' => hG t x a ν ν')) hc
  obtain ⟨N₀, h⟩ := hG.exists_forall_isApproxNashEquilibrium hc
    (isApproxEquilibrium_zero_iff.mpr hπ) hε
  exact ⟨π, N₀, h⟩

-- The next state can be the state of a random member of the population.
example (μ : StdSimplex ℝ X) (r : X → A → ℝ) :
    ∃ π, (MeanFieldGame.mk (T := T) μ (fun _ _ _ ν => stateLaw ν)
      fun _ x a _ => r x a).IsEquilibrium π :=
  exists_isEquilibrium (fun _ _ _ => StdSimplex.continuous_map ℝ _) fun _ _ _ => continuous_const

end Existence

section Population

-- With finitely many initial states, a mean field game with one decision time has an equilibrium
-- exactly when its population game has one.
example [Finite X] {G : MeanFieldGame 0 X A} :
    (∃ π, G.IsEquilibrium π) ↔ ∃ y, G.toPopulationGame.IsNashEquilibrium y := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨y, rfl⟩ := exists_planPolicy_eq π
    exact ⟨y, isNashEquilibrium_toPopulationGame_iff.mpr hπ⟩
  · rintro ⟨y, hy⟩
    exact ⟨_, isNashEquilibrium_toPopulationGame_iff.mp hy⟩

-- A contractive population game with continuous payoffs has an equilibrium as a mean field game.
example [Finite A] [Nonempty A] {G : PopulationGame A} (h : G.IsContractive)
    (hG : ∀ a, Continuous fun x => G.payoff x a) : ∃ π, G.toMeanFieldGame.IsEquilibrium π := by
  obtain ⟨x, hx⟩ := h.exists_isNashEquilibrium hG
  exact ⟨fun _ _ => x, PopulationGame.isEquilibrium_toMeanFieldGame_iff.mpr hx⟩

-- The results on monotone mean field games apply to contractive population games.
example {G : PopulationGame A} (h : G.IsContractive) {π π' : Policy 0 Unit A}
    (hπ : G.toMeanFieldGame.IsEquilibrium π) (hπ' : G.toMeanFieldGame.IsEquilibrium π') :
    G.toMeanFieldGame.value (G.toMeanFieldGame.flow π) (G.toMeanFieldGame.flow π') =
      G.toMeanFieldGame.value (G.toMeanFieldGame.flow π) (G.toMeanFieldGame.flow π) :=
  value_eq_of_isMonotone (fun t => t.elim0) (PopulationGame.isMonotone_toMeanFieldGame_iff.mpr h)
    hπ hπ'

-- A mean field game with one decision time and monotone, continuous payoffs has an equilibrium. This
-- follows from the theorem on contractive population games.
example [Finite X] [Finite A] [Nonempty A] {G : MeanFieldGame 0 X A} (h : G.IsMonotone)
    (hG : ∀ x a, Continuous (G.payoff 0 x a)) : ∃ π, G.IsEquilibrium π := by
  obtain ⟨y, hy⟩ := h.isContractive_toPopulationGame.exists_isNashEquilibrium
    (continuous_payoff_toPopulationGame hG)
  exact ⟨_, isNashEquilibrium_toPopulationGame_iff.mp hy⟩

-- The population game can be contractive if the mean field game is not monotone. Everybody starts in
-- the state `true` and has one action, so there is only one plan. But payoffs increase with the share
-- of the player's own state.
example : ∃ G : MeanFieldGame 0 Bool Unit, G.toPopulationGame.IsContractive ∧ ¬ G.IsMonotone := by
  refine ⟨⟨.single true, fun t => t.elim0, fun _ x a ν => ν.weights (x, a)⟩, fun x y => ?_,
    fun h => ?_⟩
  · have hxy : x = y := StdSimplex.weights_inj.mp (Finsupp.ext fun f => by
      have hx := x.total
      have hy := y.total
      rw [Finsupp.sum_fintype _ _ (by simp), Fintype.sum_unique] at hx hy
      rw [Subsingleton.elim f default, hx, hy])
    rw [hxy]
  · have := h 0 (.single (true, ())) (.single (false, ()))
    norm_num [crossGain] at this

-- With continuous payoffs, a strict best reply to itself is an evolutionarily stable plan.
example [Finite X] [Finite A] {G : MeanFieldGame 0 X A}
    (hG : ∀ x a, Continuous (G.payoff 0 x a)) {f : X → A}
    (h : ∀ g, g ≠ f → G.toPopulationGame.payoff (.single f) g <
      G.toPopulationGame.payoff (.single f) f) :
    G.toPopulationGame.IsEvolutionarilyStable (.single f) :=
  PopulationGame.isEvolutionarilyStable_single (continuous_payoff_toPopulationGame hG) h

end Population
