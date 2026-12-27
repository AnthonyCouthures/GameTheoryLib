module

public import GameTheoryLib.MathlibExtras.FrankWolfe
public import GameTheoryLib.MeanField.FinitePopulation
public import GameTheoryLib.MeanField.Potential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Policies computed by averaging best replies

In each round, take a best reply to the current population flow and mix its flow
into the population flow. With transitions that do not depend on the population,
this is Frank–Wolfe on the set of flows. With plain averages it is fictitious
play, but the bounds here use other weights. The Frank–Wolfe gap of a round is
the most that a single player can gain in the mean field game, so a bound on the
gap makes the policy of this round an approximate equilibrium.

The payoffs need a potential and a Lipschitz bound `L` in the `ℓ¹` distance. The
curvature of the total potential is then at most `4 L (T + 1)`, whatever the
number of states and actions. With `N` players, the error of the computed policy
and the error of the finite population add up.

The bound for the last round is known for discounted games, and the other two are
known kinds of bounds for Frank–Wolfe. The constants here are explicit and for a
finite horizon.
-/

namespace GameTheoryLib.MeanFieldGame

public section

open Convexity MathlibExtras Set
open scoped RealInnerProductSpace

variable {T : ℕ} {X A Y : Type*} [Fintype Y] {G : MeanFieldGame T X A}
  {Φ : Fin (T + 1) → StdSimplex ℝ (X × A) → ℝ} {s : X × A → Y} {L : ℝ}

omit [Fintype Y] in
/-- Along the path between two laws, the potential has a right derivative at each point. It is
the difference of the average payoffs under the two laws, in the environment at this point. -/
theorem IsPotential.hasDerivWithinAt_mix (hΦ : G.IsPotential Φ) (t : Fin (T + 1))
    (ν ν' : StdSimplex ℝ (X × A)) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    HasDerivWithinAt (fun v => Φ t (mix ν ν' v))
      ((ν'.iConvexComb fun z => G.payoff t z.1 z.2 (mix ν ν' u)) -
        ν.iConvexComb fun z => G.payoff t z.1 z.2 (mix ν ν' u)) (Ici u) u := by
  have h1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hline : HasDerivWithinAt (fun v : ℝ => (v - u) / (1 - u)) (1 / (1 - u)) (Icc u 1) u :=
    (HasDerivAt.div_const ((hasDerivAt_id' u).sub_const u) (1 - u)).hasDerivWithinAt
  have hmaps : MapsTo (fun v : ℝ => (v - u) / (1 - u)) (Icc u 1) (Icc 0 1) := fun v hv =>
    ⟨div_nonneg (sub_nonneg.mpr hv.1) h1.le, (div_le_one h1).mpr (sub_le_sub_right hv.2 u)⟩
  have h : HasDerivWithinAt (fun v => Φ t (mix (mix ν ν' u) ν' v))
      (G.lawGain t (mix ν ν' u) ν') (Icc 0 1) ((u - u) / (1 - u)) := by
    simpa only [sub_self, zero_div] using hΦ t (mix ν ν' u) ν'
  have hcomp := h.comp u hline hmaps
  have hgain : G.lawGain t (mix ν ν' u) ν' * (1 / (1 - u)) =
      (ν'.iConvexComb fun z => G.payoff t z.1 z.2 (mix ν ν' u)) -
        ν.iConvexComb fun z => G.payoff t z.1 z.2 (mix ν ν' u) := by
    rw [lawGain, iConvexComb_mix _ _ (Ico_subset_Icc_self hu)]
    field_simp
    ring
  rw [hgain] at hcomp
  refine (hcomp.congr_of_mem (fun v hv => ?_) (left_mem_Icc.mpr hu.2.le)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE hu.2)
  exact congrArg (Φ t) (mix_mix ν ν' hu hv).symm

omit [Fintype Y] in
/-- A potential is continuous along the path between two laws. This follows from its one-sided
derivatives. -/
theorem IsPotential.continuousOn_mix (hΦ : G.IsPotential Φ) (t : Fin (T + 1))
    (ν ν' : StdSimplex ℝ (X × A)) : ContinuousOn (fun v => Φ t (mix ν ν' v)) (Icc 0 1) := by
  have hright (ν ν' : StdSimplex ℝ (X × A)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      ContinuousWithinAt (fun v => Φ t (mix ν ν' v)) (Icc u 1) u := by
    rcases hu.2.eq_or_lt with rfl | h1
    · rw [Icc_self]
      exact continuousWithinAt_singleton
    · exact (hΦ.hasDerivWithinAt_mix t ν ν' ⟨hu.1, h1⟩).continuousWithinAt.mono Icc_subset_Ici_self
  intro u hu
  have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
  have hleft : ContinuousWithinAt (fun v => Φ t (mix ν ν' v)) (Icc 0 u) u := by
    have h := (hright ν' ν hu').comp (f := fun v : ℝ => 1 - v) (s := Icc 0 u)
      (by fun_prop) fun v hv => ⟨sub_le_sub_left hv.2 1, sub_le_self _ hv.1⟩
    refine h.congr (fun v hv => ?_) ?_
    · exact congrArg (Φ t) (mix_comm ν ν' ⟨hv.1, hv.2.trans hu.2⟩).symm
    · exact congrArg (Φ t) (mix_comm ν ν' hu).symm
  rw [← Icc_union_Icc_eq_Icc hu.1 hu.2]
  exact hleft.union (hright ν ν' hu)

/-- Moving a fraction `u` of the way to another law changes the law by at most `2 u`. -/
private theorem l1Dist_mix_le (p q : StdSimplex ℝ Y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    l1Dist (mix p q u) p ≤ 2 * u := by
  have h : l1Dist (mix p q u) p = u * l1Dist q p := by
    rw [l1Dist, l1Dist, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [weights_mix p q hu, ← abs_of_nonneg hu.1, ← abs_mul, abs_of_nonneg hu.1]
    congr 1
    ring
  rw [h, mul_comm]
  exact mul_le_mul_of_nonneg_right (l1Dist_le_two q p) hu.1

/-- For Lipschitz payoffs, a step of size `u` towards another law loses at most `2 L u ^ 2`
compared with the linear model of the potential. No concavity is needed. -/
theorem IsPotential.add_mul_lawGain_le (hΦ : G.IsPotential Φ) (hr : G.IsPayoffLipschitz s L)
    (hL : 0 ≤ L) (t : Fin (T + 1)) (ν ν' : StdSimplex ℝ (X × A)) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Φ t ν + u * G.lawGain t ν ν' - 2 * L * u ^ 2 ≤ Φ t (mix ν ν' u) := by
  let g (v : ℝ) : ℝ := (ν'.iConvexComb fun z => G.payoff t z.1 z.2 (mix ν ν' v)) -
    ν.iConvexComb fun z => G.payoff t z.1 z.2 (mix ν ν' v)
  have hdiff (q : StdSimplex ℝ (X × A)) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
      |(q.iConvexComb fun z => G.payoff t z.1 z.2 (mix ν ν' v)) -
        q.iConvexComb fun z => G.payoff t z.1 z.2 ν| ≤ 2 * L * v := by
    rw [← iConvexComb_sub]
    refine (abs_iConvexComb_le _ _).trans ((iConvexComb_mono fun z _ => ?_).trans_eq
      (iConvexComb_const q _))
    refine (hr t z.1 z.2 _ _).trans ?_
    rw [map_mix ν ν' hv]
    linarith [mul_le_mul_of_nonneg_left (l1Dist_mix_le (ν.map s) (ν'.map s) hv) hL]
  have h := quadratic_le_of_deriv_right_ge (φ' := g) (C := 4 * L) (hΦ.continuousOn_mix t ν ν')
    (fun v hv => hΦ.hasDerivWithinAt_mix t ν ν' hv) (fun v hv => by
      have h1 := (abs_le.mp (hdiff ν' (Ico_subset_Icc_self hv))).1
      have h2 := (abs_le.mp (hdiff ν (Ico_subset_Icc_self hv))).2
      simp only [g, mix_zero]
      linarith) hu
  simp only [g, mix_zero] at h
  rw [lawGain]
  linarith

section Curvature

variable [Fintype X] [Fintype A]

/-- The total potential as a function of flow vectors. It is zero at vectors that are not
flows. -/
@[expose] noncomputable def flowPotential (Φ : Fin (T + 1) → StdSimplex ℝ (X × A) → ℝ) :
    FlowSpace T X A → ℝ :=
  Function.extend toVec (fun m : Flow T X A => ∑ t, Φ t (m t)) 0

variable (G) in
/-- The linear model of the total potential: the value in a fixed environment. -/
@[expose] noncomputable def valueForm (v : FlowSpace T X A) : FlowSpace T X A →ₗ[ℝ] ℝ :=
  -(innerₛₗ ℝ (G.costField v))

omit [Fintype X] [Fintype A] in
@[simp] theorem flowPotential_toVec (m : Flow T X A) :
    flowPotential Φ (toVec m) = ∑ t, Φ t (m t) :=
  toVec_injective.extend_apply _ _ _

/-- The linear model compares two flows by their values in the same environment. -/
theorem valueForm_sub (ν m m' : Flow T X A) :
    G.valueForm (toVec ν) (toVec m' - toVec m) = G.value ν m' - G.value ν m := by
  rw [map_sub, valueForm, LinearMap.neg_apply, LinearMap.neg_apply, innerₛₗ_apply_apply,
    innerₛₗ_apply_apply, inner_costField, inner_costField, neg_neg, neg_neg]

omit [Fintype X] [Fintype A] in
/-- A segment between two flow vectors mixes the laws at each time. -/
theorem toVec_add_smul_sub (m m' : Flow T X A) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    toVec m + u • (toVec m' - toVec m) = toVec fun t => mix (m t) (m' t) u := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, toVec_apply, smul_eq_mul,
    weights_mix _ _ hu]
  ring

/-- The total potential has curvature at most `4 L (T + 1)` on the population flows. The bound
does not depend on the number of states and actions, because two laws are at an `ℓ¹` distance
of at most two. -/
theorem IsPotential.hasCurvatureBound (hΦ : G.IsPotential Φ) (hr : G.IsPayoffLipschitz s L)
    (hL : 0 ≤ L) :
    HasCurvatureBound G.flowSet (flowPotential Φ) G.valueForm (4 * L * (T + 1)) := by
  rintro _ ⟨π, rfl⟩ _ ⟨π', rfl⟩ u hu
  dsimp only
  rw [toVec_add_smul_sub _ _ hu, flowPotential_toVec, flowPotential_toVec, valueForm_sub,
    ← sum_lawGain]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) =>
    hΦ.add_mul_lawGain_le hr hL t (G.flow π t) (G.flow π' t) hu)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp
  ring

end Curvature

section Run

variable (G) in
/-- A run of best-reply averaging. In round `k` the population uses `π k`, a single player's
best reply is `β k`, and the flow of this reply gets weight `γ k` in the next population flow.

Reference: Geist et al., *Concave Utility Reinforcement Learning: the Mean-Field Game
Viewpoint* (2022), Algorithm 2, for discounted games and plain averages. -/
structure IsBestReplyRun (γ : ℕ → ℝ) (π β : ℕ → Policy T X A) : Prop where
  /-- No policy earns more than `β k` against the flow of `π k`. -/
  best_reply : ∀ k π', G.value (G.flow (π k)) (G.occupation π' (G.flow (π k))) ≤
    G.value (G.flow (π k)) (G.occupation (β k) (G.flow (π k)))
  /-- The next population flow is a mixture of the current flow and the flow of the reply. -/
  average : ∀ k t, G.flow (π (k + 1)) t =
    mix (G.flow (π k) t) (G.occupation (β k) (G.flow (π k)) t) (γ k)

variable (G) in
/-- What a single player gains by using `β` when the population uses `π`. For a best reply `β`
this is the largest possible gain, which is also called the exploitability of `π`. -/
@[expose] noncomputable def replyGain (π β : Policy T X A) : ℝ :=
  G.value (G.flow π) (G.occupation β (G.flow π)) - G.value (G.flow π) (G.flow π)

variable {γ : ℕ → ℝ} {π β : ℕ → Policy T X A}

/-- The policy of round `k` is an `ε`-equilibrium exactly if the gain of the best reply in this
round is at most `ε`. So the error of each round is known during the run. -/
theorem IsBestReplyRun.isApproxEquilibrium_iff (h : G.IsBestReplyRun γ π β) {k : ℕ} {ε : ℝ} :
    G.IsApproxEquilibrium ε (π k) ↔ G.replyGain (π k) (β k) ≤ ε := by
  rw [replyGain, sub_le_iff_le_add']
  exact ⟨fun hε => hε (β k), fun hε π' => (h.best_reply k π').trans hε⟩

/-- In a decoupled game with finitely many states and actions, best-reply averaging can start
from any policy, with any weights between zero and one. -/
theorem IsDecoupled.exists_isBestReplyRun [Finite X] [Finite A] (hG : G.IsDecoupled)
    (hγ : ∀ k, γ k ∈ Icc (0 : ℝ) 1) (π₀ : Policy T X A) :
    ∃ π β, π 0 = π₀ ∧ G.IsBestReplyRun γ π β := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  have hbest (π : Policy T X A) : ∃ β, ∀ π', G.value (G.flow π) (G.flow π') ≤
      G.value (G.flow π) (G.flow β) := by
    obtain ⟨_, ⟨β, rfl⟩, hβ⟩ := hG.isCompact_flowSet.exists_isMinOn ⟨_, π, rfl⟩
      (f := fun v => ⟪G.costField (toVec (G.flow π)), v⟫) (by fun_prop)
    refine ⟨β, fun π' => ?_⟩
    have := hβ ⟨π', rfl⟩
    simpa only [mem_ofPred_eq, inner_costField, neg_le_neg_iff] using this
  choose reply hreply using hbest
  have hnext (k : ℕ) (π : Policy T X A) : ∃ π', ∀ t, G.flow π' t =
      mix (G.flow π t) (G.flow (reply π) t) (γ k) := by
    obtain ⟨π', hπ'⟩ := hG.mem_feasibleFlows_iff.mp (mix_mem_feasibleFlows
      (hG.mem_feasibleFlows_iff (ν := G.flow π).mpr ⟨π, rfl⟩)
      (hG.mem_feasibleFlows_iff.mpr ⟨reply π, rfl⟩) (hγ k))
    exact ⟨π', congrFun hπ'⟩
  choose next hnext using hnext
  let π (k : ℕ) : Policy T X A := Nat.rec π₀ next k
  refine ⟨π, fun k => reply (π k), rfl, fun k π' => ?_, fun k t => ?_⟩
  · simpa only [hG.occupation_eq] using hreply (π k) π'
  · rw [hG.occupation_eq]
    exact hnext k (π k) t

/-- Best-reply averaging in a decoupled game is Frank–Wolfe on the population flows.

Reference: Geist et al., *Concave Utility Reinforcement Learning: the Mean-Field Game
Viewpoint* (2022), Section 4.1, for discounted games. -/
theorem IsBestReplyRun.isFrankWolfe [Fintype X] [Fintype A] (h : G.IsBestReplyRun γ π β)
    (hG : G.IsDecoupled) (hγ : ∀ k, γ k ∈ Icc (0 : ℝ) 1) :
    IsFrankWolfe G.flowSet G.valueForm γ (fun k => toVec (G.flow (π k)))
      fun k => toVec (G.flow (β k)) where
  start_mem := ⟨π 0, rfl⟩
  target_mem k := ⟨β k, rfl⟩
  isMaxOn k := by
    rintro _ ⟨π', rfl⟩
    have hle := h.best_reply k π'
    simp only [hG.occupation_eq] at hle
    have h1 := valueForm_sub (G := G) (G.flow (π k)) (G.flow π') (G.flow (β k))
    rw [map_sub] at h1
    simp only [mem_ofPred_eq]
    linarith
  step k := by
    rw [toVec_add_smul_sub _ _ (hγ k)]
    congr 1
    funext t
    rw [h.average, hG.occupation_eq]

/-- A bound on the Frank–Wolfe gap is a bound on the gain of the best reply. -/
private theorem replyGain_le_of_forall [Fintype X] [Fintype A]
    (hG : G.IsDecoupled) {k : ℕ} {ε : ℝ} (hε : ∀ y ∈ G.flowSet,
      G.valueForm (toVec (G.flow (π k))) (y - toVec (G.flow (π k))) ≤ ε) :
    G.replyGain (π k) (β k) ≤ ε := by
  have := hε _ ⟨β k, rfl⟩
  rwa [valueForm_sub, ← hG.occupation_eq (π := β k) (ν := G.flow (π k))] at this

/-- The potential lies below its linear model if it is concave. -/
private theorem IsPotential.flowPotential_sub_le [Fintype X] [Fintype A] (hΦ : G.IsPotential Φ)
    (hc : ∀ t, IsConcaveOnSimplex (Φ t)) : ∀ x ∈ G.flowSet, ∀ y ∈ G.flowSet,
      flowPotential Φ y - flowPotential Φ x ≤ G.valueForm x (y - x) := by
  rintro _ ⟨π, rfl⟩ _ ⟨π', rfl⟩
  dsimp only
  rw [flowPotential_toVec, flowPotential_toVec, valueForm_sub, ← sum_lawGain,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun t _ => hΦ.sub_le_lawGain (hc t) _ _

variable [Finite X] [Finite A] (h : G.IsBestReplyRun γ π β) (hG : G.IsDecoupled)
  (hΦ : G.IsPotential Φ) (hr : G.IsPayoffLipschitz s L) (hL : 0 ≤ L)

include h hG hΦ hr hL

/-- **Last round.** With a concave potential, `L`-Lipschitz payoffs and weights `2 / (k + 2)`,
the policy of round `K ≥ 2` is an equilibrium up to `8 (T + 1) L / √(K + 2)`. Here `L` bounds
each payoff difference by the `ℓ¹` distance of the two laws.

Reference: Geist et al., *Concave Utility Reinforcement Learning: the Mean-Field Game
Viewpoint* (2022), Theorem 3, for discounted games, with another constant. There, the same norm
measures the changes of the payoff vector and of the law. The reference also bounds the gain of any
policy in terms of the potential. This is not stated here. -/
theorem IsBestReplyRun.isApproxEquilibrium_last (hc : ∀ t, IsConcaveOnSimplex (Φ t))
    (hγ : ∀ k, γ k = 2 / (k + 2)) {K : ℕ} (hK : 2 ≤ K) :
    G.IsApproxEquilibrium (8 * (T + 1) * L / √(K + 2)) (π K) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  have hrun := h.isFrankWolfe hG fun k => hγ k ▸ div_add_mem_Icc zero_le_two k
  refine h.isApproxEquilibrium_iff.mpr (replyGain_le_of_forall hG fun y hy => ?_)
  exact (hrun.gain_le_of_last hG.convex_flowSet (hΦ.hasCurvatureBound hr hL)
    (hΦ.flowPotential_sub_le hc) hγ hK hy).trans_eq (by ring)

/-- **Best round.** With a concave potential, `L`-Lipschitz payoffs and weights `3 / (k + 3)`,
let `k` be a round whose best reply gains least among the rounds `0, …, K - 1`, for `K ≥ 2`. Its
policy is an equilibrium up to `36 (T + 1) L K / ((K + 4) (K - 1))`, which has order `1 / K`.
The bound is not about the last round. -/
theorem IsBestReplyRun.isApproxEquilibrium_best (hc : ∀ t, IsConcaveOnSimplex (Φ t))
    (hγ : ∀ k, γ k = 3 / (k + 3)) {K : ℕ} (hK : 2 ≤ K) {k : ℕ}
    (hk : ∀ j < K, G.replyGain (π k) (β k) ≤ G.replyGain (π j) (β j)) :
    G.IsApproxEquilibrium (36 * (T + 1) * L * K / ((K + 4) * (K - 1))) (π k) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  have hrun := h.isFrankWolfe hG fun k => hγ k ▸ div_add_mem_Icc zero_le_three k
  obtain ⟨j, hj, hgap⟩ := hrun.exists_gain_le hG.convex_flowSet (hΦ.hasCurvatureBound hr hL)
    (hΦ.flowPotential_sub_le hc) hγ hK
  refine h.isApproxEquilibrium_iff.mpr ((hk j hj).trans
    ((replyGain_le_of_forall hG hgap).trans_eq (by ring)))

/-- **Without concavity.** With a potential, `L`-Lipschitz payoffs and the constant weight
`1 / √K`, let `k` be a round whose best reply gains least among the rounds `0, …, K - 1`. Its
policy is an equilibrium up to `(Φ(K) - Φ(0) + 2 (T + 1) L) / √K`, where `Φ(j)` is the total
potential in round `j`. -/
theorem IsBestReplyRun.isApproxEquilibrium_of_const {K : ℕ} (hK : 0 < K)
    (hγ : ∀ k, γ k = 1 / √K) {k : ℕ}
    (hk : ∀ j < K, G.replyGain (π k) (β k) ≤ G.replyGain (π j) (β j)) :
    G.IsApproxEquilibrium ((∑ t, Φ t (G.flow (π K) t) - ∑ t, Φ t (G.flow (π 0) t) +
      2 * (T + 1) * L) / √K) (π k) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite A
  have hsqrt : 1 ≤ √(K : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hK)
  have hrun := h.isFrankWolfe hG fun k => hγ k ▸ ⟨by positivity,
    (div_le_one (one_pos.trans_le hsqrt)).mpr hsqrt⟩
  obtain ⟨j, hj, hgap⟩ := hrun.exists_gain_le_of_const hG.convex_flowSet
    (hΦ.hasCurvatureBound hr hL) hK hγ
  refine h.isApproxEquilibrium_iff.mpr ((hk j hj).trans
    ((replyGain_le_of_forall hG hgap).trans_eq ?_))
  rw [flowPotential_toVec, flowPotential_toVec]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Last round, `N` players.** With a concave potential, `L`-Lipschitz payoffs and weights
`2 / (k + 2)`, let all `N` players use the policy of round `K ≥ 2`. No player gains more than
`(T + 1) L (8 / √(K + 2) + 2 √((d - 1) / N) + 2 / N)`, even with their whole own history. The first
term is the error of the computation, and the others are the error of the finite population.

This adds two known kinds of bounds: Geist et al., *Concave Utility Reinforcement Learning: the
Mean-Field Game Viewpoint* (2022), Theorem 3, and Muller et al., *Learning Correlated Equilibria
in Mean-Field Games* (preprint, arXiv:2208.10138, 2022), Theorem 23. -/
theorem IsBestReplyRun.isApproxNashEquilibrium_last (hc : ∀ t, IsConcaveOnSimplex (Φ t))
    (hγ : ∀ k, γ k = 2 / (k + 2)) {K : ℕ} (hK : 2 ≤ K) :
    (G.withHistory.finiteGame ι).IsApproxNashEquilibrium
      ((T + 1) * L * (8 / √(K + 2) + 2 * √(((Fintype.card Y : ℝ) - 1) / Fintype.card ι) +
        2 / Fintype.card ι)) fun _ => (π K).ignoreHistory := fun i ρ =>
  (hr.isApproxNashEquilibrium hL hG (h.isApproxEquilibrium_last hG hΦ hr hL hc hγ hK) i
    ρ).trans_eq (by ring)

/-- **Best round, `N` players.** With a concave potential, `L`-Lipschitz payoffs and weights
`3 / (k + 3)`, let `k` be a round whose best reply gains least among the rounds `0, …, K - 1`, for
`K ≥ 2`. If all `N` players use the policy of round `k`, no player gains more than
`(T + 1) L (36 K / ((K + 4) (K - 1)) + 2 √((d - 1) / N) + 2 / N)`. -/
theorem IsBestReplyRun.isApproxNashEquilibrium_best (hc : ∀ t, IsConcaveOnSimplex (Φ t))
    (hγ : ∀ k, γ k = 3 / (k + 3)) {K : ℕ} (hK : 2 ≤ K) {k : ℕ}
    (hk : ∀ j < K, G.replyGain (π k) (β k) ≤ G.replyGain (π j) (β j)) :
    (G.withHistory.finiteGame ι).IsApproxNashEquilibrium
      ((T + 1) * L * (36 * K / ((K + 4) * (K - 1)) +
        2 * √(((Fintype.card Y : ℝ) - 1) / Fintype.card ι) + 2 / Fintype.card ι))
      fun _ => (π k).ignoreHistory := fun i ρ =>
  (hr.isApproxNashEquilibrium hL hG (h.isApproxEquilibrium_best hG hΦ hr hL hc hγ hK hk) i
    ρ).trans_eq (by ring)

/-- **Without concavity, `N` players.** With a potential, `L`-Lipschitz payoffs and the constant
weight `1 / √K`, let `k` be a round whose best reply gains least among the rounds `0, …, K - 1`.
The two errors add up as in the other bounds. -/
theorem IsBestReplyRun.isApproxNashEquilibrium_of_const {K : ℕ} (hK : 0 < K)
    (hγ : ∀ k, γ k = 1 / √K) {k : ℕ}
    (hk : ∀ j < K, G.replyGain (π k) (β k) ≤ G.replyGain (π j) (β j)) :
    (G.withHistory.finiteGame ι).IsApproxNashEquilibrium
      ((∑ t, Φ t (G.flow (π K) t) - ∑ t, Φ t (G.flow (π 0) t) + 2 * (T + 1) * L) / √K +
        (T + 1) * L * (2 * √(((Fintype.card Y : ℝ) - 1) / Fintype.card ι) + 2 / Fintype.card ι))
      fun _ => (π k).ignoreHistory :=
  hr.isApproxNashEquilibrium hL hG (h.isApproxEquilibrium_of_const hG hΦ hr hL hK hγ hk)

end Run

end

end GameTheoryLib.MeanFieldGame
