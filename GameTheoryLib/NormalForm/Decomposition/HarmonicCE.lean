module

public import GameTheoryLib.NormalForm.Correlated
public import GameTheoryLib.NormalForm.Decomposition.Harmonic
public import GameTheoryLib.MathlibExtras.SimplexSlice
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlated equilibria of harmonic games

The expected losses from all recommendation switches sum to zero. At an
equilibrium each loss is nonnegative, so each vanishes separately. The
resulting homogeneous linear equations cut out the CE set in the simplex.
-/

namespace GameTheoryLib.PayoffSpace

public section

open Convexity MathlibExtras MeasureTheory Module
open scoped RealInnerProductSpace Topology

variable {N : Type*} (A : N → Type*) [DecidableEq N]

/-- Equality of payoff differences preserves approximate correlated equilibria
with the same tolerance, even on infinite strategy sets. -/
theorem isApproxCE_iff_of_payoffDiff_eq {u v : PayoffSpace A ℝ}
    (h : payoffDiff A u = payoffDiff A v) (μ : StdSimplex ℝ (∀ i, A i)) (ε : ℝ) :
    (StrategicGame.ofPayoff A u).IsApproxCE μ ε ↔
      (StrategicGame.ofPayoff A v).IsApproxCE μ ε := by
  have aux {w z : PayoffSpace A ℝ} (he : payoffDiff A w = payoffDiff A z)
      (hw : (StrategicGame.ofPayoff A w).IsApproxCE μ ε) :
      (StrategicGame.ofPayoff A z).IsApproxCE μ ε := by
    have hh := hw.of_gain_le (v := z.toFun) (δ := 0) fun s _ i b => by
      rw [add_zero]
      exact (congrArg (fun X : FlowSpace A => X s i b) he.symm).le
    rw [add_zero] at hh
    exact hh
  exact ⟨aux h, aux h.symm⟩

/-- Nonstrategic shifts leave the entire correlated equilibrium set unchanged.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.2, after Definition 5.1. -/
theorem isCorrelatedEquilibrium_iff_of_payoffDiff_eq {u v : PayoffSpace A ℝ}
    (h : payoffDiff A u = payoffDiff A v) (μ : StdSimplex ℝ (∀ i, A i)) :
    (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ↔
      (StrategicGame.ofPayoff A v).IsCorrelatedEquilibrium μ :=
  isApproxCE_iff_of_payoffDiff_eq A h μ 0

variable [Fintype N] [∀ i, Fintype (A i)]

/-- Harmonic games admitting any pure equilibrium are Haar-null if two
distinct players can change actions.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.1, Proposition 5.1. -/
theorem addHaar_pureEquilibria [MeasurableSpace (harmonicSubspace A)]
    [BorelSpace (harmonicSubspace A)] (ν : Measure (harmonicSubspace A)) [ν.IsAddHaarMeasure]
    {i j : N} (hij : i ≠ j) [Nontrivial (A i)] [Nontrivial (A j)] :
    ν {u : harmonicSubspace A | ∃ p, (StrategicGame.ofPayoff A u.val).IsNashEquilibrium p} = 0 := by
  rw [pureEquilibria_eq_iUnion]
  exact measure_iUnion_null fun p => ν.addHaar_submodule _ (pureEquilibriumSubspace_ne_top A hij p)

open Classical in
/-- The expected loss on switching from recommendation `a` to `b`, multiplied
by the probability of receiving `a`. This is linear even for signed weights. -/
@[expose] noncomputable def switchLoss (u : PayoffSpace A ℝ)
    (i : N) (a b : A i) : ((∀ j, A j) → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ s : ∀ j, A j, if s i = a then x s * (u s i - u (Function.update s i b) i) else 0
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s i = a <;> simp [h, add_mul]
  map_smul' c x := by simp [Finset.mul_sum, mul_ite, mul_assoc]

open Classical in
/-- With finite action types the pairwise inequalities are linear inequalities
on the probability vector. -/
theorem isCorrelatedEquilibrium_iff_switchLoss_nonneg (u : PayoffSpace A ℝ)
    (μ : StdSimplex ℝ (∀ i, A i)) :
    (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ↔
      ∀ i (a b : A i), 0 ≤ switchLoss A u i a b μ.weights := by
  rw [StrategicGame.isCorrelatedEquilibrium_iff]
  refine forall_congr' fun i => forall_congr' fun a => forall_congr' fun b => ?_
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)]
  simp [switchLoss, Set.indicator, mul_ite]

private theorem sum_switchLoss {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A)
    (x : (∀ i, A i) → ℝ) :
    ∑ i, ∑ b : A i, ∑ a : A i, switchLoss A u i a b x = 0 := by
  classical
  have he (i : N) (b : A i) : ∑ a, switchLoss A u i a b x =
      ∑ s, x s * (u s i - u (Function.update s i b) i) := by
    simp only [switchLoss, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    simp
  simp_rw [he]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, (mem_harmonicSubspace_iff_sum_sub_eq_zero A).mp hu,
    mul_zero, Finset.sum_const_zero]

/-- In a harmonic game all the CE inequalities bind. Normalization is
unnecessary for this part.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.2, Proposition 5.2(i–ii). -/
theorem isCorrelatedEquilibrium_iff_switchLoss_eq_zero {u : PayoffSpace A ℝ}
    (hu : u ∈ harmonicSubspace A) (μ : StdSimplex ℝ (∀ i, A i)) :
    (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ↔
      ∀ i (a b : A i), switchLoss A u i a b μ.weights = 0 := by
  rw [isCorrelatedEquilibrium_iff_switchLoss_nonneg]
  refine ⟨fun h i a b => ?_, fun h i a b => (h i a b).ge⟩
  have hp (j : N) (c : A j) : 0 ≤ ∑ d, switchLoss A u j d c μ.weights :=
    Finset.sum_nonneg fun d _ => h j d c
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => Finset.sum_nonneg fun c _ => hp j c)).mp
      (sum_switchLoss A hu μ.weights) i (Finset.mem_univ _)
  have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => hp i c)).mp hi b (Finset.mem_univ _)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun d _ => h i d b)).mp hb a (Finset.mem_univ _)

open Classical in
/-- With normalization the payoff from each alternative vanishes on each
recommendation separately, including recommendations of mass zero.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.2, Proposition 5.2(iii). -/
theorem switchLoss_eq_zero_iff_of_normalized {u : PayoffSpace A ℝ}
    (hu : u ∈ (nonStrategicSubspace A)ᗮ) (x : (∀ i, A i) → ℝ) :
    (∀ i (a b : A i), switchLoss A u i a b x = 0) ↔
      ∀ i (a b : A i), ∑ s : ∀ j, A j, (if s i = a then
        x s * u (Function.update s i b) i else 0) = 0 := by
  classical
  rw [mem_orthogonal_nonStrategicSubspace_iff] at hu
  refine forall_congr' fun i => forall_congr' fun a => ?_
  let f (b : A i) := ∑ s : ∀ j, A j, if s i = a then x s * u (Function.update s i b) i else 0
  have he (b : A i) : switchLoss A u i a b x = f a - f b := by
    unfold f
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases h : s i = a
    · subst a
      simp [mul_sub]
    · simp [h]
  simp only [he, sub_eq_zero]
  change (∀ b, f a = f b) ↔ ∀ b, f b = 0
  refine ⟨fun h b => ?_, fun h b => (h a).trans (h b).symm⟩
  have hs : ∑ c, f c = 0 := by
    unfold f
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases ha : s i = a <;> simp [ha, ← Finset.mul_sum, hu]
  have : Nonempty (A i) := ⟨a⟩
  have hc : (Fintype.card (A i) : ℝ) * f a = 0 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (Finset.sum_congr rfl fun c _ => h c).trans hs
  rw [← h b]
  exact (mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

open Classical in
/-- The normalized harmonic CE test is a family of zero-payoff equations.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §5.2.2, Proposition 5.2. -/
theorem isCorrelatedEquilibrium_iff_of_mem_normalizedHarmonic {u : PayoffSpace A ℝ}
    (hu : u ∈ normalizedHarmonicSubspace A) (μ : StdSimplex ℝ (∀ i, A i)) :
    (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ↔
      ∀ i (a b : A i), ∑ s : ∀ j, A j, (if s i = a then
        μ.weights s * u (Function.update s i b) i else 0) = 0 :=
  (isCorrelatedEquilibrium_iff_switchLoss_eq_zero A hu.2 μ).trans
    (switchLoss_eq_zero_iff_of_normalized A hu.1 μ.weights)

/-- The subspace of signed distributions annihilating the switch losses. -/
@[expose] noncomputable def obedienceSubspace (u : PayoffSpace A ℝ) :
    Submodule ℝ ((∀ i, A i) → ℝ) :=
  ⨅ i, ⨅ a, ⨅ b, LinearMap.ker (switchLoss A u i a b)

/-- A signed vector satisfies all the homogeneous equations. -/
theorem mem_obedienceSubspace_iff (u : PayoffSpace A ℝ) (x : (∀ i, A i) → ℝ) :
    x ∈ obedienceSubspace A u ↔ ∀ i a b, switchLoss A u i a b x = 0 := by
  simp [obedienceSubspace, Submodule.mem_iInf]

/-- Joint probability vectors of correlated equilibria, in profile coordinates. -/
@[expose] def correlatedWeights (u : PayoffSpace A ℝ) : Set ((∀ i, A i) → ℝ) :=
  {x | ∃ μ : StdSimplex ℝ (∀ i, A i), (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ∧
    (μ.weights : (∀ i, A i) → ℝ) = x}

/-- In a harmonic game the correlated equilibrium set is a simplex slice. -/
theorem correlatedWeights_eq_simplexSlice {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) :
    correlatedWeights A u = simplexSlice (obedienceSubspace A u) := by
  ext x
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨(mem_obedienceSubspace_iff A u _).mpr
      ((isCorrelatedEquilibrium_iff_switchLoss_eq_zero A hu μ).mp hμ),
      μ.weights_nonneg, μ.total_of_fintype⟩
  · rintro ⟨hx, hp, hs⟩
    obtain ⟨μ, rfl⟩ := exists_weights_eq hp hs
    exact ⟨μ, (isCorrelatedEquilibrium_iff_switchLoss_eq_zero A hu μ).mpr
      ((mem_obedienceSubspace_iff A u _).mp hx), rfl⟩

variable [∀ i, Nonempty (A i)]

/-- The uniform product gives the uniform joint distribution. -/
theorem independentProduct_barycenter :
    independentProduct (fun i => (StdSimplex.barycenter : MixedStrategy (A i))) =
      (StdSimplex.barycenter : StdSimplex ℝ (∀ i, A i)) := by
  ext s
  simp [StdSimplex.weights_barycenter_apply, Fintype.card_pi]

/-- The uniform joint law is a correlated equilibrium of every harmonic game. -/
theorem isCorrelatedEquilibrium_uniform_of_mem_harmonic {u : PayoffSpace A ℝ}
    (hu : u ∈ harmonicSubspace A) :
    (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium .barycenter := by
  rw [← independentProduct_barycenter, StrategicGame.isCorrelatedEquilibrium_independentProduct_iff]
  exact isNashEquilibrium_mixedExtension_uniform_of_mem_harmonic A hu

/-- The uniform direction belongs to the homogeneous obedience system. -/
theorem uniform_mem_obedienceSubspace {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) :
    ((StdSimplex.barycenter : StdSimplex ℝ (∀ i, A i)).weights : (∀ i, A i) → ℝ) ∈
      obedienceSubspace A u :=
  (mem_obedienceSubspace_iff A u _).mpr
    ((isCorrelatedEquilibrium_iff_switchLoss_eq_zero A hu _).mp
      (isCorrelatedEquilibrium_uniform_of_mem_harmonic A hu))

/-- The only dimension lost from the homogeneous system is total mass one.
The uniform equilibrium is interior relative to that affine space. -/
theorem finrank_correlatedWeights_add_one {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) :
    finrank ℝ (vectorSpan ℝ (correlatedWeights A u)) + 1 = finrank ℝ (obedienceSubspace A u) := by
  rw [correlatedWeights_eq_simplexSlice A hu]
  exact finrank_vectorSpan_simplexSlice (uniform_mem_obedienceSubspace A hu)
    fun s => by rw [StdSimplex.weights_barycenter_apply]; positivity

open Classical in
private noncomputable def switches (u : PayoffSpace A ℝ) :
    ((∀ i, A i) → ℝ) →ₗ[ℝ] ((Σ i, Σ a : A i, {b : A i // b ≠ a}) → ℝ) :=
  LinearMap.pi fun k => switchLoss A u k.1 k.2.1 k.2.2

/-- A lower bound on CE affine dimension for arbitrary finite action counts.
Only off-diagonal switches contribute equations.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Theorem B.3. -/
theorem le_finrank_correlatedWeights {u : PayoffSpace A ℝ} (hu : u ∈ harmonicSubspace A) :
    (∏ i, Fintype.card (A i)) - 1 - (∑ i, Fintype.card (A i) * (Fintype.card (A i) - 1)) ≤
      finrank ℝ (vectorSpan ℝ (correlatedWeights A u)) := by
  classical
  have hk : LinearMap.ker (switches A u) = obedienceSubspace A u := by
    ext x
    rw [mem_obedienceSubspace_iff, LinearMap.mem_ker, funext_iff]
    constructor
    · intro h i a b
      by_cases he : b = a
      · subst b
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hs : s i = a
        · subst a
          simp
        · simp [hs]
      exact h ⟨i, a, b, he⟩
    · exact fun h k => h k.1 k.2.1 k.2.2
  have hd := (switches A u).finrank_range_add_finrank_ker
  have hb := (LinearMap.range (switches A u)).finrank_le
  rw [hk, ← finrank_correlatedWeights_add_one A hu, finrank_fintype_fun_eq_card,
    Fintype.card_pi] at hd
  have hcard (i : N) (a : A i) : Fintype.card {b : A i // b ≠ a} = Fintype.card (A i) - 1 := by
    rw [Fintype.card_subtype_compl (· = a)]
    simp
  simp only [finrank_fintype_fun_eq_card, Fintype.card_sigma, hcard, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at hb
  omega

section Marginals

/-- Mixed equilibria in marginal coordinates, where the ambient space
is the product of the players' vector spaces. -/
@[expose] def mixedEquilibriumWeights (u : PayoffSpace A ℝ) : Set (∀ i, A i → ℝ) :=
  {x | ∃ p : ∀ i, MixedStrategy (A i),
    (StrategicGame.ofPayoff A u).mixedExtension.IsNashEquilibrium p ∧
      (fun i a => (p i).weights a) = x}

omit [DecidableEq N] [∀ i, Nonempty (A i)] in
private theorem finrank_changes :
    finrank ℝ (∀ i, LinearMap.ker (totalMass (A i))) = ∑ i, (Fintype.card (A i) - 1) := by
  rw [finrank_pi_fintype]
  simp only [finrank_ker_totalMass]

omit [∀ i, Nonempty (A i)] in
/-- Every mixed equilibrium lies in the product of the individual
mass-one hyperplanes. No harmonicity assumption is needed.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Theorem B.3. -/
theorem finrank_mixedEquilibriumWeights_le (u : PayoffSpace A ℝ) :
    finrank ℝ (vectorSpan ℝ (mixedEquilibriumWeights A u)) ≤
      ∑ i, (Fintype.card (A i) - 1) := by
  let V := vectorSpan ℝ (mixedEquilibriumWeights A u)
  have he (i : N) : V ≤ LinearMap.ker ((totalMass (A i)).comp
      (LinearMap.proj i : (∀ j, A j → ℝ) →ₗ[ℝ] (A i → ℝ))) := by
    rw [show V = _ from vectorSpan_def ℝ (mixedEquilibriumWeights A u), Submodule.span_le]
    rintro _ ⟨_, ⟨p, _, rfl⟩, _, ⟨q, _, rfl⟩, rfl⟩
    simp [vsub_eq_sub, Finset.sum_sub_distrib]
  let L : V →ₗ[ℝ] (∀ i, LinearMap.ker (totalMass (A i))) :=
    LinearMap.pi fun i => ((LinearMap.proj i).comp V.subtype).codRestrict _
      fun v => he i v.property
  rw [← finrank_changes A]
  exact LinearMap.finrank_le_finrank_of_injective (f := L) fun v w h =>
    Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))

open Classical in
/-- Push signed profile weights forward to one player's actions. -/
@[expose] noncomputable def marginal (i : N) : ((∀ j, A j) → ℝ) →ₗ[ℝ] (A i → ℝ) where
  toFun x a := ∑ s : ∀ j, A j with s i = a, x s
  map_add' _ _ := funext fun _ => Finset.sum_add_distrib
  map_smul' _ _ := funext fun _ => (Finset.mul_sum ..).symm

omit [∀ i, Nonempty (A i)] in
/-- Each marginal has the same total mass as the joint law. -/
theorem sum_marginal (x : (∀ j, A j) → ℝ) (i : N) :
    ∑ a, marginal A i x a = ∑ s, x s := by
  classical
  exact Finset.sum_fiberwise Finset.univ (fun s : ∀ j, A j => s i) x

omit [∀ i, Nonempty (A i)] in
/-- Taking marginals of an independent product recovers the original laws. -/
theorem marginal_independentProduct (p : ∀ i, MixedStrategy (A i)) (i : N) :
    marginal A i (independentProduct p).weights = ((p i).weights : A i → ℝ) := by
  classical
  funext a
  have he := iConvexComb_independentProduct_mul p i
    (fun b => (StdSimplex.single (R := ℝ) b).weights a)
    (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one, iConvexComb_weights_single, iConvexComb_const] at he
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp)] at he
  simpa [marginal, Finset.sum_filter, Finsupp.single_apply, eq_comm, mul_ite] using he

private theorem exists_zero_marginal_direction {u : PayoffSpace A ℝ}
    (hu : u ∈ harmonicSubspace A)
    (hsize : 1 + ∑ i, (Fintype.card (A i) ^ 2 - 1) < ∏ i, Fintype.card (A i)) :
    ∃ v ∈ obedienceSubspace A u, (∑ s, v s) = 0 ∧ v ≠ 0 ∧ ∀ i, marginal A i v = 0 := by
  let K := obedienceSubspace A u
  let V := vectorSpan ℝ (correlatedWeights A u)
  have he : V = K ⊓ LinearMap.ker (totalMass (∀ i, A i)) := by
    unfold V
    rw [correlatedWeights_eq_simplexSlice A hu]
    exact vectorSpan_simplexSlice (uniform_mem_obedienceSubspace A hu)
      fun s => by rw [StdSimplex.weights_barycenter_apply]; positivity
  have hv (v : V) : v.val ∈ K ∧ ∑ s, v.val s = 0 := by
    exact he.le v.property
  let L : V →ₗ[ℝ] (∀ i, LinearMap.ker (totalMass (A i))) :=
    LinearMap.pi fun i => ((marginal A i).comp V.subtype).codRestrict _
      fun v => (sum_marginal A v.val i).trans (hv v).2
  have hdim : finrank ℝ (∀ i, LinearMap.ker (totalMass (A i))) < finrank ℝ V := by
    have hc (i : N) : Fintype.card (A i) ^ 2 - 1 =
        Fintype.card (A i) * (Fintype.card (A i) - 1) + (Fintype.card (A i) - 1) := by
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := A i))
      rw [hn, Nat.succ_sub_one, Nat.succ_eq_add_one]
      have : (n + 1) ^ 2 = (n + 1) * n + n + 1 := by ring
      omega
    simp only [hc, Finset.sum_add_distrib] at hsize
    rw [finrank_changes]
    unfold V
    have := le_finrank_correlatedWeights A hu
    omega
  obtain ⟨v, hker, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hdim)
  exact ⟨v.val, (hv v).1, (hv v).2, fun h => hne (Subtype.ext h),
    fun i => congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hker) i)⟩

omit [∀ i, Nonempty (A i)] in
private theorem product_shift_eq_zero (p q : ∀ i, MixedStrategy (A i))
    {v : (∀ i, A i) → ℝ} (hz : ∀ i, marginal A i v = 0)
    (hw : ((independentProduct q).weights : (∀ i, A i) → ℝ) =
      ((independentProduct p).weights : (∀ i, A i) → ℝ) + v) : v = 0 := by
  have eq : q = p := by
    funext i
    have h := congrArg (marginal A i) hw
    rw [map_add, hz i, add_zero, marginal_independentProduct, marginal_independentProduct] at h
    exact StdSimplex.ext (Finsupp.ext fun a => congrFun h a)
  rw [eq] at hw
  exact add_left_cancel (hw.symm.trans (add_zero _).symm)

/-- Above the dimension threshold there is a CE that is not even a product
law. Its marginals are uniform. The strict containment follows from the
product characterization of mixed Nash equilibrium.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Theorem B.3. -/
theorem exists_nonproduct_correlatedEquilibrium {u : PayoffSpace A ℝ}
    (hu : u ∈ harmonicSubspace A)
    (hsize : 1 + ∑ i, (Fintype.card (A i) ^ 2 - 1) < ∏ i, Fintype.card (A i)) :
    ∃ μ : StdSimplex ℝ (∀ i, A i), (StrategicGame.ofPayoff A u).IsCorrelatedEquilibrium μ ∧
      ∀ p : ∀ i, MixedStrategy (A i), μ ≠ independentProduct p := by
  obtain ⟨v, hv, hs, hv0, hz⟩ := exists_zero_marginal_direction A hu hsize
  have ha := eventually_mem_simplexSlice (uniform_mem_obedienceSubspace A hu)
    (fun s => by rw [StdSimplex.weights_barycenter_apply]; positivity) hv hs
  obtain ⟨t, ht, ht0⟩ := ((ha.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0)).exists
  rw [← correlatedWeights_eq_simplexSlice A hu] at ht
  obtain ⟨μ, hμ, hweights⟩ := ht
  refine ⟨μ, hμ, fun q hq => ?_⟩
  rw [hq, ← independentProduct_barycenter A] at hweights
  have hzero (i : N) : marginal A i (t • v) = 0 := by rw [map_smul, hz, smul_zero]
  exact smul_ne_zero ht0 hv0 (product_shift_eq_zero A _ q hzero hweights)

end Marginals

end

end GameTheoryLib.PayoffSpace
