module

public import GameTheoryLib.NormalForm.Decomposition.Bimatrix
public import GameTheoryLib.NormalForm.Decomposition.HarmonicCE
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correlated equilibria in two-player harmonic games

In a normalized game each row of a joint probability matrix lies in the
kernel of the first payoff matrix and each column in the kernel of the
transpose of the second. A one-dimensional right kernel forces independence.
-/

namespace GameTheoryLib.TwoPlayerGame

@[expose] public section

open TwoPlayer PayoffSpace Module MathlibExtras Convexity
open scoped Matrix RealInnerProductSpace

universe u

variable {A B : Type u}

/-- The two payoff matrices, read on ordinary pairs of pure actions. -/
def ofPayoffSpace (u : PayoffSpace (action A B) ℝ) : TwoPlayerGame A B ℝ :=
  ⟨fun a b => u (profileEquiv A B (a, b)) row, fun a b => u (profileEquiv A B (a, b)) col⟩

@[simp] theorem toPayoffSpace_ofPayoffSpace (u : PayoffSpace (action A B) ℝ) :
    (ofPayoffSpace u).toPayoffSpace = u := by
  ext s i
  have he : profileEquiv A B (s row, s col) = s := (profileEquiv A B).apply_symm_apply s
  cases i <;> simp [ofPayoffSpace, he]

/-- Row player's payoff matrix, also for rectangular games. -/
def rowMatrix (u : PayoffSpace (action A B) ℝ) : Matrix A B ℝ :=
  Matrix.of (ofPayoffSpace u).payoff₁

/-- Column player's payoff matrix, indexed in the same order. -/
def colMatrix (u : PayoffSpace (action A B) ℝ) : Matrix A B ℝ :=
  Matrix.of (ofPayoffSpace u).payoff₂

/-- Assemble a profile of independent strategies from the two individual laws. -/
def mixedPair (p : MixedStrategy A) (q : MixedStrategy B) :
    ∀ i, MixedStrategy (action A B i)
  | row => p
  | col => q

@[simp] theorem independentProduct_mixedPair (p : MixedStrategy A) (q : MixedStrategy B)
    (s : ∀ i, action A B i) :
    (independentProduct (mixedPair p q)).weights s = p.weights (s row) * q.weights (s col) := by
  change (∏ i ∈ ({row, col} : Finset TwoPlayer), (mixedPair p q i).weights (s i)) = _
  rw [Finset.prod_insert (by simp), Finset.prod_singleton]
  rfl

variable [Fintype A] [Fintype B] {u : PayoffSpace (action A B) ℝ}

/-- The action counts scale the two matrices to opposite values.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, proof of Theorem B.2. -/
theorem weighted_rowMatrix_eq_neg_colMatrix
    (hu : u ∈ normalizedHarmonicSubspace (action A B)) :
    (Fintype.card A : ℝ) • rowMatrix u = (-(Fintype.card B : ℝ)) • colMatrix u := by
  have he := ((ofPayoffSpace u).toPayoffSpace_mem_normalizedHarmonic_iff_weighted.mp
    (by simpa using hu)).2
  ext a b
  rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, neg_mul]
  exact eq_neg_of_add_eq_zero_left (he a b)

private theorem sums_zero (hu : u ∈ normalizedHarmonicSubspace (action A B)) :
    (∀ b, ∑ a, rowMatrix u a b = 0) ∧ (∀ a, ∑ b, colMatrix u a b = 0) :=
  (ofPayoffSpace u).toPayoffSpace_mem_orthogonal_iff.mp (by simpa using hu.1)

/-- The homogeneous CE equations on a normalized harmonic bimatrix act
independently on the rows and columns of the joint array.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, eqs. (B3)–(B4). -/
theorem mem_obedienceSubspace_iff_matrix (hu : u ∈ normalizedHarmonicSubspace (action A B))
    (x : (∀ i, action A B i) → ℝ) :
    x ∈ obedienceSubspace (action A B) u ↔
      (∀ a, (fun b => x (profileEquiv A B (a, b))) ∈ LinearMap.ker (rowMatrix u).mulVecLin) ∧
      (∀ b, (fun a => x (profileEquiv A B (a, b))) ∈ LinearMap.ker (colMatrix u)ᵀ.mulVecLin) := by
  classical
  rw [mem_obedienceSubspace_iff, switchLoss_eq_zero_iff_of_normalized _ hu.1]
  have hr (a c : A) :
      (∑ s : ∀ i, action A B i, if s row = a then x s * u (Function.update s row c) row else 0) =
        ((rowMatrix u).mulVecLin (fun b => x (profileEquiv A B (a, b)))) c := by
    rw [← (profileEquiv A B).sum_comp, Fintype.sum_prod_type, Fintype.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [ite_eq_left (show profileEquiv A B (a, b) row = a from rfl)]
      have he : Function.update (profileEquiv A B (a, b)) row c =
          profileEquiv A B (c, b) := funext fun i => by cases i <;> rfl
      rw [he, mul_comm]
      rfl
    · intro d hd
      exact Finset.sum_eq_zero fun b _ => ite_eq_right hd
  have hc (b d : B) :
      (∑ s : ∀ i, action A B i, if s col = b then x s * u (Function.update s col d) col else 0) =
        ((colMatrix u)ᵀ.mulVecLin (fun a => x (profileEquiv A B (a, b)))) d := by
    rw [← (profileEquiv A B).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
      Fintype.sum_eq_single b]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [ite_eq_left (show profileEquiv A B (a, b) col = b from rfl)]
      have he : Function.update (profileEquiv A B (a, b)) col d =
          profileEquiv A B (a, d) := funext fun i => by cases i <;> rfl
      rw [he, mul_comm]
      rfl
    · intro c hc
      exact Finset.sum_eq_zero fun a _ => ite_eq_right hc
  constructor
  · intro h
    exact ⟨fun a => funext fun c => (hr a c).symm.trans (h row a c),
      fun b => funext fun d => (hc b d).symm.trans (h col b d)⟩
  · rintro ⟨h₁, h₂⟩ i a c
    cases i
    · exact (hr a c).trans (congrFun (LinearMap.mem_ker.mp (h₁ a)) c)
    · exact (hc a c).trans (congrFun (LinearMap.mem_ker.mp (h₂ a)) c)

/-- An independent mixed profile is Nash precisely when each player's
law annihilates the other player's payoff matrix. -/
theorem mixedPair_isNashEquilibrium_iff (hu : u ∈ normalizedHarmonicSubspace (action A B))
    (p : MixedStrategy A) (q : MixedStrategy B) :
    (StrategicGame.ofPayoff _ u).mixedExtension.IsNashEquilibrium (mixedPair p q) ↔
      (q.weights : B → ℝ) ∈ LinearMap.ker (rowMatrix u).mulVecLin ∧
      (p.weights : A → ℝ) ∈ LinearMap.ker (colMatrix u)ᵀ.mulVecLin := by
  rw [← StrategicGame.isCorrelatedEquilibrium_independentProduct_iff,
    isCorrelatedEquilibrium_iff_switchLoss_eq_zero _ hu.2, ← mem_obedienceSubspace_iff,
    mem_obedienceSubspace_iff_matrix hu]
  have hr (a : A) : (fun b => (independentProduct (mixedPair p q)).weights
      (profileEquiv A B (a, b))) = p.weights a • (q.weights : B → ℝ) := by
    funext b
    rw [independentProduct_mixedPair]
    rfl
  have hc (b : B) : (fun a => (independentProduct (mixedPair p q)).weights
      (profileEquiv A B (a, b))) = q.weights b • (p.weights : A → ℝ) := by
    funext a
    rw [independentProduct_mixedPair, mul_comm]
    rfl
  simp_rw [hr, hc]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨a, ha⟩ := p.support_weights_nonempty
    obtain ⟨b, hb⟩ := q.support_weights_nonempty
    exact ⟨(Submodule.smul_mem_iff _ (Finsupp.mem_support_iff.mp ha)).mp (h₁ a),
      (Submodule.smul_mem_iff _ (Finsupp.mem_support_iff.mp hb)).mp (h₂ b)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun _ => Submodule.smul_mem _ _ h₁, fun _ => Submodule.smul_mem _ _ h₂⟩

variable [Nonempty A] [Nonempty B]

/-- The nonzero scaling from Theorem 5.6 preserves rank. -/
theorem rank_rowMatrix_eq_colMatrix (hu : u ∈ normalizedHarmonicSubspace (action A B)) :
    (rowMatrix u).rank = (colMatrix u).rank := by
  have he := congrArg Matrix.rank (weighted_rowMatrix_eq_neg_colMatrix hu)
  rwa [Matrix.rank_smul_of_mem_nonZeroDivisors _
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)),
    Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))] at he

omit [Nonempty B] in
/-- The right kernel contains the constant vectors. -/
theorem one_mem_ker_rowMatrix (hu : u ∈ normalizedHarmonicSubspace (action A B)) :
    (1 : B → ℝ) ∈ LinearMap.ker (rowMatrix u).mulVecLin := by
  rw [LinearMap.mem_ker]
  funext a
  change ∑ b, rowMatrix u a b * (1 : ℝ) = 0
  simp only [mul_one]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card A : ℝ) ≠ 0)
  rw [mul_zero, Finset.mul_sum]
  have he (b : B) : (Fintype.card A : ℝ) * rowMatrix u a b =
      -(Fintype.card B : ℝ) * colMatrix u a b :=
    congrFun (congrFun (weighted_rowMatrix_eq_neg_colMatrix hu) a) b
  simp_rw [he, ← Finset.mul_sum, (sums_zero hu).2 a, mul_zero]

/-- Centering always costs at least one rank. -/
theorem rank_rowMatrix_le (hu : u ∈ normalizedHarmonicSubspace (action A B)) :
    (rowMatrix u).rank ≤ Fintype.card B - 1 := by
  have h := (rowMatrix u).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card] at h
  have hl := Submodule.finrank_mono
    ((Submodule.span_singleton_le_iff_mem ..).mpr (one_mem_ker_rowMatrix hu))
  rw [finrank_span_singleton (one_ne_zero : (1 : B → ℝ) ≠ 0)] at hl
  unfold Matrix.rank
  omega

private theorem ker_rowMatrix (hu : u ∈ normalizedHarmonicSubspace (action A B))
    (hr : (rowMatrix u).rank = Fintype.card B - 1) :
    LinearMap.ker (rowMatrix u).mulVecLin = Submodule.span ℝ {(1 : B → ℝ)} := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem ..).mpr (one_mem_ker_rowMatrix hu))
  rw [finrank_span_singleton (one_ne_zero : (1 : B → ℝ) ≠ 0)]
  have he := (rowMatrix u).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_fintype_fun_eq_card, ← Matrix.rank, hr] at he
  have := Fintype.card_pos (α := B)
  omega

/- Repeat a vector across all columns, using the probability coordinates
of the original graph. -/
private def repeatColumns (A B : Type u) :
    (A → ℝ) →ₗ[ℝ] ((∀ i, action A B i) → ℝ) where
  toFun x s := x (s row)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem repeatColumns_injective (A B : Type u) [Nonempty B] :
    Function.Injective (repeatColumns A B) := by
  intro x y he
  funext a
  exact congrFun he (profileEquiv A B (a, Classical.arbitrary B))

private theorem obedienceSubspace_eq_map (hu : u ∈ normalizedHarmonicSubspace (action A B))
    (hr : (rowMatrix u).rank = Fintype.card B - 1) :
    obedienceSubspace (action A B) u =
      (LinearMap.ker (colMatrix u)ᵀ.mulVecLin).map (repeatColumns A B) := by
  ext x
  rw [mem_obedienceSubspace_iff_matrix hu]
  constructor
  · rintro ⟨h₁, h₂⟩
    let b := Classical.arbitrary B
    refine ⟨_, h₂ b, ?_⟩
    funext s
    have h := h₁ (s row)
    rw [ker_rowMatrix hu hr, Submodule.mem_span_singleton] at h
    obtain ⟨c, hc⟩ := h
    change x (profileEquiv A B (s row, b)) = x s
    have he : profileEquiv A B (s row, s col) = s := (profileEquiv A B).apply_symm_apply s
    exact (congrFun hc b).symm.trans ((congrFun hc (s col)).trans (congrArg x he))
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun a => ?_, fun _ => hy⟩
    rw [ker_rowMatrix hu hr, Submodule.mem_span_singleton]
    exact ⟨y a, funext fun _ => mul_one _⟩

/-- Subtract own-action averages before testing the rank of the row matrix. -/
noncomputable def centered (u : PayoffSpace (action A B) ℝ) :=
  u - nonStrategicProj (action A B) u

omit [Nonempty A] [Nonempty B] in
/-- Centering a harmonic game produces a normalized harmonic game. -/
theorem centered_mem (hu : u ∈ harmonicSubspace (action A B)) :
    centered u ∈ normalizedHarmonicSubspace (action A B) := by
  refine ⟨sub_nonStrategicProj_mem_orthogonal _ _, ?_⟩
  change centered u ∈ harmonicSubspace (action A B)
  rw [mem_harmonicSubspace_iff, centered, payoffDiff_sub_nonStrategicProj]
  exact hu

omit [Nonempty A] [Nonempty B] in
private theorem ce_centered_iff (u : PayoffSpace (action A B) ℝ)
    (μ : StdSimplex ℝ (∀ i, action A B i)) :
    (StrategicGame.ofPayoff _ (centered u)).IsCorrelatedEquilibrium μ ↔
      (StrategicGame.ofPayoff _ u).IsCorrelatedEquilibrium μ :=
  isCorrelatedEquilibrium_iff_of_payoffDiff_eq _ (payoffDiff_sub_nonStrategicProj _ u) μ

/-- At maximal centered rank, every correlated equilibrium is independent.
The column player uses the uniform distribution, even if some row has zero mass.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Theorem B.2(i). -/
theorem correlatedEquilibrium_of_rank (hu : u ∈ harmonicSubspace (action A B))
    (hr : (rowMatrix (centered u)).rank = Fintype.card B - 1)
    {μ : StdSimplex ℝ (∀ i, action A B i)}
    (hμ : (StrategicGame.ofPayoff _ u).IsCorrelatedEquilibrium μ) :
    ∃ p : MixedStrategy A, μ = independentProduct (mixedPair p .barycenter) ∧
      (StrategicGame.ofPayoff _ u).mixedExtension.IsNashEquilibrium
        (mixedPair p .barycenter) := by
  have hm := (mem_obedienceSubspace_iff _ (centered u) μ.weights).mpr
    ((isCorrelatedEquilibrium_iff_switchLoss_eq_zero _ (centered_mem hu).2 μ).mp
      ((ce_centered_iff u μ).mpr hμ))
  rw [obedienceSubspace_eq_map (centered_mem hu) hr] at hm
  obtain ⟨y, _, hy⟩ := hm
  have he (s : ∀ i, action A B i) : μ.weights s = y (s row) := (congrFun hy s).symm
  have htotal : ∑ a, (Fintype.card B : ℝ) * y a = 1 := by
    have ht := μ.total_of_fintype
    rw [← (profileEquiv A B).sum_comp, Fintype.sum_prod_type] at ht
    simpa [he, profileEquiv, nsmul_eq_mul] using ht
  have hp (a : A) : 0 ≤ (Fintype.card B : ℝ) * y a := by
    apply mul_nonneg (Nat.cast_nonneg _)
    exact (μ.weights_nonneg _).trans_eq (he (profileEquiv A B (a, Classical.arbitrary B)))
  obtain ⟨p, hp⟩ := exists_weights_eq hp htotal
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have eq : μ = independentProduct (mixedPair p (StdSimplex.barycenter : MixedStrategy B)) := by
    ext s
    rw [independentProduct_mixedPair, he]
    have hb (b : B) : (StdSimplex.barycenter : MixedStrategy B).weights b =
        (Fintype.card B : ℝ)⁻¹ := StdSimplex.weights_barycenter_apply _
    rw [hb (s col), congrFun hp (s row)]
    field_simp
  refine ⟨p, eq, ?_⟩
  rw [← StrategicGame.isCorrelatedEquilibrium_independentProduct_iff, ← eq]
  exact hμ

/-- The equilibrium affine dimension at maximal centered rank is the
difference between the numbers of actions.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Theorem B.2(ii). -/
theorem finrank_correlatedWeights_of_rank (hu : u ∈ harmonicSubspace (action A B))
    (hr : (rowMatrix (centered u)).rank = Fintype.card B - 1) :
    finrank ℝ (vectorSpan ℝ (correlatedWeights (action A B) u)) =
      Fintype.card A - Fintype.card B := by
  have hs : correlatedWeights (action A B) (centered u) = correlatedWeights (action A B) u := by
    ext x
    simp only [correlatedWeights, Set.mem_ofPred_eq, ce_centered_iff]
  have hc := centered_mem hu
  have hd := finrank_correlatedWeights_add_one _ hc.2
  let W := LinearMap.ker (colMatrix (centered u))ᵀ.mulVecLin
  have hm : finrank ℝ (W.map (repeatColumns A B)) = finrank ℝ W := by
    have hi := LinearMap.finrank_range_of_inj
      (f := (repeatColumns A B).comp W.subtype)
      ((repeatColumns_injective A B).comp W.subtype_injective)
    rwa [LinearMap.range_comp, Submodule.range_subtype] at hi
  rw [hs, obedienceSubspace_eq_map hc hr, hm] at hd
  unfold W at hd
  have hk := (colMatrix (centered u))ᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Matrix.rank_transpose, ← rank_rowMatrix_eq_colMatrix hc, hr,
    finrank_fintype_fun_eq_card] at hk
  have := Fintype.card_pos (α := B)
  omega

/-- For equal action counts and maximal centered rank the uniform joint
law is the unique correlated equilibrium.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Corollary B.1. -/
theorem isCorrelatedEquilibrium_iff_eq_uniform_of_rank
    (hu : u ∈ harmonicSubspace (action A B))
    (hr : (rowMatrix (centered u)).rank = Fintype.card B - 1)
    (he : Fintype.card A = Fintype.card B) (μ : StdSimplex ℝ (∀ i, action A B i)) :
    (StrategicGame.ofPayoff _ u).IsCorrelatedEquilibrium μ ↔ μ = .barycenter := by
  have hd := finrank_correlatedWeights_of_rank hu hr
  rw [he, Nat.sub_self, Submodule.finrank_eq_zero, vectorSpan_eq_bot_iff_subsingleton] at hd
  have h := isCorrelatedEquilibrium_uniform_of_mem_harmonic _ hu
  refine ⟨fun hμ => ?_, fun heq => heq.symm ▸ h⟩
  exact StdSimplex.ext (Finsupp.ext (congrFun (hd ⟨μ, hμ, rfl⟩ ⟨_, h, rfl⟩)))

/-- If the column player has more actions, there is an injective interval
of mixed equilibria with the row player uniform. This includes rank-deficient
games and arbitrary nonstrategic shifts.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), Appendix B, Example B.1. -/
theorem exists_interval_mixedEquilibria (hu : u ∈ harmonicSubspace (action A B))
    (hsize : Fintype.card A < Fintype.card B) :
    ∃ ε > (0 : ℝ), ∃ f : Set.Ioo (-ε) ε → MixedStrategy B, Function.Injective f ∧
      ∀ t, (StrategicGame.ofPayoff _ u).mixedExtension.IsNashEquilibrium
        (mixedPair .barycenter (f t)) := by
  let K := LinearMap.ker (rowMatrix (centered u)).mulVecLin
  let p : MixedStrategy A := .barycenter
  let q : MixedStrategy B := .barycenter
  have hc := centered_mem hu
  have he (r : MixedStrategy B) :
      (StrategicGame.ofPayoff _ u).mixedExtension.IsNashEquilibrium (mixedPair p r) ↔
        (r.weights : B → ℝ) ∈ K ∧
        (p.weights : A → ℝ) ∈ LinearMap.ker (colMatrix (centered u))ᵀ.mulVecLin := by
    rw [← isNashEquilibrium_mixedExtension_iff_of_payoffDiff_eq _
      (payoffDiff_sub_nonStrategicProj _ u)]
    exact mixedPair_isNashEquilibrium_iff hc p r
  have hm := isNashEquilibrium_mixedExtension_uniform_of_mem_harmonic _ hu
  have hpq : mixedPair p q = fun i => (StdSimplex.barycenter : MixedStrategy (action A B i)) :=
    funext fun i => by cases i <;> rfl
  rw [← hpq, he] at hm
  have hpos (b : B) : 0 < q.weights b := by
    rw [show q = .barycenter from rfl, StdSimplex.weights_barycenter_apply]
    positivity
  have hdim : 1 < finrank ℝ K := by
    have hr := (rowMatrix (centered u)).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, rank_rowMatrix_eq_colMatrix hc, finrank_fintype_fun_eq_card] at hr
    have hs : (1 : A → ℝ) ∈ LinearMap.ker (colMatrix (centered u))ᵀ.mulVecLin := by
      rw [LinearMap.mem_ker]
      funext b
      change ∑ a, colMatrix (centered u) a b * (1 : ℝ) = 0
      have hn := hm.2
      rw [LinearMap.mem_ker] at hn
      have hx := congrFun hn b
      change ∑ a, colMatrix (centered u) a b * p.weights a = 0 at hx
      simp only [p, StdSimplex.weights_barycenter_apply, ← Finset.sum_mul] at hx
      simp only [mul_one]
      exact (mul_eq_zero.mp hx).resolve_right (by positivity)
    have hl := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem ..).mpr hs)
    rw [finrank_span_singleton (one_ne_zero : (1 : A → ℝ) ≠ 0)] at hl
    have ht := (colMatrix (centered u))ᵀ.mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, Matrix.rank_transpose, finrank_fintype_fun_eq_card] at ht
    unfold K
    omega
  have hdim' := finrank_vectorSpan_simplexSlice hm.1 hpos
  have hne : vectorSpan ℝ (simplexSlice K) ≠ ⊥ :=
    mt Submodule.finrank_eq_zero.mpr (by omega)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [vectorSpan_simplexSlice hm.1 hpos] at hv
  obtain ⟨ε, hε, ht⟩ := Metric.eventually_nhds_iff.mp
    (eventually_mem_simplexSlice hm.1 hpos hv.1 hv.2)
  have hs (t : Set.Ioo (-ε) ε) : (q.weights : B → ℝ) + t.val • v ∈ simplexSlice K :=
    ht (by rw [Real.dist_eq, sub_zero, abs_lt]; exact t.property)
  choose f hf using fun t => exists_weights_eq (hs t).2.1 (hs t).2.2
  refine ⟨ε, hε, f, ?_, fun t => (he _).mpr ⟨?_, hm.2⟩⟩
  · intro s t h
    have eq := (hf s).symm.trans ((congrArg (fun r : MixedStrategy B =>
      (r.weights : B → ℝ)) h).trans (hf t))
    exact Subtype.ext (smul_left_injective ℝ hv0 (add_left_cancel eq))
  · rw [hf]
    exact (hs t).1

end

end GameTheoryLib.TwoPlayerGame
