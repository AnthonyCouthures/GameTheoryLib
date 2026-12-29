module

public import Mathlib.Geometry.Convex.ConvexSpace.Module
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Concave envelopes on the simplex

A distribution can be split into several distributions whose average it is. The concave envelope
of a function gives the supremum of the average values over all splittings. It is the smallest
concave function above the given one. If the function is continuous and there are finitely many
outcomes, an optimal splitting exists, and the envelope is also the infimum of the linear functions
above the given function.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity
open scoped Pointwise

section ConvexHull

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Carathéodory on a prescribed finite alphabet. Unused labels have zero
mass and still name points in the original set. -/
theorem exists_fin_simplex_of_mem_convexHull [FiniteDimensional ℝ E] {K : Set E} {x : E}
    (hx : x ∈ convexHull ℝ K)
    {n : ℕ} (hn : Module.finrank ℝ E + 1 ≤ n) :
    ∃ (p : StdSimplex ℝ (Fin n)) (f : Fin n → E), (∀ i, f i ∈ K) ∧
      ∑ i, p.weights i • f i = x := by
  classical
  obtain ⟨z₀, hz₀⟩ := convexHull_nonempty_iff.mp (Set.nonempty_of_mem hx)
  obtain ⟨ι, _, z, w, hz, hind, hw, hw₁, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  obtain ⟨e⟩ : Nonempty (ι ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin]
    exact (AffineIndependent.card_le_finrank_succ hind).trans
      ((Nat.succ_le_succ (Submodule.finrank_le _)).trans hn))
  let w₀ : Fin n → ℝ := 0
  have hw' : ∑ i, Function.extend e w w₀ i = 1 := by
    rw [← hw₁]
    exact (Fintype.sum_of_injective e e.injective w (Function.extend e w w₀)
      (fun i hi => Function.extend_apply' w w₀ i hi)
      fun i => (e.injective.extend_apply w w₀ i).symm).symm
  refine ⟨⟨Finsupp.equivFunOnFinite.symm (Function.extend e w w₀), ?_, ?_⟩,
    Function.extend e z fun _ => z₀, fun i => ?_, ?_⟩
  · intro i
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      simpa [e.injective.extend_apply] using (hw j).le
    · simp [Function.extend_apply' _ _ _ hi, w₀]
  · rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hw'
  · by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      simpa [e.injective.extend_apply] using hz ⟨j, rfl⟩
    · simpa [Function.extend_apply' _ _ _ hi] using hz₀
  · change ∑ i, Function.extend e w w₀ i • Function.extend e z (fun _ => z₀) i = _
    refine (Fintype.sum_of_injective e e.injective (fun i => w i • z i) _ (fun i hi => ?_)
      fun i => ?_).symm
    · simp [Function.extend_apply' _ _ _ hi, w₀]
    · simp [e.injective.extend_apply]

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

/-- In a space of finite dimension, the convex hull of a compact set is compact. By Carathéodory's
theorem, a bounded number of points suffices for every element of the hull. -/
theorem isCompact_convexHull {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  let n := Module.finrank ℝ E + 1
  let S : Set (Fin n → ℝ) := Set.range fun p : StdSimplex ℝ (Fin n) => (p.weights : Fin n → ℝ)
  have hS : IsCompact S :=
    isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin n)).continuous
  let φ (y : (Fin n → ℝ) × (Fin n → E)) : E := ∑ i, y.1 i • y.2 i
  have hφ : Continuous φ := by fun_prop
  convert (hS.prod (isCompact_univ_pi fun _ : Fin n => hK)).image hφ using 1
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨p, f, hf, he⟩ := exists_fin_simplex_of_mem_convexHull hx le_rfl
    exact ⟨(p.weights, f), ⟨⟨p, rfl⟩, fun i _ => hf i⟩, he⟩
  · rintro _ ⟨⟨_, z⟩, ⟨⟨p, rfl⟩, hz⟩, rfl⟩
    refine (convex_convexHull ℝ K).sum_mem (fun i _ => p.weights_nonneg i) ?_ fun i _ =>
      subset_convexHull ℝ K (hz i trivial)
    simp

end ConvexHull

/-- Averaging each coordinate under the same finitely supported law gives a
point of the convex hull, even for an infinite index set. -/
theorem average_mem_convexHull {I J : Type*} {K : Set (J → ℝ)}
    (p : StdSimplex ℝ I) {f : I → J → ℝ} (hf : ∀ i, f i ∈ K) :
    (fun j => p.iConvexComb fun i => f i j) ∈ convexHull ℝ K := by
  have h := (convex_convexHull ℝ K).sum_mem (t := p.weights.support) (w := p.weights)
    (fun i _ => p.weights_nonneg i) p.total (fun i _ => subset_convexHull ℝ K (hf i))
  convert h using 1
  funext j
  simp only [iConvexComb_eq_sum, Finsupp.sum, Finset.sum_apply, Pi.smul_apply]

variable {ι : Type*} {f g : StdSimplex ℝ ι → ℝ}

/-- The concave envelope of `f` at `p` is the supremum of the average values of `f` over all ways to
write `p` as an average of finitely many distributions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33, equation (14.131).
There, it is the smallest concave function above `f`. -/
@[expose]
noncomputable def concaveEnvelope (f : StdSimplex ℝ ι → ℝ) (p : StdSimplex ℝ ι) : ℝ :=
  ⨆ μ : {μ : StdSimplex ℝ (StdSimplex ℝ ι) // μ.sConvexComb = p}, μ.1.iConvexComb f

/-- The averages of a bounded function are bounded. -/
private theorem bddAbove_range_iConvexComb (hf : BddAbove (Set.range f)) (p : StdSimplex ℝ ι) :
    BddAbove (Set.range fun μ : {μ : StdSimplex ℝ (StdSimplex ℝ ι) // μ.sConvexComb = p} =>
      μ.1.iConvexComb f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, ?_⟩
  rintro _ ⟨μ, rfl⟩
  exact (iConvexComb_mono fun q _ => hC ⟨q, rfl⟩).trans_eq (iConvexComb_const μ.1 C)

/-- No splitting yields more than the concave envelope. -/
theorem iConvexComb_le_concaveEnvelope (hf : BddAbove (Set.range f))
    (μ : StdSimplex ℝ (StdSimplex ℝ ι)) :
    μ.iConvexComb f ≤ concaveEnvelope f μ.sConvexComb :=
  le_ciSup (bddAbove_range_iConvexComb hf _) ⟨μ, rfl⟩

/-- The concave envelope lies above the function. -/
theorem le_concaveEnvelope (hf : BddAbove (Set.range f)) (p : StdSimplex ℝ ι) :
    f p ≤ concaveEnvelope f p := by
  simpa using iConvexComb_le_concaveEnvelope hf (.single p)

/-- Every concave function above `f` lies above the concave envelope of `f`. -/
theorem concaveEnvelope_le (hg : ∀ μ : StdSimplex ℝ (StdSimplex ℝ ι),
    μ.iConvexComb g ≤ g μ.sConvexComb) (hfg : ∀ p, f p ≤ g p) (p : StdSimplex ℝ ι) :
    concaveEnvelope f p ≤ g p := by
  have : Nonempty {μ : StdSimplex ℝ (StdSimplex ℝ ι) // μ.sConvexComb = p} :=
    ⟨⟨.single p, sConvexComb_single p⟩⟩
  refine ciSup_le ?_
  rintro ⟨μ, rfl⟩
  exact (iConvexComb_mono fun q _ => hfg q).trans (hg μ)

/-- The concave envelope is concave. -/
theorem iConvexComb_concaveEnvelope_le (hf : BddAbove (Set.range f))
    (μ : StdSimplex ℝ (StdSimplex ℝ ι)) :
    μ.iConvexComb (concaveEnvelope f) ≤ concaveEnvelope f μ.sConvexComb := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have key (p : StdSimplex ℝ ι) : ∃ ν : StdSimplex ℝ (StdSimplex ℝ ι),
      ν.sConvexComb = p ∧ concaveEnvelope f p ≤ ν.iConvexComb f + ε := by
    have : Nonempty {μ : StdSimplex ℝ (StdSimplex ℝ ι) // μ.sConvexComb = p} :=
      ⟨⟨.single p, sConvexComb_single p⟩⟩
    obtain ⟨⟨ν, hν⟩, h⟩ := exists_lt_of_lt_ciSup (sub_lt_self (concaveEnvelope f p) hε)
    exact ⟨ν, hν, (sub_lt_iff_lt_add.mp h).le⟩
  choose ν hν h using key
  -- Split every distribution in the support of `μ` almost optimally.
  have hsplit : (μ.iConvexComb ν).sConvexComb = μ.sConvexComb := by
    rw [← iConvexComb_id, ← iConvexComb_assoc, ← iConvexComb_id]
    exact iConvexComb_congr fun p _ => (iConvexComb_id _).trans (hν p)
  calc μ.iConvexComb (concaveEnvelope f)
      ≤ μ.iConvexComb (fun p => (ν p).iConvexComb f) + ε := iConvexComb_le_add μ fun p _ => h p
    _ = (μ.iConvexComb ν).iConvexComb f + ε := by rw [iConvexComb_assoc]
    _ ≤ concaveEnvelope f μ.sConvexComb + ε := by
        rw [← hsplit]
        exact add_le_add_left (iConvexComb_le_concaveEnvelope hf _) ε

section Finite

variable [Finite ι]

/-- The distributions together with the values of `f`, as a set of vectors. -/
private noncomputable def graph (f : StdSimplex ℝ ι → ℝ) : Set ((ι → ℝ) × ℝ) :=
  Set.range fun q : StdSimplex ℝ ι => ((q.weights : ι → ℝ), f q)

private theorem isCompact_convexHull_graph (hf : Continuous f) :
    IsCompact (convexHull ℝ (graph f)) :=
  isCompact_convexHull (isCompact_range
    ((StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous.prodMk hf))

omit [Finite ι] in
/-- The points of the convex hull of the graph correspond to the splittings. -/
private theorem mem_convexHull_graph_iff {p : StdSimplex ℝ ι} {v : ℝ} :
    ((p.weights : ι → ℝ), v) ∈ convexHull ℝ (graph f) ↔
      ∃ μ : StdSimplex ℝ (StdSimplex ℝ ι), μ.sConvexComb = p ∧ μ.iConvexComb f = v := by
  constructor
  · intro h
    obtain ⟨κ, _, w, z, hw, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp h
    choose q hq using hz
    let m : StdSimplex ℝ κ := ⟨Finsupp.equivFunOnFinite.symm w, hw, by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      exact hw₁⟩
    refine ⟨m.map q, ?_, ?_⟩
    · refine StdSimplex.ext (Finsupp.ext fun i => ?_)
      have h₁ := congrFun (congrArg Prod.fst hsum) i
      rw [sConvexComb_map, weights_iConvexComb_apply, iConvexComb_eq_univ_sum]
      refine Eq.trans ?_ h₁
      rw [Prod.fst_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ => by rw [← hq k]; rfl
    · have h₁ := congrArg Prod.snd hsum
      rw [iConvexComb_map, iConvexComb_eq_univ_sum]
      refine Eq.trans ?_ h₁
      rw [Prod.snd_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [← hq k]; rfl
  · rintro ⟨μ, rfl, rfl⟩
    have h : ((μ.sConvexComb.weights : ι → ℝ), μ.iConvexComb f) =
        ∑ q ∈ μ.weights.support, μ.weights q • ((q.weights : ι → ℝ), f q) := by
      refine Prod.ext (funext fun i => ?_) ?_
      · dsimp only
        rw [← iConvexComb_id, weights_iConvexComb_apply, iConvexComb_eq_sum, Prod.fst_sum,
          Finset.sum_apply]
        rfl
      · rw [iConvexComb_eq_sum, Prod.snd_sum]
        rfl
    rw [h]
    exact (convex_convexHull ℝ _).sum_mem (fun q _ => μ.weights_nonneg q) μ.total
      fun q _ => subset_convexHull ℝ _ ⟨q, rfl⟩

/-- If `f` is continuous and there are finitely many outcomes, some splitting attains the concave
envelope. -/
theorem exists_iConvexComb_eq_concaveEnvelope (hf : Continuous f) (p : StdSimplex ℝ ι) :
    ∃ μ : StdSimplex ℝ (StdSimplex ℝ ι),
      μ.sConvexComb = p ∧ μ.iConvexComb f = concaveEnvelope f p := by
  let V : Set ℝ := {v | ((p.weights : ι → ℝ), v) ∈ convexHull ℝ (graph f)}
  have hV : V = Set.range fun μ : {μ : StdSimplex ℝ (StdSimplex ℝ ι) // μ.sConvexComb = p} =>
      μ.1.iConvexComb f := by
    ext v
    refine mem_convexHull_graph_iff.trans ⟨?_, ?_⟩
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨⟨μ, hμ⟩, rfl⟩
    · rintro ⟨μ, rfl⟩
      exact ⟨μ.1, μ.2, rfl⟩
  have hclosed : IsClosed V :=
    (isCompact_convexHull_graph hf).isClosed.preimage (Continuous.prodMk_right _)
  have hne : V.Nonempty :=
    ⟨f p, mem_convexHull_graph_iff.mpr ⟨.single p, sConvexComb_single p, iConvexComb_single p f⟩⟩
  have hmem : sSup V ∈ V := hclosed.csSup_mem hne
    (hV ▸ bddAbove_range_iConvexComb (isCompact_range hf).bddAbove p)
  obtain ⟨μ, hμ, h⟩ := mem_convexHull_graph_iff.mp hmem
  exact ⟨μ, hμ, h.trans (by rw [hV]; rfl)⟩

omit [Finite ι] in
/-- A linear function above `f` lies above the concave envelope of `f`. -/
theorem concaveEnvelope_le_iConvexComb {a : ι → ℝ} (ha : ∀ q, f q ≤ q.iConvexComb a)
    (p : StdSimplex ℝ ι) : concaveEnvelope f p ≤ p.iConvexComb a := by
  refine concaveEnvelope_le (g := fun q => q.iConvexComb a) (fun μ => ?_) ha p
  rw [← iConvexComb_id, iConvexComb_assoc]
  rfl

/-- If `f` is continuous and there are finitely many outcomes, some linear function above `f`
comes arbitrarily close to the concave envelope at a given distribution.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33 (e), where some linear
function attains the value. -/
theorem exists_iConvexComb_lt (hf : Continuous f) (p : StdSimplex ℝ ι) {c : ℝ}
    (hc : concaveEnvelope f p < c) :
    ∃ a : ι → ℝ, (∀ q, f q ≤ q.iConvexComb a) ∧ p.iConvexComb a < c := by
  classical
  let := Fintype.ofFinite ι
  have hbdd := (isCompact_range hf).bddAbove
  -- Separate `(p, c)` from the points on or below the convex hull of the graph.
  let T : Set ((ι → ℝ) × ℝ) := {0} ×ˢ Set.Iic 0
  let H : Set ((ι → ℝ) × ℝ) := convexHull ℝ (graph f) + T
  have hH : IsClosed H :=
    (isClosed_singleton.prod isClosed_Iic).add_left_of_isCompact (isCompact_convexHull_graph hf)
  have hHc : Convex ℝ H :=
    (convex_convexHull ℝ _).add ((convex_singleton _).prod (convex_Iic _))
  have hmem {q : StdSimplex ℝ ι} {t : ℝ} (ht : t ≤ 0) :
      ((q.weights : ι → ℝ), f q + t) ∈ H :=
    ⟨_, subset_convexHull ℝ _ ⟨q, rfl⟩, (0, t), ⟨rfl, ht⟩, by simp⟩
  have hp : ((p.weights : ι → ℝ), c) ∉ H := by
    rintro ⟨⟨x, v⟩, hv, ⟨y, t⟩, ⟨hy, ht⟩, h⟩
    obtain rfl : y = 0 := hy
    simp only [Prod.mk_add_mk, add_zero, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨μ, hμ, rfl⟩ := mem_convexHull_graph_iff.mp hv
    have h₁ := iConvexComb_le_concaveEnvelope hbdd μ
    rw [hμ] at h₁
    have ht' : t ≤ 0 := ht
    linarith
  obtain ⟨F, r, hF, hr⟩ := geometric_hahn_banach_closed_point hHc hH hp
  let b (i : ι) : ℝ := F (Pi.single i 1, 0)
  let β : ℝ := F (0, 1)
  have hFq (q : StdSimplex ℝ ι) (v : ℝ) :
      F ((q.weights : ι → ℝ), v) = q.iConvexComb b + v * β := by
    have h₁ : ((q.weights : ι → ℝ), v) =
        ∑ i, q.weights i • ((Pi.single i (1 : ℝ) : ι → ℝ), (0 : ℝ)) +
          v • ((0 : ι → ℝ), (1 : ℝ)) := by
      refine Prod.ext (funext fun j => ?_) ?_
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [h₁, map_add, map_sum, iConvexComb_eq_univ_sum]
    simp only [map_smul, smul_eq_mul, b, β]
  have hle {q : StdSimplex ℝ ι} {t : ℝ} (ht : t ≤ 0) :
      q.iConvexComb b + (f q + t) * β < r := by
    rw [← hFq]
    exact hF _ (hmem ht)
  rw [hFq] at hr
  have hfc : f p < c := (le_concaveEnvelope hbdd p).trans_lt hc
  have hβ : 0 < β := by
    have h₁ := hle (q := p) (t := 0) le_rfl
    nlinarith
  have ha (q : StdSimplex ℝ ι) :
      q.iConvexComb (fun i => (r - b i) / β) = (r - q.iConvexComb b) / β := by
    have h₁ : (fun i => (r - b i) / β) = fun i => -β⁻¹ * b i + r / β := by
      funext i
      field_simp
      ring
    rw [h₁, iConvexComb_add_const, iConvexComb_const_mul]
    field_simp
    ring
  refine ⟨fun i => (r - b i) / β, fun q => ?_, ?_⟩
  · rw [ha, le_div_iff₀ hβ]
    linarith [hle (q := q) (t := 0) le_rfl]
  · rw [ha, div_lt_iff₀ hβ]
    linarith

end Finite

end

end GameTheoryLib.MathlibExtras
