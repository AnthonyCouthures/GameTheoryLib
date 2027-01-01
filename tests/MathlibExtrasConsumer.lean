import GameTheoryLib.MathlibExtras
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

open GameTheoryLib.MathlibExtras

-- Keep sections sorted alphabetically by topic.

section Berge

-- The largest value of a continuous function on a fixed compact set depends continuously on `x`.
example {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous fun x => sSup (f x '' Set.Icc 0 1) :=
  continuous_iff_continuousAt.mpr fun _ => continuousAt_sSup_image (Γ := fun _ => Set.Icc 0 1) hf
    (.of_forall_isOpen fun _ _ h => .of_forall fun _ => h) (fun _ h => .of_forall fun _ => h)
    isCompact_Icc ⟨0, by simp⟩

-- If every maximizer at `x` is positive, then the maximizers close to `x` are positive too.
example {X : Type*} [TopologicalSpace X] {f : X → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {x : X} (h : ∀ y ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (f x) (Set.Icc 0 1) y → 0 < y) :
    ∀ᶠ x' in nhds x, ∀ y ∈ Set.Icc (0 : ℝ) 1, IsMaxOn (f x') (Set.Icc 0 1) y → 0 < y := by
  have hu := upperHemicontinuousAt_setOf_isMaxOn (x := x) (Γ := fun _ => Set.Icc 0 1) hf
    (.of_forall_isOpen fun _ _ h => .of_forall fun _ => h) (fun _ h => .of_forall fun _ => h)
    isCompact_Icc
  filter_upwards [hu.forall_isOpen (Set.Ioi 0) isOpen_Ioi fun y hy => h y hy.1 hy.2]
    with x' hx' y hy hmax
  exact hx' ⟨hy, hmax⟩

end Berge

section ProductMeasure

open MeasureTheory

-- A function of one coordinate has the mean of the new factor.
example {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Integrable (fun x : Fin 2 → ℝ => f (x 0))
      (Measure.pi (Function.update (fun _ => μ) 0 ν))) :
    ∫ x : Fin 2 → ℝ, f (x 0) ∂Measure.pi (Function.update (fun _ => μ) 0 ν) = ∫ a, f a ∂ν := by
  rw [integral_pi_update hf]
  simp

-- Redraw a coordinate from its own law: the product measure does not change.
example (μ : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (i : Fin 2) :
    ((μ i).prod (Measure.pi μ)).map (fun p => Function.update p.2 i p.1) = Measure.pi μ := by
  exact (map_update_prod_pi μ i (μ i)).trans (by rw [Function.update_eq_self])

end ProductMeasure

section ConcaveEnvelopes

open Convexity

-- The concave envelope of a linear function is the function itself.
example {ι : Type*} [Finite ι] (a : ι → ℝ) (p : StdSimplex ℝ ι)
    (h : Continuous fun q : StdSimplex ℝ ι => q.iConvexComb a) :
    concaveEnvelope (fun q => q.iConvexComb a) p = p.iConvexComb a :=
  le_antisymm (concaveEnvelope_le_iConvexComb (fun _ => le_rfl) p)
    (le_concaveEnvelope (isCompact_range h).bddAbove p)

-- The average over the outcomes is one possible splitting.
example {ι : Type*} [Finite ι] {f : StdSimplex ℝ ι → ℝ} (hf : Continuous f)
    (p : StdSimplex ℝ ι) : (p.iConvexComb fun i => f (.single i)) ≤ concaveEnvelope f p := by
  have h := iConvexComb_le_concaveEnvelope (isCompact_range hf).bddAbove (p.map .single)
  rwa [iConvexComb_map, show (p.map StdSimplex.single).sConvexComb = p from
    StdSimplex.iConvexComb_single p] at h

-- Four labels suffice for any target in a three-dimensional hull.
example {K : Set (Fin 3 → ℝ)} {v : Fin 3 → ℝ} (hv : v ∈ convexHull ℝ K) :
    ∃ (p : StdSimplex ℝ (Fin 4)) (z : Fin 4 → Fin 3 → ℝ),
      (∀ i, z i ∈ K) ∧ ∑ i, p.weights i • z i = v :=
  exists_fin_simplex_of_mem_convexHull hv (by simp)

-- The averaging index itself need not be finite.
example (p : StdSimplex ℝ ℕ) (f : ℕ → Bool → ℝ) :
    (fun j => p.iConvexComb fun i => f i j) ∈ convexHull ℝ (Set.range f) :=
  average_mem_convexHull p (fun _ => Set.mem_range_self _)

end ConcaveEnvelopes

section ConvexApproximation

open Filter Metric Topology

-- At the center every continuous direction works.
example {ι : Type*} [Fintype ι] (c u : ι → ℝ) :
    ∀ᶠ p : (ι → ℝ) × ℝ in 𝓝 (c, 0), p.1 ∈ euclideanClosedBall c 1 → 0 ≤ p.2 →
      p.1 + p.2 • u ∈ euclideanClosedBall c 1 :=
  eventually_mem_euclideanClosedBall (f := fun _ => u) zero_lt_one continuous_const
    (fun h => (h rfl).elim)

-- A closed Euclidean ball fits into any given neighborhood in the Pi topology.
example {ι : Type*} [Fintype ι] {c : ι → ℝ} {K : Set (ι → ℝ)} (h : c ∈ interior K) :
    ∃ B ∈ 𝓝 c, IsCompact B ∧ Convex ℝ B ∧ B ⊆ K := by
  obtain ⟨r, hr, hs⟩ := exists_euclideanClosedBall_subset (mem_interior_iff_mem_nhds.mp h)
  exact ⟨_, euclideanClosedBall_mem_nhds c hr, isCompact_euclideanClosedBall _ _,
    convex_euclideanClosedBall _ _, hs⟩

example {K : Set ℝ} (hk : IsCompact K) (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    {s : ℕ → Set ℝ} (hs : ∀ n, s n ⊆ K)
    (he : ∀ C, IsCompact C → C ⊆ interior K → ∀ᶠ n in atTop, C ⊆ s n) :
    Tendsto (fun n => hausdorffDist (s n) K) atTop (𝓝 0) :=
  tendsto_hausdorffDist_of_interior hk hc hi (.of_forall hs) he

end ConvexApproximation

section ConvexDuality

-- A price of two for the constraint `1 ≤ x` replaces it, and `x = 1` minimizes `x ^ 2`.
example : IsMinOn (fun x : ℝ => x ^ 2) {x ∈ Set.univ | ∀ _ : Unit, 1 - x ≤ 0} 1 :=
  isMinOn_of_isMinOn_add_sum_mul (g := fun _ x => 1 - x) (l := fun _ => 2) (fun _ => zero_le_two)
    (by simp) (isMinOn_iff.mpr fun x _ => by simp; nlinarith [sq_nonneg (x - 1)])

-- Every convex problem on an interval with a strictly feasible point has a price for its budget.
example {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Icc 0 1) f)
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≤ 1 / 2 → 0 ≤ f x) :
    ∃ p : ℝ, 0 ≤ p ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x + p * (x - 1 / 2) := by
  obtain ⟨l, hl, hv⟩ := exists_multipliers_of_slater (g := fun (_ : Unit) x => x - 1 / 2) hf
    (fun _ => (convexOn_id (convex_Icc 0 1)).sub (concaveOn_const _ (convex_Icc 0 1)))
    ⟨0, by simp, by simp⟩ fun x hx hgx => h x hx (sub_nonpos.mp (hgx ()))
  exact ⟨l (), hl (), by simpa using hv⟩

end ConvexDuality

section CoordinateSeparation

variable {ι : Type*} {F : Set (ι → ℝ)} {v : ι → ℝ} (hc : Convex ℝ F) (hv : v ∈ F)
  (hl : ∀ i, ∃ x ∈ F, x i < v i)

include hc hv hl

-- If no pair has the same positive affine class, every coordinate
-- can be the unique minimum of its own column in a common finite table.
example [Finite ι] (ha : ∀ i j, i ≠ j → ¬∃ c d : ℝ, 0 < d ∧ ∀ z ∈ F, z i = c + d * z j) :
    ∃ w : ι → ι → ℝ, (∀ i, w i ∈ F) ∧ ∀ i j, i ≠ j → w i i < w j i := by
  obtain ⟨w, hw, _, hs⟩ := exists_strict_coordinate_minima hc hv hl ha
  exact ⟨w, hw, hs⟩

example (i j : ι) (h : ∀ x ∈ F, ∀ y ∈ F, x i < y i → x j ≤ y j) :
    ∃ c d : ℝ, 0 < d ∧ ∀ z ∈ F, z i = c + d * z j :=
  exists_affine_of_no_opposite hc hv (hl i) (hl j) h

end CoordinateSeparation

section DiscountedChains

open Convexity MeasureTheory

variable {S : Type*} [Finite S] (P : S → StdSimplex ℝ S) (f : S → ℝ) (s : S)

-- With factor zero only the first date counts.
example : discountedSum P 0 f s = f s := by
  rw [discountedSum_eq (by simp), zero_mul, add_zero]

-- A chain that never moves collects the same amount at every date.
example {β : ℝ} (hβ : |β| < 1) :
    discountedSum (fun s => .single s) β f = fun s => f s / (1 - β) := by
  refine (eq_discountedSum hβ fun s => ?_).symm
  have h : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  rw [iConvexComb_single]
  field_simp
  ring

example {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β < 1) {g : S → ℝ} (h : ∀ s, f s ≤ g s) :
    discountedSum P β f s ≤ discountedSum P β g s :=
  discountedSum_mono h₀ h₁ h s

example [MeasurableSpace S] [MeasurableSingletonClass S] (n : ℕ) :
    ∫ x, f (chainState s n x) ∂chainLaw P s = (nextMean P)^[n] f s :=
  integral_chainState P s n f

-- Expected discounted visits, computed along paths, count every date once.
example [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β < 1) :
    ∑ y, ∫ x, ∑' n : ℕ, β ^ n * Pi.single (M := fun _ => ℝ) y 1 (chainState s n x) ∂chainLaw P s =
      1 / (1 - β) := by
  have h : |β| < 1 := by rwa [abs_of_nonneg h₀]
  simp_rw [integral_tsum_chainState P h]
  exact sum_occupancy h s

-- Replacing one step of a chain that never moves changes the discounted sum in proportion.
example {β c : ℝ} (hβ : |β| < 1) (h : ∀ s, |(P s).iConvexComb (discountedSum (.single ·) β f) -
    discountedSum (.single ·) β f s| ≤ c) :
    |discountedSum P β f s - discountedSum (.single ·) β f s| ≤ |β| * c / (1 - |β|) :=
  abs_discountedSum_sub_discountedSum_le hβ (fun y => by rw [iConvexComb_single]; exact h y) s

end DiscountedChains

section DiscountedComparison

open Convexity

variable {X : Type*} {δ M : ℝ} {f g : X → ℝ} (P : X → StdSimplex ℝ X)

example (hδ : δ < 1) (hm : ∀ x, f x ≤ g x + M)
    (h : ∀ K, (∀ x, f x ≤ g x + K) → ∀ x, f x ≤ g x + δ * K) : f ≤ g :=
  le_of_discounted_gap hδ ⟨M, hm⟩ h

example (hf : ∀ x, |f x| ≤ M) (n : ℕ) (x : X) : |(nextMean P)^[n] f x| ≤ M :=
  abs_iterate_nextMean_le P hf n x

example (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hf : ∀ x, |f x| ≤ M) (x : X) :
    |markovAverage P δ f x| ≤ M :=
  abs_markovAverage_le h₀ h₁ hf x

example (h₀ : 0 ≤ δ) (h₁ : δ < 1) (hf : ∀ x, |f x| ≤ M) (x : X) :
    markovAverage P δ f x = (1 - δ) * f x + δ * (P x).iConvexComb (markovAverage P δ f) :=
  markovAverage_eq h₀ h₁ hf x

end DiscountedComparison

section DiscountedExpectations

open Convexity

variable {X W : Type*} {δ M : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)

include h₀ h₁

example (p : StdSimplex ℝ X) (f : ℕ → X → ℝ) (hf : ∀ t x, |f t x| ≤ M) :
    discountedAverage δ (fun t => p.iConvexComb (f t)) =
      p.iConvexComb (fun x => discountedAverage δ fun t => f t x) :=
  discountedAverage_iConvexComb p f h₀ h₁ hf

-- A bounded value exists even on an infinite state space with no topology.
example (p : W → StdSimplex ℝ X) (step : W → X → W) (r : W → X → ℝ)
    (hr : ∀ w x, |r w x| ≤ M) :
    ∃ V : W → ℝ, ∀ w, V w = (p w).iConvexComb fun x => (1 - δ) * r w x + δ * V (step w x) := by
  obtain ⟨V, _, hV⟩ := exists_discounted_value p step r h₀ h₁ hr
  exact ⟨V, hV⟩

end DiscountedExpectations

section DiscountedOptima

open Convexity

-- The policy can select a different optimal action for each observed label.
example {W : Type*} (r : W → Bool → Bool → ℝ) (hr : ∀ w b x, |r w b x| ≤ 1) :
    ∃ f : W → Bool → Bool, ∀ w b x, r w b x ≤ r w b (f w b) := by
  obtain ⟨_, f, _, _, h⟩ := exists_discounted_maximum
    (fun _ => (.barycenter : StdSimplex ℝ Bool)) (fun _ _ _ => .single ()) r
    (fun w _ _ => w) le_rfl zero_le_one zero_le_one hr
  exact ⟨f, by simpa using h⟩

end DiscountedOptima

section DiscountedStreams

variable {δ M : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ < 1)

include h₀ h₁

example (c : ℝ) : discountedAverage δ (fun _ => c) = c :=
  discountedAverage_const h₀ h₁ c

example {r s : ℕ → ℝ} (hr : ∀ t, |r t| ≤ M) (hs : ∀ t, |s t| ≤ M)
    {T : ℕ} (h : ∀ t < T, r t = s t) :
    |discountedAverage δ r - discountedAverage δ s| ≤ δ ^ T * (2 * M) :=
  abs_discountedAverage_sub_le h₀ h₁ hr hs h

-- A bound along the realized path suffices, even if it varies by date.
example {r w : ℕ → ℝ} {B : ℝ} (hr : ∀ t, |r t| ≤ M) (hw : ∀ t, |w t| ≤ B)
    (h : ∀ t, (1 - δ) * r t + δ * w (t + 1) ≤ w t) :
    discountedAverage δ r ≤ w 0 :=
  discounted_tsum_le h₀ h₁ (hasSum_discountedAverage h₀ h₁ hr) hw h

-- Bounded continuation promises satisfying equality give the exact sum.
example {r w : ℕ → ℝ} (hr : ∀ t, |r t| ≤ M) (hw : ∀ t, |w t| ≤ M)
    (h : ∀ t, (1 - δ) * r t + δ * w (t + 1) = w t) :
    discountedAverage δ r = w 0 :=
  discountedAverage_eq_of_rec h₀ h₁ hr hw h

omit h₀ h₁ in
open Filter Topology in
example {u w C : ℝ} {L : ℕ} (hL : M - w + C < L * (w - u)) :
    ∀ᶠ d in 𝓝[<] (1 : ℝ),
      (1 - d) * M + d * ((1 - d ^ L) * u + d ^ L * w) ≤ w - (1 - d) * C :=
  eventually_discounted_block_le hL

end DiscountedStreams

section DiscountedTrajectories

open MeasureTheory

-- Rewards of at most one are worth at most `1 / (1 - β)`, however they depend on the past.
example {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (p : (n : ℕ) → (Fin n → X) → Convexity.StdSimplex ℝ X) {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β < 1)
    {r : (n : ℕ) → (Fin n → X) → X → ℝ} (hr : ∀ n u x, |r n u x| ≤ 1) :
    ∫ x, ∑' n : ℕ, β ^ n * r n (Trajectory.past n x) (x n) ∂Trajectory.law p ≤ 1 / (1 - β) := by
  refine Trajectory.integral_tsum_le p (W := fun _ _ => 1 / (1 - β)) h₀ h₁ hr
    (fun _ _ => le_rfl) fun n u => ?_
  have hβ : 1 - β ≠ 0 := (sub_pos.mpr h₁).ne'
  have h := iConvexComb_le_add (p n u) (f := fun x => r n u x + β * (1 / (1 - β)))
    (g := fun _ => 1 / (1 - β)) (c := 0) fun x _ => by
      have := (abs_le.mp (hr n u x)).2
      have he : 1 + β * (1 / (1 - β)) = 1 / (1 - β) := by field_simp; ring
      linarith
  rwa [Convexity.iConvexComb_const, add_zero] at h

-- A constant normalized reward of one pays one for every history-dependent law.
example {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (p : (n : ℕ) → (Fin n → X) → Convexity.StdSimplex ℝ X) {β : ℝ} (h₀ : 0 ≤ β) (h₁ : β < 1) :
    ∫ _ : ℕ → X, ∑' n : ℕ, β ^ n * (1 - β) ∂Trajectory.law p = 1 := by
  refine Trajectory.integral_tsum_eq p (W := fun _ _ => 1) (r := fun _ _ _ => 1 - β)
    h₀ h₁ (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) fun n u => ?_
  simp

-- Discrete trajectory expectations need no ambient measurable-space instance.
example {X : Type*} [Finite X] (p : (n : ℕ) → (Fin n → X) → Convexity.StdSimplex ℝ X)
    {d : ℝ} (h₀ : 0 ≤ d) (h₁ : d < 1) :
    Trajectory.expectedSum d p (fun _ _ _ => 1 - d) = 1 := by
  refine Trajectory.expectedSum_eq p (W := fun _ _ => 1) h₀ h₁
    (fun _ _ _ => le_rfl) (fun _ _ => le_rfl) fun _ _ => ?_
  simp

end DiscountedTrajectories

section EmpiricalLaw

open Convexity

-- The empirical law of three draws gives a repeated value weight two thirds.
example : (empiricalLaw ![true, false, true]).weights true = 2 / 3 := by
  rw [← iConvexComb_weights_single, iConvexComb_empiricalLaw, Fin.sum_univ_three]
  norm_num [Finsupp.single_apply]

-- The distance is the `ℓ¹` norm. For laws at different points it is two, not one.
example : l1Dist (.single true : StdSimplex ℝ Bool) (.single false) = 2 := by
  norm_num [l1Dist, Finsupp.single_apply]

-- A hundred independent coins with the same bias are on average within one tenth of it.
example (q : StdSimplex ℝ Bool) : ((independentProduct fun _ : Fin 100 => q).iConvexComb fun x =>
    l1Dist (empiricalLaw x) q) ≤ 1 / 10 := by
  refine (iConvexComb_l1Dist_empiricalLaw_le (fun _ : Fin 100 => q) (fun _ => id) (m := q)
    fun _ => StdSimplex.map_id q).trans ?_
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

end EmpiricalLaw

section Entropy

open Convexity

-- A law without randomness has no entropy.
example {A : Type*} (a : A) : entropy (.single a : StdSimplex ℝ A) = 0 := by
  simp [entropy]

-- The entropy of a coin.
example (p : StdSimplex ℝ Bool) :
    entropy p = Real.negMulLog (p.weights true) + Real.negMulLog (p.weights false) := by
  rw [entropy_eq_univ_sum, Fintype.sum_bool]

end Entropy

section FinsetInversion

-- A function on finite sets is zero if its sums over the subsets of every finite set are zero.
example {α : Type*} {f : Finset α → ℤ} (h : ∀ s : Finset α, ∑ t ∈ s.powerset, f t = 0) : f = 0 :=
  eq_of_sum_powerset_eq fun s => by simpa using h s

example {α : Type*} (s : Finset α) :
    ∑ t ∈ s.powerset, ∑ r ∈ t.powerset, (-1 : ℤ) ^ (t.card - r.card) • (r.card : ℤ) = s.card :=
  sum_powerset_sum_powerset_neg_one_pow (fun r => (r.card : ℤ)) s

end FinsetInversion

section FirstOrder

-- Even at the corner of the nonnegative orthant, coordinate tests suffice.
example {ι : Type*} [Finite ι] [DecidableEq ι] {f : (ι → ℝ) → ℝ}
    (hc : ConvexOn ℝ {x | ∀ i, 0 ≤ x i} f) (hd : DifferentiableAt ℝ f 0)
    (hm : ∀ i, ∀ t : ℝ, 0 ≤ t → f 0 ≤ f (Function.update 0 i t))
    (y : ι → ℝ) (hy : ∀ i, 0 ≤ y i) : f 0 ≤ f y :=
  isMinOn_iff.mp (isMinOn_of_coordinatewise (S := fun _ => Set.Ici (0 : ℝ))
    hc (fun _ => show (0 : ℝ) ≤ 0 from le_rfl) hd.differentiableWithinAt hm) y hy

end FirstOrder

section FixedPoints

-- Brouwer's theorem on an interval.
example {f : ℝ → ℝ} (hf : Continuous f) (hm : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = x :=
  exists_fixedPoint_of_isCompact_convex ⟨0, by simp⟩ isCompact_Icc (convex_Icc 0 1)
    hf.continuousOn hm

-- Ky Fan's inequality for a function that is always quasiconcave in `y`, but not always concave.
example : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, (1 - 2 * x) * (y ^ 3 - x ^ 3) ≤ 0 := by
  refine exists_forall_nonpos_of_quasiconcaveOn (ψ := fun x y => (1 - 2 * x) * (y ^ 3 - x ^ 3))
    ⟨0, by simp⟩ isCompact_Icc (fun y _ => by fun_prop) (fun x _ => ?_) (fun x _ => by simp)
  have hm : Monotone fun y : ℝ => y ^ 3 - x ^ 3 :=
    fun a b h => sub_le_sub_right ((Odd.strictMono_pow (by decide)).monotone h) _
  rcases le_total 0 (1 - 2 * x) with h | h
  · exact (hm.const_mul h).monotoneOn _ |>.quasiconcaveOn (convex_Icc 0 1)
  · exact (hm.const_mul_of_nonpos h).antitoneOn _ |>.quasiconcaveOn (convex_Icc 0 1)

-- The field `x ↦ -x` is not monotone, but its variational inequality on an interval has a solution.
example : ∃ x : Set.Icc (-1 : ℝ) 1, SolvesVI (Set.Icc (-1) 1) (fun x => -x) x :=
  exists_solvesVI_of_isCompact ⟨0, by simp⟩ isCompact_Icc (convex_Icc _ _)
    continuous_neg.continuousOn

-- A set-valued map with a jump: it is `{1}` left of `1 / 2`, `{0}` on the right, and `[0, 1]` there.
example : ∃ x ∈ Set.Icc (0 : ℝ) 1,
    x ∈ {y ∈ Set.Icc (0 : ℝ) 1 | ∀ z ∈ Set.Icc (0 : ℝ) 1, (1 - 2 * x) * z ≤ (1 - 2 * x) * y} := by
  refine exists_mem_of_isClosed_graph ⟨0, by simp⟩ isCompact_Icc (convex_Icc 0 1)
    (Φ := fun x => {y ∈ Set.Icc (0 : ℝ) 1 | ∀ z ∈ Set.Icc (0 : ℝ) 1, (1 - 2 * x) * z ≤ (1 - 2 * x) * y})
    (fun _ _ _ h => h.1) (fun x _ => ?_) (fun x _ => ?_) ?_
  · exact isCompact_Icc.exists_isMaxOn ⟨0, by simp⟩ (f := fun y => (1 - 2 * x) * y) (by fun_prop)
  · intro y hy z hz a b ha hb hab
    refine ⟨convex_Icc _ _ hy.1 hz.1 ha hb hab, fun w hw => ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left (hy.2 w hw) ha
    have h₂ := mul_le_mul_of_nonneg_left (hz.2 w hw) hb
    calc (1 - 2 * x) * w = a * ((1 - 2 * x) * w) + b * ((1 - 2 * x) * w) := by
          rw [← add_mul, hab, one_mul]
      _ ≤ _ := (add_le_add h₁ h₂).trans_eq (by simp only [smul_eq_mul]; ring)
  · have h (z : ℝ) : IsClosed {p : ℝ × ℝ | (1 - 2 * p.1) * z ≤ (1 - 2 * p.1) * p.2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    convert ((isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage continuous_fst).inter
      (((isClosed_Icc (a := (0 : ℝ)) (b := 1)).preimage continuous_snd).inter
        (isClosed_biInter fun z (_ : z ∈ Set.Icc (0 : ℝ) 1) => h z)) using 1
    ext p
    simp

-- An update of beliefs on an interval has a belief that it does not change.
example {T : MeasureTheory.ProbabilityMeasure (Set.Icc (0 : ℝ) 1) →
    MeasureTheory.ProbabilityMeasure (Set.Icc (0 : ℝ) 1)} (hT : Continuous T) : ∃ μ, T μ = μ :=
  exists_fixedPoint_probabilityMeasure hT

-- The cosine has a fixed point between zero and one.
example : ∃ x ∈ Set.Icc (0 : ℝ) 1, Real.cos x = x := by
  refine exists_fixedPoint_of_isCompact_of_locallyConvexSpace ⟨0, by simp⟩ isCompact_Icc
    (convex_Icc 0 1) Real.continuous_cos.continuousOn fun x hx => ⟨?_, Real.cos_le_one x⟩
  exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos, hx.1])
    (by linarith [Real.one_le_pi_div_two, hx.2])

-- For each continuous function, some probability measure has the largest mean.
example (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ∃ μ : MeasureTheory.ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
      ∀ ν : MeasureTheory.ProbabilityMeasure (Set.Icc (0 : ℝ) 1),
        ∫ x, f x ∂(ν : MeasureTheory.Measure _) ≤ ∫ x, f x ∂(μ : MeasureTheory.Measure _) := by
  obtain ⟨μ, h⟩ := exists_forall_integral_le (ι := Unit) (A := fun _ => Set.Icc (0 : ℝ) 1)
    (F := fun _ _ => f) fun _ => continuous_const
  exact ⟨μ (), h ()⟩

end FixedPoints

section FrankWolfe

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {f : E → ℝ}
  {x s : ℕ → E}

-- A concave function with a Lipschitz derivative on a bounded convex set. The set may
-- have empty interior, so the derivative is taken within it.
example {D : E → E →L[ℝ] ℝ} {L : ℝ≥0} {R : ℝ} (hf : ConcaveOn ℝ K f)
    (hd : ∀ x ∈ K, HasFDerivWithinAt f (D x) K x) (hL : LipschitzOnWith L D K)
    (hR : ∀ x ∈ K, ∀ y ∈ K, ‖y - x‖ ≤ R)
    (h : IsFrankWolfe K (fun x => (D x : E →ₗ[ℝ] ℝ)) (fun k => 2 / (k + 2)) x s) {y : E}
    (hy : y ∈ K) : f y - f (x 98) ≤ L * R ^ 2 / 50 ∧ D (x 98) (y - x 98) ≤ L * R ^ 2 / 5 := by
  have hC := hasCurvatureBound_of_lipschitzOnWith hf.1 hd hL hR
  have hD : ∀ x ∈ K, ∀ y ∈ K, f y - f x ≤ (D x : E →ₗ[ℝ] ℝ) (y - x) :=
    fun x hx _ hy => sub_le_fderiv_of_concaveOn hf hx (hd x hx) hy
  have h1 := h.sub_le hf.1 hC hD (fun _ => rfl) (n := 98) (by norm_num) hy
  have h2 := h.gain_le_of_last hf.1 hC hD (fun _ => rfl) (n := 98) (by norm_num) hy
  have hs : √((98 : ℕ) + 2 : ℝ) = 10 :=
    (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hs] at h2
  refine ⟨h1.trans_eq ?_, h2.trans_eq ?_⟩
  · push_cast
    ring
  · ring

-- A linear objective has no curvature, so the gap is zero from the second step on.
example (hK : Convex ℝ K) (l : E →ₗ[ℝ] ℝ)
    (h : IsFrankWolfe K (fun _ => l) (fun k => 2 / (k + 2)) x s) {y : E} (hy : y ∈ K) :
    l (y - x 2) ≤ 0 := by
  have hC : HasCurvatureBound K l (fun _ => l) 0 := by
    intro x _ y _ γ _
    simp
  simpa using h.gain_le_of_last hK hC (fun x _ y _ => (map_sub l y x).ge) (fun _ => rfl)
    le_rfl hy

end FrankWolfe

section Gibbs

open Convexity

-- For equal values, the Gibbs distribution is uniform.
example {A : Type*} [Fintype A] [Nonempty A] (η c : ℝ) (a b : A) :
    (gibbs η fun _ : A => c).weights a = (gibbs η fun _ : A => c).weights b := by
  simp

-- A better outcome gets a larger weight.
example {A : Type*} [Fintype A] [Nonempty A] {η : ℝ} (hη : 0 < η) {u : A → ℝ} {a b : A}
    (h : u a < u b) : (gibbs η u).weights a < (gibbs η u).weights b := by
  have := partitionFunction_pos η u
  rw [gibbs_weights, gibbs_weights]
  gcongr

-- A single outcome cannot beat the Gibbs distribution, which also collects entropy.
example {A : Type*} [Fintype A] [Nonempty A] (u : A → ℝ) (a : A) :
    u a ≤ (gibbs 1 u).iConvexComb u + entropy (gibbs 1 u) := by
  have h := iConvexComb_add_entropy_le one_pos u (.single a)
  have h₀ := entropy_nonneg (.single a : StdSimplex ℝ A)
  rw [iConvexComb_single, one_mul, one_mul] at h
  linarith

-- Only the uniform distribution attains the largest entropy.
example {A : Type*} [Fintype A] [Nonempty A] {p : StdSimplex ℝ A}
    (h : Real.log (Fintype.card A) ≤ entropy p) : p = .barycenter := by
  have h₀ (q : StdSimplex ℝ A) (hq : Real.log (Fintype.card A) ≤ entropy q) :
      q = gibbs 1 fun _ => 0 := by
    refine eq_gibbs_of_le one_pos ?_
    rw [iConvexComb_const, iConvexComb_const]
    linarith [entropy_le_log_card (gibbs 1 fun _ : A => 0)]
  rw [h₀ p h, h₀ .barycenter entropy_barycenter.ge]

end Gibbs

section GlobalSolutions

-- A Lipschitz function with values in `[-1, 1]` has an integral curve for all nonnegative times.
example {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (h : ∀ y, |f y| ≤ 1) :
    ∃ y : ℝ → ℝ, y 0 = 2 ∧ ∀ t, 0 ≤ t → HasDerivWithinAt y (f (y t)) (Set.Ici 0) t :=
  exists_forall_hasDerivWithinAt_Ici (L := 1) hf h 2

end GlobalSolutions

section Graph

open GraphFlow

variable {V : Type*} (G : SimpleGraph V)

example : curl G ∘ₗ grad G = 0 := curl_comp_grad G

variable [Fintype V]

example (X : EdgeFlow G) (p : V) : (grad G).adjoint X p = ∑ q, X q p :=
  adjoint_grad_apply G X p

example (T : TriangleFlow G) (p q : V) : (curl G).adjoint T p q = ∑ r, T p q r :=
  adjoint_curl_apply G T p q

example : (laplacian₁ G).ker = (curl G).ker ⊓ (grad G).adjoint.ker :=
  ker_laplacian₁ G

example (X : EdgeFlow G) :
    ∃! c : (grad G).range × (laplacian₁ G).ker × (curl G).adjoint.range,
      (c.1 : EdgeFlow G) + c.2.1 + c.2.2 = X :=
  (GraphFlow.helmholtz G).existsUnique X

end Graph

section KKT

-- The smallest nonnegative number has the multiplier one.
example : ∃ l : Unit → ℝ, 0 ≤ l ∧ (∀ i, l i * (-(0 : ℝ)) = 0) ∧
    ContinuousLinearMap.id ℝ ℝ + ∑ i, l i • (-ContinuousLinearMap.id ℝ ℝ) = 0 :=
  exists_multipliers_of_isLocalMinOn (f := id) (g := fun _ y => -y)
    (IsMinOn.isLocalMinOn (isMinOn_iff.mpr fun y hy => by simpa using hy ())) (by simp)
    (hasFDerivAt_id 0) (fun _ => (hasFDerivAt_id 0).neg) ⟨1, by simp⟩

-- The constraint `x ^ 2 ≤ 0` leaves only `0`. Its derivative there is zero, so no multiplier exists
-- and the regularity condition cannot be dropped.
example : IsMinOn id {x : ℝ | x ^ 2 ≤ 0} 0 ∧ HasDerivAt (fun x : ℝ => x ^ 2) 0 0 ∧
    ¬ ∃ l : ℝ, 1 + l * 0 = (0 : ℝ) := by
  refine ⟨isMinOn_iff.mpr fun x hx => ?_, by simpa using hasDerivAt_pow 2 (0 : ℝ), by simp⟩
  have : x = 0 := by simpa using le_antisymm hx (sq_nonneg x)
  simp [this]

end KKT

section LinearPrograms

open Matrix

-- The dual point `1 / 2` certifies over the rational numbers that the cheapest cover costs one.
example {x : Fin 2 → ℚ} (hx : 0 ≤ x) (h : ![2] ≤ !![1, 2] *ᵥ x) : 1 ≤ ![1, 1] ⬝ᵥ x := by
  have := dotProduct_le_dotProduct_of_feasible (y := ![1 / 2]) (c := ![1, 1]) hx h
    (by simp [Pi.le_def]) (by simp [Pi.le_def, Fin.forall_fin_two]; norm_num)
  simpa [dotProduct] using this

-- If no nonnegative combination of the rows is `b`, then some point separates `b` from them.
example {a : Fin 3 → (Fin 2 → ℚ) →ₗ[ℚ] ℚ} {b : (Fin 2 → ℚ) →ₗ[ℚ] ℚ}
    (h : ¬ ∃ l : Fin 3 → ℚ, (∀ i, 0 ≤ l i) ∧ b = ∑ i, l i • a i) :
    ∃ x, (∀ i, 0 ≤ a i x) ∧ b x < 0 := by
  simpa using mt forall_nonneg_iff_exists_eq_sum_smul.mp h

end LinearPrograms

section MarkovLimits

open Convexity Filter Topology

variable {S : Type*} [Finite S] (P : S → StdSimplex ℝ S) (f : S → ℝ)

example : ∃ g h : S → ℝ, nextMean P g = g ∧ f = h - nextMean P h + g :=
  exists_harmonic_decomposition P f

example {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 1)) (h : ∀ n, d n ∈ Set.Ico (0 : ℝ) 1) :
    ∃ g : S → ℝ, ∀ s, Tendsto (fun n => markovAverage P (d n) f s) atTop (𝓝 (g s)) :=
  exists_tendsto_markovAverage P hd h f

end MarkovLimits

section MirrorMaps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

-- The minimizer can lie on the boundary of a set with empty interior.
example {f : E → ℝ} {x y : E} (hf : StrongConvexOn K 2 f) (hx : x ∈ K) (hmin : IsMinOn f K x)
    (hy : y ∈ K) (h : f y = f x) : y = x := by
  have := add_sq_norm_sub_le_of_isMinOn hf hx hmin hy
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y - x)]))

-- Euclidean projection is a mirror map, so the general Lipschitz bound applies.
example (hne : K.Nonempty) (hc : IsComplete K) (hv : Convex ℝ K) (y z : E) :
    ‖(metricProjection hne hc hv z : E) - metricProjection hne hc hv y‖ ≤ ‖z - y‖ := by
  simpa using (isMirrorMap_metricProjection hne hc hv).norm_sub_le
    (strongConvexOn_half_sq_norm hv) one_pos y z

-- Continuous regularizers on compact sets have mirror maps without further structure.
example (hne : K.Nonempty) (hK : IsCompact K) (a : E) :
    ∃ Q, IsMirrorMap K (fun x => ‖x - a‖) Q :=
  exists_isMirrorMap hne hK
    ((show Continuous fun x : E => ‖x - a‖ by fun_prop).lowerSemicontinuous.lowerSemicontinuousOn K)

-- Strong convexity of negative entropy makes softmax nonexpansive for the Euclidean norm.
example {A : Type*} [Fintype A] [Nonempty A] (y z : EuclideanSpace ℝ A) :
    ‖softmax z - softmax y‖ ≤ ‖z - y‖ := by
  simpa using isMirrorMap_softmax.norm_sub_le strongConvexOn_negEntropy one_pos y z

end MirrorMaps

section Mixture

open Convexity

-- Halfway between two points, each point has weight one half.
example :
    (mix (.single true) (.single false : StdSimplex ℝ Bool) (1 / 2)).weights true = 1 / 2 := by
  rw [weights_mix _ _ (by norm_num)]
  norm_num [Finsupp.single_apply]

-- A linear function of the law is concave.
example {ι : Type*} (f : ι → ℝ) : IsConcaveOnSimplex fun p : StdSimplex ℝ ι => p.iConvexComb f :=
  fun p q _ hs => (iConvexComb_mix p q hs f).ge

end Mixture

section MixturePaths

open Convexity

-- Halfway along the path from its midpoint, three quarters of the path are done.
example (p q : StdSimplex ℝ Bool) : mix (mix p q (1 / 2)) q (1 / 2) = mix p q (3 / 4) := by
  have h := mix_mix p q (s := 1 / 2) (u := 3 / 4) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end MixturePaths

section MonotoneVI

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E} {F : E → E}

-- The zero field is monotone, and every feasible point solves its inequality.
example (x : K) : SolvesVI K (fun _ => 0) x := fun _ _ => by rw [inner_zero_left]

-- Monotonicity makes the solution set convex: Minty's inequalities are linear in `x`.
example (hv : Convex ℝ K) (hF : ContinuousOn F K) (hmono : StronglyMonotoneOn K F 0)
    {x y : K} (hx : SolvesVI K F x) (hy : SolvesVI K F y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    SolvesVI K F ⟨a • x.val + b • y.val, hv x.property y.property ha hb hab⟩ := by
  rw [solvesVI_iff_forall_inner hv hF hmono] at hx hy ⊢
  intro z hz
  have h : z - (a • x.val + b • y.val) = a • (z - x.val) + b • (z - y.val) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonneg (mul_nonneg ha (hx z hz)) (mul_nonneg hb (hy z hz))

-- A strongly monotone continuous field needs no Lipschitz bound on a compact set.
example (hne : K.Nonempty) (hc : IsCompact K) (hv : Convex ℝ K) (hF : ContinuousOn F K) {m : ℝ}
    (hm : 0 < m) (hmono : StronglyMonotoneOn K F m) : ∃! x : K, SolvesVI K F x := by
  obtain ⟨x, hx⟩ := exists_solvesVI_of_monotone hne hc hv hF fun x hx y hy =>
    (mul_le_mul_of_nonneg_right hm.le (sq_nonneg _)).trans (hmono x hx y hy)
  exact ⟨x, hx, fun _ hy => hy.unique hx (hmono.strict hm)⟩

end MonotoneVI

section MoorePenrose

variable {E F H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  (L : E →ₗ[ℝ] F)

example : IsPenrose L (pinv L) := isPenrose_pinv L
example (x y : F) (hy : y ∈ L.range) (h : ∀ z ∈ L.range, ‖x - y‖ ≤ ‖x - z‖) :
    y = L.range.starProjection x :=
  (nearest_iff_eq_starProjection L.range x y).mp ⟨hy, h⟩

example {P : F →ₗ[ℝ] E} (h : IsPenrose L P) : pinv L = P := pinv_eq_of_isPenrose h
example : L ∘ₗ pinv L = L.range.starProjection.toLinearMap := comp_pinv L
example : pinv L ∘ₗ L = L.kerᗮ.starProjection.toLinearMap := pinv_comp L
example (c : ℝ) : pinv (c • L) = c⁻¹ • pinv L := pinv_smul c L
example : pinv (L.adjoint ∘ₗ L) ∘ₗ L.adjoint = pinv L :=
  pinv_adjoint_comp_self_comp_adjoint L
example (M : H →ₗ[ℝ] F) (h : L.range ⟂ M.range) : pinv L ∘ₗ M = 0 :=
  pinv_comp_eq_zero_of_isOrtho_range h

example (M : F →ₗ[ℝ] H) (h : M ∘ₗ L = 0) :
    IsOrthogonalDecomposition L.range (hodgeLaplacian L M).ker M.adjoint.range :=
  helmholtz h

end MoorePenrose

section MultiAffine

open Function

-- For the product of two numbers in the unit interval, a joint move from `0` to `δ` has no
-- first-order effect, because neither single move to `1` changes the product.
example (δ : unitInterval) :
    let U : (Fin 2 → unitInterval) → ℝ := fun x => x 0 * x 1
    |U (fun _ => δ) - U 0| ≤ 2 * 1 * δ * 2 ∧ |U (fun _ => δ) - U 0| ≤ 4 * 1 * δ ^ 2 * 2 ^ 2 := by
  intro U
  have hB (x) : |U x| ≤ 1 := (abs_of_nonneg (x 0 * x 1).2.1).trans_le (x 0 * x 1).2.2
  have hU (x : Fin 2 → unitInterval) (i) :
      U (update x i δ) = (1 - δ) * U (update x i 0) + δ * U (update x i 1) := by
    fin_cases i <;> simp [U, mul_comm]
  have h₁ := abs_piecewise_sub_le (μ := 0) (μ' := fun _ => δ) (ν := 1) δ.2.1 hB hU .univ
    fun _ _ => rfl
  have h₂ := abs_piecewise_sub_sum_le (μ := 0) (μ' := fun _ => δ) (ν := 1) δ.2.1 hB hU .univ
  exact ⟨by simpa using h₁, by simpa [U] using h₂⟩

end MultiAffine

section PartialUniqueness

open scoped RealInnerProductSpace

-- If the field is strict in the first coordinate only, all solutions share this coordinate.
example {K : Set (EuclideanSpace ℝ (Fin 2))}
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ x ∈ K, ∀ y ∈ K, x 0 ≠ y 0 → 0 < ⟪F x - F y, x - y⟫) {x y : K} (hx : SolvesVI K F x)
    (hy : SolvesVI K F y) : x.val 0 = y.val 0 :=
  hx.map_eq (g := fun z => z 0) hy h

end PartialUniqueness

section PiL2

open scoped RealInnerProductSpace

example {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {s : ∀ i, Set (E i)} {x v : PiLp 2 E} (hx : ∀ i, x i ∈ s i)
    (h : ∀ y : PiLp 2 E, (∀ i, y i ∈ s i) → 0 ≤ ⟪v, y - x⟫) (i : ι) {a : E i} (ha : a ∈ s i) :
    0 ≤ ⟪v i, a - x i⟫ :=
  (inner_sub_nonneg_on_pi_iff hx v).mp h i a ha

end PiL2

section PrefixLaws

open Convexity MeasureTheory Trajectory

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
  (p : (n : ℕ) → (Fin n → X) → StdSimplex ℝ X)

example : IsProbabilityMeasure (law p) := inferInstance

example (n : ℕ) (u : Fin n → X) (y : X) :
    (law p).real {x | past n x = u ∧ x n = y} =
      (law p).real {x | past n x = u} * (p n u).weights y :=
  cylinder_step p n u y

-- Vector observations can depend on the entire prefix and the newest coordinate.
attribute [local instance] ConvexSpace.ofModule in
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (n : ℕ) (f : (Fin n → X) → X → E) :
    ∫ x, f (past n x) (x n) ∂law p =
      ∫ x, (p n (past n x)).iConvexComb (f (past n x)) ∂law p :=
  integral_step p n f

-- Equality of conditional distributions at every prefix suffices for equality of laws.
example (q : (n : ℕ) → (Fin n → X) → StdSimplex ℝ X) (h : ∀ n a, p n a = q n a) :
    law q = law p := by
  apply law_unique
  intro n f
  simp_rw [h]
  exact integral_step q n f

end PrefixLaws

section ProductLaws

open Convexity

-- With one factor replaced by a point mass, only the other coordinates stay random.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} (p : ∀ i, StdSimplex ℝ (X i))
    (i : ι) (a : X i) (f : (∀ j, X j) → ℝ) :
    (independentProduct (Function.update p i (.single a))).iConvexComb f =
      (independentProduct p).iConvexComb fun x => f (Function.update x i a) := by
  rw [iConvexComb_independentProduct_update, iConvexComb_single]

-- If only one factor changes, only its distance counts.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (p : ∀ i, StdSimplex ℝ (X i)) (i : ι) (q : StdSimplex ℝ (X i)) :
    l1Dist (independentProduct (Function.update p i q)) (independentProduct p) ≤
      l1Dist q (p i) := by
  refine (l1Dist_independentProduct_le _ _).trans_eq ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), Function.update_self]
  intro j _ hj
  simp [l1Dist, Function.update_of_ne hj]

end ProductLaws

section QuadraticAndSchur

open Matrix

example {m p : Type*} [Fintype m] [Fintype p] [DecidableEq m] [DecidableEq p]
    {R : Matrix m m ℝ} {S : Matrix p p ℝ} (hR : R.PosDef) (hS : S.PosDef) (M : Matrix m p ℝ) :
    (S + Mᵀ * R⁻¹ * M).PosDef ∧ IsUnit (fromBlocks R M Mᵀ (-S)) :=
  ⟨posDef_schurComplement_right hR hS M, isUnit_fromBlocks_neg hR hS M⟩

example {n : Type*} [Fintype n] {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : n → ℝ, x ⬝ᵥ A *ᵥ x = x ⬝ᵥ B *ᵥ x) : A = B :=
  isSymm_ext_dotProduct_mulVec hA hB h

example {m : Type*} [Fintype m] [DecidableEq m] {H : Matrix m m ℝ} (hH : H.PosDef)
    (b u : m → ℝ) (c : ℝ) :
    c - b ⬝ᵥ H⁻¹ *ᵥ b ≤ u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c :=
  min_le_quadratic_of_posDef hH b c u

example {m : Type*} [Fintype m] {H : Matrix m m ℝ} (hH : H.PosDef) (b : m → ℝ) (c : ℝ) :
    ∃! uStar : m → ℝ, ∀ u,
      uStar ⬝ᵥ H *ᵥ uStar + 2 * (b ⬝ᵥ uStar) + c ≤ u ⬝ᵥ H *ᵥ u + 2 * (b ⬝ᵥ u) + c :=
  existsUnique_isGlobalMin_quadratic hH b c

-- No individual sign conditions on the two weights are needed.
example {m n : Type*} [Fintype m] [Fintype n] {B : Matrix n m ℝ}
    {P : Matrix n n ℝ} {R : Matrix m m ℝ} (hP : P.IsSymm)
    (hH : (R + Bᵀ * P * B).PosSemidef) (y : n → ℝ) (u : m → ℝ)
    (hu : (R + Bᵀ * P * B) *ᵥ u + (Bᵀ * P) *ᵥ y = 0) (v : m → ℝ) :
    u ⬝ᵥ R *ᵥ u + (y + B *ᵥ u) ⬝ᵥ P *ᵥ (y + B *ᵥ u) ≤
      v ⬝ᵥ R *ᵥ v + (y + B *ᵥ v) ⬝ᵥ P *ᵥ (y + B *ᵥ v) := by
  simpa only [zero_add] using (isGlobalMin_affine_quadratic_iff hP hH 0 y u).mpr hu v

example {m : Type*} [Fintype m] [DecidableEq m] {S : Matrix m m ℝ} (hS : S.PosDef)
    (s wStar : m → ℝ) (c : ℝ) :
    (∀ w, -(w ⬝ᵥ S *ᵥ w) + 2 * (s ⬝ᵥ w) + c ≤
        -(wStar ⬝ᵥ S *ᵥ wStar) + 2 * (s ⬝ᵥ wStar) + c) ↔
      wStar = S⁻¹ *ᵥ s :=
  isGlobalMax_neg_quadratic_iff_eq_inv_mulVec hS

example {m : Type*} [Fintype m] {S : Matrix m m ℝ} {v : m → ℝ}
    (hv : v ⬝ᵥ S *ᵥ v < 0) (s : m → ℝ) (c : ℝ) :
    ¬ BddAbove (Set.range fun w : m → ℝ => -(w ⬝ᵥ S *ᵥ w) + 2 * (s ⬝ᵥ w) + c) :=
  not_bddAbove_neg_quadratic_of_exists_neg hv s c

end QuadraticAndSchur

section RelativeEntropy

open Convexity

-- The relative entropy vanishes only if the distributions are equal.
example {ι : Type*} [Fintype ι] {p x : StdSimplex ℝ ι}
    (hx : ∀ i, 0 < p.weights i → 0 < x.weights i) (h : relEntropy p x = 0) (i : ι) :
    p.weights i = x.weights i := by
  have h₁ := sq_weights_sub_le_relEntropy hx i
  rw [h, mul_zero] at h₁
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h₁ (sq_nonneg _)))

end RelativeEntropy

section SignalInterpolation

open Convexity

-- Reading the input without noise permits arbitrary prescribed means.
example {Y : Type*} [Finite Y] :
    LinearIndependent ℝ (fun a y : Y => (StdSimplex.single (R := ℝ) a).weights y) :=
  (linearIndependent_weights_iff (P := fun a => StdSimplex.single a)).mpr
    fun u => ⟨u, fun a => iConvexComb_single a u⟩

-- A centered target for the first family can leave every mean of the second at zero.
example {A B Y : Type*} [Finite Y] {p : StdSimplex ℝ A} {q : StdSimplex ℝ B}
    {P : A → StdSimplex ℝ Y} {Q : B → StdSimplex ℝ Y} {b : B} (hb : b ∈ q.weights.support)
    (hl : LinearIndependent ℝ (Sum.elim (fun a y => (P a).weights y)
      (fun j : {j // j ≠ b} => fun y => (Q j).weights y)))
    (hm : ∀ f : Y → ℝ, (p.iConvexComb fun a => (P a).iConvexComb f) =
      q.iConvexComb fun j => (Q j).iConvexComb f)
    {u : A → ℝ} (hu : p.iConvexComb u = 0) :
    ∃ f : Y → ℝ, (∀ a, (P a).iConvexComb f = u a) ∧ ∀ j, (Q j).iConvexComb f = 0 :=
  exists_common_iConvexComb hb hl hm (v := fun _ => 0) (hu.trans (iConvexComb_const q 0).symm)

-- The exceptional index can lie in an infinite alphabet.
example (p : StdSimplex ℝ ℕ) {a : ℕ} (ha : a ∈ p.weights.support)
    {f : ℕ → ℝ} (he : p.iConvexComb f = 0) (ho : ∀ i, i ≠ a → f i = 0) : f a = 0 :=
  eq_of_iConvexComb_eq_of_eq_except (g := fun _ => 0) ha
    (he.trans (iConvexComb_const _ _).symm) ho

end SignalInterpolation

section SimplexProduct

open Convexity

-- Two players with the payoffs `u i a b` of `a` against `b` have mutual best replies.
example {A : Bool → Type*} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    (u : ∀ i, A i → A (!i) → ℝ) : ∃ p : ∀ i, StdSimplex ℝ (A i), ∀ i (q : StdSimplex ℝ (A i)),
      (q.iConvexComb fun a => (p !i).iConvexComb (u i a)) ≤
        (p i).iConvexComb fun a => (p !i).iConvexComb (u i a) := by
  let (i : Bool) := Fintype.ofFinite (A i)
  refine exists_forall_iConvexComb_le (F := fun p i a => (p !i).iConvexComb (u i a)) fun i a => ?_
  have h : Continuous fun p : ∀ i, StdSimplex ℝ (A i) => p !i := continuous_apply _
  simp only [iConvexComb_eq_univ_sum]
  exact continuous_finsetSum _ fun b _ =>
    ((StdSimplex.continuous_weights_apply ℝ b).comp h).mul continuous_const

end SimplexProduct

section SimplexProjection

open Convexity

-- Projecting the weights of a law gives the law back.
example {X : Type*} [Fintype X] [Nonempty X] (p : StdSimplex ℝ X) :
    simplexProjection (fun x => p.weights x) = p :=
  (simplexProjection_eq_iff _ p).mpr fun q => by simp

-- The point `(2, 0)` is outside the simplex. The nearest law is the first vertex.
example : simplexProjection ![(2 : ℝ), 0] = .single 0 :=
  (simplexProjection_eq_iff _ _).mpr fun q => by
    simp only [Fin.sum_univ_two, StdSimplex.weights_single, Finsupp.single_apply]
    norm_num

end SimplexProjection

section SimplexTopology

open Convexity Filter
open scoped Topology

-- If all weights converge, then the distributions converge.
example {ι : Type*} [Finite ι] {x : ℕ → StdSimplex ℝ ι} {p : StdSimplex ℝ ι}
    (h : ∀ i, Tendsto (fun n => (x n).weights i) atTop (𝓝 (p.weights i))) :
    Tendsto x atTop (𝓝 p) :=
  (nhds_basis_weights p).tendsto_right_iff.mpr fun _ hδ => eventually_all.mpr fun i =>
    (Metric.tendsto_nhds.mp (h i) _ hδ)

end SimplexTopology

section SimplexTracking

open Convexity

-- One schedule realizes all observables, with an explicit bound at every date.
example {ι : Type*} [Fintype ι] [DecidableEq ι] (p : StdSimplex ℝ ι) {δ : ℝ}
    (h₀ : 0 < δ) (h₁ : δ < 1) (hK : Fintype.card ι * (1 - δ) ≤ (1 : ℝ)) :
    ∃ (k : ℕ → ι) (R : ℕ → StdSimplex ℝ ι), SimplexTracking δ p k R ∧
      (∀ f : ι → ℝ, discountedAverage δ (fun t => f (k t)) = p.iConvexComb f) ∧
      ∀ t, l1Dist (R t) p ≤ 2 * Fintype.card ι * (Fintype.card ι - (1 : ℝ)) * (1 - δ) / δ ∧
        ∀ i, p.weights i - (R t).weights i ≤ Fintype.card ι * (1 - δ) / δ := by
  obtain ⟨k, R, h⟩ := exists_simplexTracking p h₀ hK
  refine ⟨k, R, h, fun f => ?_, fun t => ⟨h.l1Dist_le h₀ h₁.le t, h.deficit_le h₀ h₁.le t⟩⟩
  simpa only [zero_add, h.initial] using h.discountedAverage_eq h₀.le h₁ f 0

-- At the threshold the construction still gives a binary expansion.
example (p : StdSimplex ℝ Bool) : ∃ k : ℕ → Bool,
    discountedAverage (1 / 2) (fun t => if k t then 1 else 0) = p.weights true := by
  obtain ⟨k, R, h⟩ := exists_simplexTracking p (δ := 1 / 2) (by norm_num)
    (by norm_num [Fintype.card_bool])
  refine ⟨k, ?_⟩
  simpa only [zero_add, h.initial, iConvexComb_ite, mul_one] using
    h.discountedAverage_eq (by norm_num) (by norm_num) (fun i => if i = true then 1 else 0) 0

end SimplexTracking

section SmallSupport

-- A point of the plane is a combination of at most two of the given vectors.
example {n : ℕ} (x : Fin n → ℝ × ℝ) (hx : ∀ i, 0 < (x i).1) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ w' : Fin n → ℝ, ∑ i, w' i • x i = ∑ i, w i • x i ∧ {i | w' i ≠ 0}.ncard ≤ 2 := by
  obtain ⟨w', -, -, h, -, hcard⟩ :=
    exists_ncard_support_le x (LinearMap.fst ℝ ℝ ℝ) 0 hw fun i _ => hx i
  exact ⟨w', h, by simpa using hcard⟩

end SmallSupport

section StandardFunction

open Filter Topology
open scoped NNReal

-- Two coupled affine updates converge to the same point from any two starts.
example {A : Fin 2 → Fin 2 → ℝ≥0} {b x : Fin 2 → ℝ≥0} (hb : ∀ i, 0 < b i)
    (hx : Function.IsFixedPt (fun y i => ∑ j, A i j * y j + b i) x) (y : Fin 2 → ℝ≥0) :
    Tendsto (fun n => (fun y i => ∑ j, A i j * y j + b i)^[n] y) atTop (𝓝 x) :=
  (isStandard_affine A hb).tendsto_iterate hx y

-- Without the smallness condition a standard map can lack a fixed point.
example : ¬ ∃ x, Function.IsFixedPt (fun (y : Unit → ℝ≥0) (_ : Unit) => 2 * y () + 1) x := by
  rintro ⟨x, hx⟩
  have h : 2 * x () + 1 = x () := congrFun hx ()
  have h' : (2 * x () + 1 : ℝ) = x () := by exact_mod_cast h
  linarith [(x ()).coe_nonneg]

end StandardFunction

section StdSimplex

open Convexity MeasureTheory

example {R : Type*} [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R] (x : Fin 3 → Bool) :
    independentProduct (fun i => .single (x i)) = (.single x : StdSimplex R (Fin 3 → Bool)) :=
  independentProduct_single x

example {X : Type*} (p : StdSimplex ℝ X) (f g : X → ℝ) :
    (p.iConvexComb fun x => f x + g x) = p.iConvexComb f + p.iConvexComb g :=
  iConvexComb_add p f g

attribute [local instance] ConvexSpace.ofModule in
example {X E : Type*} [MeasurableSpace X] [Finite X] [MeasurableSingletonClass X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : StdSimplex ℝ X) (f : X → E) :
    ∫ x, f x ∂(toPMF p).toMeasure = p.iConvexComb f :=
  integral_toPMF p f

example {A : Type*} [Finite A] (p : StdSimplex ℝ A) {f : A → ℝ}
    (h : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) (t : ℝ) :
    (p.iConvexComb fun a => Real.exp (t * f a)) ≤ Real.exp (t * p.iConvexComb f + t ^ 2 / 8) := by
  simpa only [sub_zero, one_pow, mul_one] using iConvexComb_exp_le p h t

-- Resampling a coordinate still works when the outcome spaces are infinite.
example (p : Bool → StdSimplex ℝ ℕ) (f : (Bool → ℕ) → ℝ) :
    ((p true).iConvexComb fun a =>
      (independentProduct p).iConvexComb fun x => f (Function.update x true a)) =
      (independentProduct p).iConvexComb f :=
  iConvexComb_independentProduct_resample p true f

example {X : Type*} (p : StdSimplex ℝ X) (f g : X → ℝ) (d : ℝ)
    (h : ∀ i, f i ≤ g i + d) : p.iConvexComb f ≤ p.iConvexComb (fun i => g i + d) := by
  rw [iConvexComb_add_const]
  exact iConvexComb_le_add p fun i _ => h i

example {ι R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (p q r : StdSimplex R ι) (f : ι → R)
    (hmin : ∀ i ∈ p.weights.support, ∀ j, f i ≤ f j)
    (hmax : ∀ i ∈ q.weights.support, ∀ j, f j ≤ f i) :
    p.iConvexComb f ≤ r.iConvexComb f ∧ r.iConvexComb f ≤ q.iConvexComb f :=
  ⟨(iConvexComb_min_iff p f).mpr hmin r, (iConvexComb_max_iff q f).mpr hmax r⟩

example {U : Type*} [Finite U] (p p' : StdSimplex ℝ U) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ r : StdSimplex ℝ U,
      (r.weights : U → ℝ) = a • (p.weights : U → ℝ) + b • (p'.weights : U → ℝ) :=
  convex_range_weights (R := ℝ) U ⟨p, rfl⟩ ⟨p', rfl⟩ ha hb hab

-- Coordinate types need no finite enumeration.
example {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (p : ∀ i, StdSimplex ℝ (X i)) (x : ∀ i, X i) :
    (independentProduct p).weights x = ∏ i, (p i).weights (x i) :=
  independentProduct_weights p x

example {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (p : ∀ i, StdSimplex ℝ (X i)) :
    (∑ x ∈ Fintype.piFinset (fun i => (p i).weights.support),
      ∏ i, (p i).weights (x i)) = 1 := by
  simpa only [iConvexComb_const, mul_one] using
    (iConvexComb_independentProduct p (fun _ => (1 : ℝ))).symm

example {ι : Type*} {X : ι → Type*} (p : StdSimplex ℝ ι) (q : ∀ i, StdSimplex ℝ (X i))
    (i : ι) (x : X i) :
    (p.iConvexComb fun j => (q j).map (Sigma.mk j : X j → Σ k, X k)).weights ⟨i, x⟩ =
      p.weights i * (q i).weights x :=
  weights_iConvexComb_sigma p q i x

example {ι : Type*} (p : StdSimplex ℝ ι) (s : Set ι) (f : ι → ℝ) :
    eventWeight p s * (condOn p s).iConvexComb f = p.iConvexComb (s.indicator f) :=
  eventWeight_mul_iConvexComb_condOn p s f

example {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}
    (p : ∀ i, StdSimplex ℝ (X i)) (i : ι) (c : X i → ℝ) (f : (∀ j, X j) → ℝ)
    (hf : ∀ x b, f (Function.update x i b) = f x) :
    ((independentProduct p).iConvexComb fun x => c (x i) * f x) =
      (p i).iConvexComb c * (independentProduct p).iConvexComb f :=
  iConvexComb_independentProduct_mul p i c f hf

end StdSimplex

section StepSizes

open Filter Topology

example {γ d : ℕ → ℝ} (hγ : ∀ n, 0 ≤ γ n) (hγ₀ : Tendsto γ atTop (𝓝 0)) (hdiv : ¬ Summable γ)
    (hd₀ : ∀ n, 0 ≤ d n) (hd : ∀ n, d (n + 1) ≤ d n + 3 * γ n)
    (hs : Summable fun n => γ n * d n) : Tendsto d atTop (𝓝 0) :=
  tendsto_zero_of_summable_mul hγ hγ₀ hdiv hd₀ hd hs

example : ¬ Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (3 / 4 : ℝ)) ∧
    Summable (fun n : ℕ => (1 / ((n : ℝ) + 1) ^ (3 / 4 : ℝ)) ^ 2) :=
  ⟨not_summable_one_div_add_one_rpow (by norm_num), summable_one_div_add_one_rpow_sq (by norm_num)⟩

end StepSizes

section VariationalInequalities

open scoped NNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} (hne : K.Nonempty) (hc : IsComplete K) (hv : Convex ℝ K)
  {F : E → E} {m α : ℝ} {L : ℝ≥0}

-- A supporting derivative and the first-order test both work at a boundary point.
example {f : E → ℝ} {x : E} (hx : x ∈ K) (hf : ConcaveOn ℝ K f)
    (hd : DifferentiableWithinAt ℝ f K x) (h : IsMaxOn f K x) (y : E) (hy : y ∈ K) :
    f y - f x ≤ fderivWithin ℝ f K x (y - x) ∧ fderivWithin ℝ f K x (y - x) ≤ 0 :=
  ⟨sub_le_fderiv_of_concaveOn hf hx hd.hasFDerivWithinAt hy,
    (isMaxOn_iff_fderiv_nonpos hf hx hd.hasFDerivWithinAt).mp h y hy⟩

example (x : K) : metricProjection hne hc hv x = x := by
  rw [metricProjection_eq_iff]
  intro y _
  simp

example {x : E} (hx : x ∈ K) : (metricProjection hne hc hv x : E) = x :=
  metricProjection_of_mem hne hc hv hx

example (x : E) (y : K) :
    ⟪x - metricProjection hne hc hv x, (y : E) - metricProjection hne hc hv x⟫ ≤ 0 :=
  metricProjection_inner_le_zero hne hc hv x y y.property

example (x y : E) :
    dist (metricProjection hne hc hv x) (metricProjection hne hc hv y) ≤ dist x y := by
  simpa using (lipschitzWith_metricProjection hne hc hv).dist_le_mul x y

example {x y : K} (hx : SolvesVI K F x) (hy : SolvesVI K F y)
    (h : StronglyMonotoneOn K F m) (hm : 0 < m) : x = y :=
  hx.unique hy (h.strict hm)

example (h : StronglyMonotoneOn K F m) (hlip : LipschitzOnWith L F K)
    (hm : 0 < m) (hα : 0 < α) :
    ∃! x : K, Function.IsFixedPt (projectedStep hne hc hv F α) x := by
  simp_rw [← solvesVI_iff_isFixedPt hne hc hv hα]
  exact existsUnique_solvesVI hne hc hv h hlip hm

-- The estimate applies even for a step too large to guarantee contraction.
example (h : StronglyMonotoneOn K F m) (hlip : LipschitzOnWith L F K)
    (hα : 0 ≤ α) (x y : K) :
    dist (projectedStep hne hc hv F α x) (projectedStep hne hc hv F α y) ^ 2 ≤
      (1 - 2 * α * m + α ^ 2 * (L : ℝ) ^ 2) * dist x y ^ 2 :=
  projectedStep_dist_sq_le hne hc hv h hlip hα x y

example (h : StronglyMonotoneOn K F m) (hlip : LipschitzOnWith L F K) (hL : 0 < L)
    (hα : 0 < α) (hstep : α < 2 * m / (L : ℝ) ^ 2) :
    ∃ k, ContractingWith k (projectedStep hne hc hv F α) :=
  ⟨_, contractingWith_projectedStep hne hc hv h hlip hL hα hstep⟩

end VariationalInequalities

section VariationalStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K S : Set E} {F : E → E}

-- A stable set of a strictly monotone field with a solution is a single point.
example (hS : IsVariationallyStable K F S) (hv : Convex ℝ K) (hF : ContinuousOn F K)
    (h : StrictlyMonotoneOn K F) {p q : K} (hp : (p : E) ∈ S) (hq : (q : E) ∈ S) : p = q :=
  ((hS.solvesVI_iff hv hF p).mpr hp).unique ((hS.solvesVI_iff hv hF q).mpr hq) h

end VariationalStability

section WaterFilling

-- With equal noise levels the budget is split equally.
example : waterFill (fun _ : Fin 2 => (1 : ℝ)) 2 = fun _ => 1 := by
  funext i
  norm_num [waterFill]

example {α x : Fin 2 → ℝ} (hα : ∀ i, 0 < α i) (hx : ∀ i, 0 ≤ x i) (hsum : ∑ i, x i ≤ 1)
    (h : IsMaxOn (fun y : Fin 2 → ℝ => ∑ i, Real.log (α i + y i))
      {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} x) : ∑ i, x i = 1 :=
  let ⟨_, _, h⟩ := (isMaxOn_sum_log_iff_exists hα one_pos hx hsum).mp h
  h

end WaterFilling
