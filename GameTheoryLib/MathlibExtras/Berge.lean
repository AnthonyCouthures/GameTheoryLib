module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Order.Compact

/-!
# Berge's maximum theorem

For every parameter `x`, maximize a continuous function `f x` over a nonempty compact set `Γ x` of
feasible points. If `Γ` is upper and lower hemicontinuous, then the maximum depends continuously on
`x`. The set of maximizers is also upper hemicontinuous.

In games, `x` can be the actions of the opponents or the state. Then `Γ x` is the set of feasible
actions, and the maximizers are the best responses.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter Set
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y → ℝ} {Γ : X → Set Y}
  {x : X}

/-- If the feasible sets are lower hemicontinuous, then the maximum is lower semicontinuous. Every
value below the maximum at `x` is still below the value of some feasible point near `x`. -/
theorem eventually_exists_lt_of_lowerHemicontinuousAt (hf : Continuous (Function.uncurry f))
    (hΓ : LowerHemicontinuousAt Γ x) {y : Y} (hy : y ∈ Γ x) {c : ℝ} (hc : c < f x y) :
    ∀ᶠ x' in 𝓝 x, ∃ y' ∈ Γ x', c < f x' y' := by
  have h : ∀ᶠ p in 𝓝 x ×ˢ 𝓝 y, c < f p.1 p.2 := by
    rw [← nhds_prod_eq]
    exact (hf.tendsto (x, y)).eventually_const_lt hc
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.mp h
  obtain ⟨t, htQ, ht, hyt⟩ := mem_nhds_iff.mp hQ
  filter_upwards [hP, hΓ t ⟨ht, y, hy, hyt⟩] with x' hx' ⟨_, y', hy', hy't⟩
  exact ⟨y', hy', hPQ hx' (htQ hy't)⟩

/-- If the feasible sets are upper hemicontinuous and compact, then the maximum is upper
semicontinuous. Every value above the maximum at `x` is still above the values of all feasible
points near `x`. -/
theorem eventually_forall_lt_of_upperHemicontinuousAt (hf : Continuous (Function.uncurry f))
    (hΓ : UpperHemicontinuousAt Γ x) (hK : IsCompact (Γ x)) {c : ℝ} (hc : ∀ y ∈ Γ x, f x y < c) :
    ∀ᶠ x' in 𝓝 x, ∀ y' ∈ Γ x', f x' y' < c := by
  have h : {p : X × Y | f p.1 p.2 < c} ∈ 𝓝ˢ ({x} ×ˢ Γ x) :=
    (isOpen_lt hf continuous_const).mem_nhdsSet.mpr fun p ⟨h₁, h₂⟩ => by
      rw [mem_singleton_iff] at h₁
      simpa [Function.uncurry, h₁] using hc _ h₂
  rw [isCompact_singleton.nhdsSet_prod_eq hK, nhdsSet_singleton] at h
  obtain ⟨u, hu, t, ht, hut⟩ := mem_prod_iff.mp h
  filter_upwards [hu, hΓ.forall_isOpen (interior t) isOpen_interior
    (subset_interior_iff_mem_nhdsSet.mpr ht)] with x' hx' hsub y' hy'
  exact hut (mk_mem_prod hx' (interior_subset (hsub hy')))

/-- **Berge's maximum theorem**, for the maximum. If the feasible sets are upper and lower
hemicontinuous at `x`, and the feasible set at `x` is nonempty and compact, then the maximum of a
continuous function is continuous at `x`.

Reference: Aliprantis & Border, *Infinite Dimensional Analysis* (3rd ed., 2006), Theorem 17.31, for
sets that are nonempty and compact at every point. -/
theorem continuousAt_sSup_image (hf : Continuous (Function.uncurry f))
    (hu : UpperHemicontinuousAt Γ x) (hl : LowerHemicontinuousAt Γ x)
    (hK : IsCompact (Γ x)) (hne : (Γ x).Nonempty) :
    ContinuousAt (fun x => sSup (f x '' Γ x)) x := by
  have hfx : Continuous (f x) := hf.comp (Continuous.prodMk_right x)
  obtain ⟨y, hy, hmax⟩ := hK.exists_sSup_image_eq hne hfx.continuousOn
  have hle {c : ℝ} (hc : sSup (f x '' Γ x) < c) :
      ∀ᶠ x' in 𝓝 x, ∀ y' ∈ Γ x', f x' y' < c :=
    eventually_forall_lt_of_upperHemicontinuousAt hf hu hK fun z hz =>
      (le_csSup (hK.image hfx).bddAbove (mem_image_of_mem _ hz)).trans_lt hc
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [eventually_exists_lt_of_lowerHemicontinuousAt hf hl hy (hc.trans_eq hmax),
      hle (lt_add_one _)] with x' ⟨y', hy', h⟩ hb
    exact h.trans_le (le_csSup ⟨_, forall_mem_image.mpr fun z hz => (hb z hz).le⟩
      (mem_image_of_mem _ hy'))
  · obtain ⟨c', h₁, h₂⟩ := exists_between hc
    filter_upwards [hle h₁, hl univ ⟨isOpen_univ, y, hy, trivial⟩] with x' h ⟨_, y', hy', _⟩
    exact (csSup_le ⟨_, mem_image_of_mem _ hy'⟩
      (forall_mem_image.mpr fun z hz => (h z hz).le)).trans_lt h₂

/-- **Berge's maximum theorem**, for the maximizers. If the feasible sets are compact, and upper and
lower hemicontinuous at `x`, then the set of maximizers of a continuous function is upper
hemicontinuous at `x`.

Reference: Aliprantis & Border, *Infinite Dimensional Analysis* (3rd ed., 2006), Theorem 17.31. The
statement here was not compared with it. -/
theorem upperHemicontinuousAt_setOf_isMaxOn (hf : Continuous (Function.uncurry f))
    (hu : UpperHemicontinuousAt Γ x) (hl : LowerHemicontinuousAt Γ x) (hK : IsCompact (Γ x)) :
    UpperHemicontinuousAt (fun x => {y ∈ Γ x | IsMaxOn (f x) (Γ x) y}) x := by
  have hfx : Continuous (f x) := hf.comp (Continuous.prodMk_right x)
  refine .of_forall_isOpen fun u hu' hsub => ?_
  -- Every feasible point outside `u` is worse than some other feasible point, also near `x`.
  have hK' : IsCompact (Γ x \ u) := hK.diff hu'
  rcases (Γ x).eq_empty_or_nonempty with h0 | hne
  · filter_upwards [hu.forall_isOpen ∅ isOpen_empty h0.subset] with x' hx' y hy
    exact (hx' hy.1).elim
  obtain ⟨y, hy, hymax⟩ := hK.exists_isMaxOn hne hfx.continuousOn
  have hlt (z : Y) (hz : z ∈ Γ x \ u) : f x z < f x y := by
    refine lt_of_not_ge fun h => hz.2 (hsub ⟨hz.1, fun w hw => ?_⟩)
    exact (hymax hw).trans h
  obtain ⟨c, hcz, hcy⟩ : ∃ c, (∀ z ∈ Γ x \ u, f x z < c) ∧ c < f x y := by
    rcases (Γ x \ u).eq_empty_or_nonempty with h0 | hne'
    · exact ⟨f x y - 1, by simp [h0], sub_one_lt _⟩
    · obtain ⟨z, hz, hzmax⟩ := hK'.exists_isMaxOn hne' hfx.continuousOn
      obtain ⟨c, h₁, h₂⟩ := exists_between (hlt z hz)
      exact ⟨c, fun w hw => (hzmax hw).trans_lt h₁, h₂⟩
  have h₁ := eventually_forall_lt_of_upperHemicontinuousAt hf (hu.inter hu'.isClosed_compl) hK' hcz
  filter_upwards [h₁, eventually_exists_lt_of_lowerHemicontinuousAt hf hl hy hcy]
    with x' hx' ⟨y', hy', hlt'⟩ z ⟨hz, hzmax⟩
  by_contra hzu
  exact ((hx' z ⟨hz, hzu⟩).trans hlt').not_ge (hzmax hy')

end

end GameTheoryLib.MathlibExtras
