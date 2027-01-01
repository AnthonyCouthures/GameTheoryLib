module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas

import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Iterate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Standard functions

A map `g` on nonnegative vectors is standard if it is monotone and if scaling the argument by
`α > 1` scales every coordinate by less than `α`. Such a map has at most one fixed point. It has
one if and only if `g x ≤ x` for some `x`, and then the iterates from every point converge to it.
Continuity is not assumed.

A standard map need not have a fixed point, as `x ↦ 2 * x + 1` shows. An upper bound on each
coordinate gives one.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Filter Function Topology
open scoped NNReal

variable {ι : Type*}

/-- A map on nonnegative vectors is standard if it is monotone and scalable.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Definition 73. -/
structure IsStandard (g : (ι → ℝ≥0) → ι → ℝ≥0) : Prop where
  /-- Larger arguments give larger values. -/
  monotone : Monotone g
  /-- Scaling the argument by `α > 1` scales each coordinate by less than `α`. -/
  scalable : ∀ ⦃α : ℝ≥0⦄, 1 < α → ∀ x i, g (α • x) i < α * g x i

/-- An affine map with nonnegative coefficients and positive constants is standard. -/
theorem isStandard_affine [Fintype ι] (A : ι → ι → ℝ≥0) {b : ι → ℝ≥0} (hb : ∀ i, 0 < b i) :
    IsStandard fun x i => ∑ j, A i j * x j + b i where
  monotone _ _ h i := by
    dsimp only
    gcongr with j
    exact h j
  scalable α hα x i := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, mul_left_comm (A i _)]
    gcongr
    exact lt_mul_of_one_lt_left (hb i) hα

namespace IsStandard

variable {g : (ι → ℝ≥0) → ι → ℝ≥0} (hg : IsStandard g) {x y : ι → ℝ≥0}
include hg

/-- The values of a standard map are positive. -/
theorem pos (x : ι → ℝ≥0) (i : ι) : 0 < g x i := by
  have h := hg.scalable one_lt_two x i
  exact pos_of_ne_zero fun h₀ => by simp [h₀] at h

/-- A standard map stays standard if each coordinate is cut off at a positive bound. -/
theorem min_const {P : ι → ℝ≥0} (hP : ∀ i, 0 < P i) : IsStandard fun x i => min (g x i) (P i) where
  monotone _ _ h i := min_le_min_right _ (hg.monotone h i)
  scalable α hα x i := by
    rw [mul_min]
    exact min_lt_min (hg.scalable hα x i) (lt_mul_of_one_lt_left (hP i) hα)

variable [Finite ι]

/-- A fixed point is below every point that the map does not raise. -/
private theorem le_of_isFixedPt (hx : IsFixedPt g x) (hy : g y ≤ y) : x ≤ y := by
  by_contra hxy
  obtain ⟨j, hj⟩ : ∃ j, y j < x j := by simpa [Pi.le_def] using hxy
  have hpos (i : ι) : 0 < y i := (hg.pos y i).trans_le (hy i)
  have := Nonempty.intro j
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => x i / y i
  have hα : 1 < x i / y i := ((one_lt_div (hpos j)).mpr hj).trans_le (hi j)
  have hle : x ≤ (x i / y i) • y := fun k => (div_le_iff₀ (hpos k)).mp (hi k)
  refine lt_irrefl (x i) ?_
  calc x i = g x i := (congrFun hx i).symm
    _ ≤ g ((x i / y i) • y) i := hg.monotone hle i
    _ < x i / y i * g y i := hg.scalable hα y i
    _ ≤ x i / y i * y i := by gcongr; exact hy i
    _ = x i := div_mul_cancel₀ _ (hpos i).ne'

/-- **A standard map has at most one fixed point.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011), §2.3.2,
which reports this result of Yates (1995) without a proof and also claims that a fixed point
exists. -/
theorem eq_of_isFixedPt (hx : IsFixedPt g x) (hy : IsFixedPt g y) : x = y :=
  (hg.le_of_isFixedPt hx hy.le).antisymm (hg.le_of_isFixedPt hy hx.le)

/-- If the map does not raise `y`, then the iterates from `y` converge to a fixed point. -/
private theorem exists_tendsto_of_le (hy : g y ≤ y) :
    ∃ z, IsFixedPt g z ∧ Tendsto (fun n => g^[n] y) atTop (𝓝 z) := by
  have hanti : Antitone fun n => g^[n] y := hg.monotone.antitone_iterate_of_map_le hy
  let z (i : ι) : ℝ≥0 := ⨅ n, g^[n] y i
  have hlim : Tendsto (fun n => g^[n] y) atTop (𝓝 z) := tendsto_pi_nhds.mpr fun i =>
    tendsto_atTop_ciInf (fun _ _ h => hanti h i) (OrderBot.bddBelow _)
  have hz (n : ℕ) : z ≤ g^[n] y := fun i => ciInf_le (OrderBot.bddBelow _) n
  have hle : g z ≤ z := fun i => le_ciInf fun n =>
    (hg.monotone (hz n) i).trans (by
      rw [← iterate_succ_apply' g]
      exact hanti n.le_succ i)
  refine ⟨z, hle.antisymm fun i => ?_, hlim⟩
  by_contra! h
  have hgz := hg.pos z i
  have hα : 1 < z i / g z i := (one_lt_div hgz).mpr h
  have hev : ∀ᶠ n in atTop, ∀ j, g^[n] y j < z i / g z i * z j :=
    eventually_all.mpr fun j => (tendsto_pi_nhds.mp hlim j).eventually_lt_const
      (lt_mul_of_one_lt_left ((hg.pos z j).trans_le (hle j)) hα)
  obtain ⟨n, hn⟩ := hev.exists
  refine lt_irrefl (z i) ?_
  calc z i ≤ g^[n + 1] y i := hz _ i
    _ = g (g^[n] y) i := by rw [iterate_succ_apply']
    _ ≤ g ((z i / g z i) • z) i := hg.monotone (fun j => (hn j).le) i
    _ < z i / g z i * g z i := hg.scalable hα z i
    _ = z i := div_mul_cancel₀ _ hgz.ne'

/-- The iterates from zero converge to a fixed point if there is one. -/
private theorem tendsto_iterate_zero (hx : IsFixedPt g x) :
    Tendsto (fun n => g^[n] 0) atTop (𝓝 x) := by
  have hmono : Monotone fun n => g^[n] 0 := hg.monotone.monotone_iterate_of_le_map zero_le
  have hbound (n : ℕ) : g^[n] 0 ≤ x :=
    (hg.monotone.iterate n zero_le).trans_eq (hx.iterate n).eq
  have hbdd (i : ι) : BddAbove (Set.range fun n => g^[n] 0 i) :=
    ⟨x i, by rintro _ ⟨n, rfl⟩; exact hbound n i⟩
  let z (i : ι) : ℝ≥0 := ⨆ n, g^[n] 0 i
  have hlim : Tendsto (fun n => g^[n] 0) atTop (𝓝 z) := tendsto_pi_nhds.mpr fun i =>
    tendsto_atTop_ciSup (fun _ _ h => hmono h i) (hbdd i)
  have hz (n : ℕ) : g^[n] 0 ≤ z := fun i => le_ciSup (hbdd i) n
  have hzpos (i : ι) : 0 < z i := (hg.pos 0 i).trans_le (hz 1 i)
  have hle : z ≤ g z := fun i => ciSup_le fun n => (hmono n.le_succ i).trans (by
    dsimp only
    rw [iterate_succ_apply']
    exact hg.monotone (hz n) i)
  have hfix : IsFixedPt g z := by
    refine le_antisymm (fun i => ?_) hle
    by_contra! h
    have hα : 1 < g z i / z i := (one_lt_div (hzpos i)).mpr h
    have hα₀ := zero_lt_one.trans hα
    have hev : ∀ᶠ n in atTop, ∀ j, (g z i / z i)⁻¹ * z j < g^[n] 0 j :=
      eventually_all.mpr fun j => (tendsto_pi_nhds.mp hlim j).eventually_const_lt
        (mul_lt_of_lt_one_left (hzpos j) (inv_lt_one_of_one_lt₀ hα))
    obtain ⟨n, hn⟩ := hev.exists
    refine lt_irrefl (g z i) ?_
    calc g z i ≤ g ((g z i / z i) • g^[n] 0) i :=
          hg.monotone (fun j => (inv_mul_le_iff₀ hα₀).mp (hn j).le) i
      _ < g z i / z i * g (g^[n] 0) i := hg.scalable hα _ i
      _ ≤ g z i / z i * z i := by
          rw [← iterate_succ_apply' g]
          gcongr
          exact hz _ i
      _ = g z i := div_mul_cancel₀ _ (hzpos i).ne'
  rwa [hg.eq_of_isFixedPt hx hfix]

/-- **The iterates of a standard map converge to its fixed point from every start.** -/
theorem tendsto_iterate (hx : IsFixedPt g x) (y : ι → ℝ≥0) :
    Tendsto (fun n => g^[n] y) atTop (𝓝 x) := by
  have hpos (i : ι) : 0 < x i := (hg.pos x i).trans_eq (congrFun hx i)
  -- A multiple of the fixed point is above the start, and the map does not raise it.
  obtain ⟨α, hα, hy⟩ : ∃ α : ℝ≥0, 1 < α ∧ y ≤ α • x := by
    have := Fintype.ofFinite ι
    refine ⟨∑ i, y i / x i + 2, one_lt_two.trans_le le_add_self, fun i => ?_⟩
    refine (div_le_iff₀ (hpos i)).mp ((Finset.single_le_sum (f := fun i => y i / x i)
      (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_self_add)
  have hle : g (α • x) ≤ α • x := fun i =>
    (hg.scalable hα x i).le.trans_eq (by rw [hx.eq]; rfl)
  obtain ⟨z, hz, hlim⟩ := hg.exists_tendsto_of_le hle
  rw [hg.eq_of_isFixedPt hz hx] at hlim
  exact tendsto_pi_nhds.mpr fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_pi_nhds.mp (hg.tendsto_iterate_zero hx) i) (tendsto_pi_nhds.mp hlim i)
    (fun n => hg.monotone.iterate n zero_le i) fun n => hg.monotone.iterate n hy i

/-- A standard map has a fixed point if and only if it does not raise some point. -/
theorem exists_isFixedPt_iff : (∃ x, IsFixedPt g x) ↔ ∃ y, g y ≤ y :=
  ⟨fun ⟨x, hx⟩ => ⟨x, hx.le⟩, fun ⟨_, hy⟩ =>
    let ⟨z, hz, _⟩ := hg.exists_tendsto_of_le hy
    ⟨z, hz⟩⟩

/-- The fixed point is the smallest point that the map does not raise. -/
theorem isLeast_of_isFixedPt (hx : IsFixedPt g x) : IsLeast {y | g y ≤ y} x :=
  ⟨hx.le, fun _ hy => hg.le_of_isFixedPt hx hy⟩

/-- With a positive bound on each coordinate, there is exactly one fixed point. -/
theorem existsUnique_isFixedPt_min {P : ι → ℝ≥0} (hP : ∀ i, 0 < P i) :
    ∃! x, IsFixedPt (fun x i => min (g x i) (P i)) x := by
  have h := hg.min_const hP
  obtain ⟨x, hx⟩ := h.exists_isFixedPt_iff.mpr ⟨P, fun i => min_le_right _ _⟩
  exact ⟨x, hx, fun y hy => h.eq_of_isFixedPt hy hx⟩

end IsStandard

end

end GameTheoryLib.MathlibExtras
