module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Mixtures of two laws

The mixture of two laws with weight `s` on the second one, as a path in the
simplex for `s` in the unit interval. Derivatives at `0` along such paths need
no extension of a function outside the simplex. Such a derivative is at most
any bound of the difference quotients.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Set

/-- The mixture that gives weight `s` to the second law, for `s` between zero and one.
Outside this interval it is the first law. -/
@[expose] noncomputable def mix {ι : Type*} (p q : StdSimplex ℝ ι) (s : ℝ) : StdSimplex ℝ ι :=
  if h : s ∈ Icc (0 : ℝ) 1 then
    convexCombPair (1 - s) s (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 s) p q
  else p

/-- Averages are affine along a mixture. -/
theorem iConvexComb_mix {ι : Type*} (p q : StdSimplex ℝ ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (f : ι → ℝ) :
    (mix p q s).iConvexComb f = (1 - s) * p.iConvexComb f + s * q.iConvexComb f := by
  rw [mix, dite_eq_left hs, convexCombPair_def, ← iConvexComb_assoc]
  rw [iConvexComb_eq_sum, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
  simp only [StdSimplex.weights_duple, Finsupp.add_apply, Finsupp.single_apply]
  simp

/-- The weights are affine along a mixture. -/
theorem weights_mix {ι : Type*} (p q : StdSimplex ℝ ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (i : ι) : (mix p q s).weights i = (1 - s) * p.weights i + s * q.weights i := by
  rw [← iConvexComb_weights_single, iConvexComb_mix p q hs, iConvexComb_weights_single,
    iConvexComb_weights_single]

@[simp] theorem mix_zero {ι : Type*} (p q : StdSimplex ℝ ι) : mix p q 0 = p := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [weights_mix p q (left_mem_Icc.mpr zero_le_one)]
  ring

@[simp] theorem mix_one {ι : Type*} (p q : StdSimplex ℝ ι) : mix p q 1 = q := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [weights_mix p q (right_mem_Icc.mpr zero_le_one)]
  ring

/-- The image of a mixture is the mixture of the images. -/
theorem map_mix {ι κ : Type*} (p q : StdSimplex ℝ ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (g : ι → κ) : (mix p q s).map g = mix (p.map g) (q.map g) s := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun k => ?_)
  rw [weights_mix _ _ hs, ← iConvexComb_weights_single ((mix p q s).map g) k,
    ← iConvexComb_weights_single (p.map g) k, ← iConvexComb_weights_single (q.map g) k,
    iConvexComb_map, iConvexComb_map, iConvexComb_map, iConvexComb_mix p q hs]

/-- Exchanging the two laws reverses the path. -/
theorem mix_comm {ι : Type*} (p q : StdSimplex ℝ ι) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    mix q p (1 - s) = mix p q s := by
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [weights_mix _ _ hs, weights_mix _ _ ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩]
  ring

/-- The rest of the path from `s` on is the path from the mixture at `s` to the second law. -/
theorem mix_mix {ι : Type*} (p q : StdSimplex ℝ ι) {s u : ℝ} (hs : s ∈ Ico (0 : ℝ) 1)
    (hu : u ∈ Icc s 1) : mix (mix p q s) q ((u - s) / (1 - s)) = mix p q u := by
  have h1 : 0 < 1 - s := sub_pos.mpr hs.2
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun i => ?_)
  rw [weights_mix _ _ ⟨div_nonneg (sub_nonneg.mpr hu.1) h1.le,
    (div_le_one h1).mpr (sub_le_sub_right hu.2 s)⟩, weights_mix _ _ (Ico_subset_Icc_self hs),
    weights_mix _ _ ⟨hs.1.trans hu.1, hu.2⟩]
  field_simp
  ring

/-- A function of laws is concave along mixtures. -/
@[expose] def IsConcaveOnSimplex {ι : Type*} (φ : StdSimplex ℝ ι → ℝ) : Prop :=
  ∀ p q, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) * φ p + s * φ q ≤ φ (mix p q s)

/-- The slope at zero of a function on the unit interval is at most any bound of its
difference quotients. -/
theorem hasDerivWithinAt_le_of_forall {f : ℝ → ℝ} {d c : ℝ} (hd : HasDerivWithinAt f d (Icc 0 1) 0)
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, f s - f 0 ≤ s * c) : d ≤ c := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' left_notMem_Ioc).mp
    (hd.mono Ioc_subset_Icc_self)
  have : (nhdsWithin (0 : ℝ) (Ioc 0 1)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  refine le_of_tendsto ht (eventually_nhdsWithin_of_forall fun s hs => ?_)
  rw [slope_def_field, sub_zero, div_le_iff₀ hs.1, mul_comm]
  exact h s hs

end

end GameTheoryLib.MathlibExtras
