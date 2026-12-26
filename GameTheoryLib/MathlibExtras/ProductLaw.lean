module

public import GameTheoryLib.MathlibExtras.EmpiricalLaw

/-!
# Changing the factors of a product law

When one factor of a product law is replaced, the average of a function is an average over
the new factor, with the other coordinates drawn from the old product law.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {X : ι → Type*}

/-- Averages of a function that ignores coordinate `i` do not depend on factor `i`. -/
theorem iConvexComb_independentProduct_update_of_ignore (p : ∀ i, StdSimplex ℝ (X i)) (i : ι)
    (q : StdSimplex ℝ (X i)) {f : (∀ j, X j) → ℝ} (hf : ∀ x b, f (update x i b) = f x) :
    (independentProduct (update p i q)).iConvexComb f = (independentProduct p).iConvexComb f := by
  -- Draw from `p`, then redraw coordinate `i` from `q` and keep the other coordinates.
  let k : ∀ j, X j → StdSimplex ℝ (X j) := update (fun _ => .single) i fun _ => q
  have hk : (fun j => (p j).iConvexComb (k j)) = update p i q := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · simp only [k, update_self, iConvexComb_const]
    · simp only [k, update_of_ne hj, StdSimplex.iConvexComb_single]
  rw [← hk, ← iConvexComb_independentProduct_kernel, ← iConvexComb_assoc]
  refine iConvexComb_congr fun x _ => ?_
  refine Eq.trans (iConvexComb_congr fun y hy => ?_) (iConvexComb_const _ (f x))
  have hyx : y = update x i (y i) := by
    funext j
    rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
    · rw [update_of_ne hj]
      have h := hy
      rw [independentProduct_weights] at h
      replace h := Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ j)
      by_contra hne
      simp [k, update_of_ne hj, Ne.symm hne] at h
  rw [hyx, hf]

/-- To average over a product law with factor `i` replaced by `q`, draw coordinate `i` from `q`
and the other coordinates from the old product law. -/
theorem iConvexComb_independentProduct_update (p : ∀ i, StdSimplex ℝ (X i)) (i : ι)
    (q : StdSimplex ℝ (X i)) (f : (∀ j, X j) → ℝ) :
    (independentProduct (update p i q)).iConvexComb f =
      q.iConvexComb fun a => (independentProduct p).iConvexComb fun x => f (update x i a) := by
  rw [← iConvexComb_independentProduct_resample (update p i q) i f, update_self]
  exact iConvexComb_congr fun a _ =>
    iConvexComb_independentProduct_update_of_ignore p i q fun x b => by rw [update_idem]

end

end GameTheoryLib.MathlibExtras
