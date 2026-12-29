module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Basic.Real.Basic

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Ring

/-!
# A bounded discounted maximum recursion

A random label is observed before the maximization. Each available choice
specifies a reward and the law of a further observation. The order fixed
point theorem applies on a box of bounded functions, with no topology on
the state space.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity

variable {W Ω X Y : Type*} {δ M : ℝ}

private theorem abs_mean {p : StdSimplex ℝ Y} {f : Y → ℝ} (h : ∀ y, |f y| ≤ M) :
    |p.iConvexComb f| ≤ M :=
  (abs_iConvexComb_le _ _).trans ((iConvexComb_mono (g := fun _ => M)
    (fun y _ => h y)).trans_eq (iConvexComb_const _ _))

/-- A bounded discounted Bellman equation with an observed label and
finitely many choices has a bounded solution and a maximizing selector. -/
theorem exists_discounted_maximum [Finite X] [Nonempty X]
    (μ : W → StdSimplex ℝ Ω) (p : W → Ω → X → StdSimplex ℝ Y)
    (r : W → Ω → X → ℝ) (step : W → Ω → Y → W)
    (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (hm : 0 ≤ M) (hr : ∀ w o x, |r w o x| ≤ M) :
    ∃ (V : W → ℝ) (f : W → Ω → X), (∀ w, |V w| ≤ M) ∧
      let q := fun w o x => (1 - δ) * r w o x +
        δ * (p w o x).iConvexComb (fun y => V (step w o y))
      (∀ w, V w = (μ w).iConvexComb fun o => q w o (f w o)) ∧
      ∀ w o x, q w o x ≤ q w o (f w o) := by
  let B := W → Set.Icc (-M) M
  let q (V : B) (w : W) (o : Ω) (x : X) :=
    (1 - δ) * r w o x + δ * (p w o x).iConvexComb fun y => (V (step w o y)).val
  have hb (V : B) (w : W) (o : Ω) (x : X) : |q V w o x| ≤ M := by
    have hh := abs_mean (p := p w o x) (f := fun y => (V (step w o y)).val)
      (fun y => abs_le.mpr (V (step w o y)).property)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.mpr h₁)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hr w o x) (sub_nonneg.mpr h₁))
      (mul_le_mul_of_nonneg_left hh h₀)).trans_eq (by ring)
  choose f hf using fun (V : B) (w : W) (o : Ω) => Finite.exists_max (q V w o)
  let T : B →o B :=
    { toFun := fun V w => ⟨(μ w).iConvexComb fun o => q V w o (f V w o),
        abs_le.mp (abs_mean fun o => hb V w o (f V w o))⟩
      monotone' := by
        intro V U h w
        refine iConvexComb_mono fun o _ => le_trans ?_ (hf U w o (f V w o))
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (iConvexComb_mono fun y _ => h (step w o y)) h₀) }
  have : Fact (-M ≤ M) := ⟨neg_le_self hm⟩
  refine ⟨fun w => (T.lfp w).val, f T.lfp, fun w => abs_le.mpr (T.lfp w).property, ?_, hf T.lfp⟩
  intro w
  exact congrArg Subtype.val (congrFun T.map_lfp.symm w)

end

end GameTheoryLib.MathlibExtras
