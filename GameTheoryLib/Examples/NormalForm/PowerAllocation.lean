module

public import GameTheoryLib.MathlibExtras.WaterFilling
public import GameTheoryLib.NormalForm.Potential.Concave

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Power allocation over parallel channels

User `i` splits the power budget `P i` over finitely many channels `q`. Each user maximizes their
own total rate across channels, treating the other users' signals as noise. We assume positive
channel gains and noise powers.

Each user's payoff differs from the same concave potential by a term that depends only on the
other users' powers. An allocation is a Nash equilibrium if and only if it maximizes the potential.
With positive budgets and at least one channel, this is equivalent to each user applying
water-filling against the others' interference. Equilibria can differ in the sum of users' payoffs.
-/

namespace GameTheoryLib.Examples.PowerAllocation

@[expose] public section

open Function MathlibExtras

variable {N Q : Type*} [Fintype N] [DecidableEq N] [Fintype Q] (h : N → Q → ℝ) (s : Q → ℝ)
  (P : N → ℝ)

/-- Noise plus the received powers of the other users on channel `q`. -/
def interference (p : N → Q → ℝ) (i : N) (q : Q) : ℝ :=
  s q + ∑ j ∈ Finset.univ.erase i, h j q * p j q

/-- Users choose nonnegative powers within their budgets, and receive their total rate.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§8.3.1. -/
noncomputable def game : ConstrainedGame N (fun _ => Q → ℝ) ℝ where
  actions i := {p | (∀ q, 0 ≤ p q) ∧ ∑ q, p q ≤ P i}
  payoff p i := ∑ q, Real.log (1 + h i q * p i q / interference h s p i q)

/-- The potential sums `log (noise + total received power)` over channels.
We use natural logarithms for both the potential and the individual rates.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
equation (8.23). -/
noncomputable def potential (p : PiLp 2 fun _ : N => Q → ℝ) : ℝ :=
  ∑ q, Real.log (s q + ∑ j, h j q * p j q)

variable {h s P}

omit [Fintype Q] in
private theorem interference_update (p : N → Q → ℝ) (i : N) (a : Q → ℝ) :
    interference h s (update p i a) i = interference h s p i := by
  funext q
  unfold interference
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

omit [Fintype Q] in
private theorem interference_pos (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q) {p : N → Q → ℝ}
    (hp : ∀ i q, 0 ≤ p i q) (i : N) (q : Q) : 0 < interference h s p i q :=
  add_pos_of_pos_of_nonneg (hs q) (Finset.sum_nonneg fun j _ => mul_nonneg (hh j q).le (hp j q))

/-- A payoff is the potential minus a term that depends on the other users alone. -/
private theorem payoff_eq (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q) {p : N → Q → ℝ}
    (hp : ∀ i q, 0 ≤ p i q) (i : N) :
    (game h s P).payoff p i =
      potential h s (WithLp.toLp 2 p) - ∑ q, Real.log (interference h s p i q) := by
  rw [potential, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hI := interference_pos hh hs hp i q
  have htot : s q + ∑ j, h j q * p j q = h i q * p i q + interference h s p i q := by
    rw [interference, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  change _ = Real.log (s q + ∑ j, h j q * p j q) - _
  have hnum := mul_nonneg (hh i q).le (hp i q)
  rw [htot, ← Real.log_div (by positivity) hI.ne', add_div, div_self hI.ne', add_comm]

/-- A unilateral change in power changes the potential by exactly the user's change in payoff.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§8.3.1. -/
theorem isExactPotential (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q) :
    (game h s P).toStrategicGame.IsExactPotential
      fun σ => potential h s ((game h s P).profileEquiv σ) := by
  intro σ i a
  have hval : (fun j => (update σ i a j).val) = update (fun j => (σ j).val) i a.val :=
    funext (apply_update (fun j (b : (game h s P).actions j) => b.val) σ i a)
  have h₁ := payoff_eq (P := P) hh hs (p := fun j => (update σ i a j).val)
    (fun j => (update σ i a j).property.1) i
  have h₂ := payoff_eq (P := P) hh hs (p := fun j => (σ j).val) (fun j => (σ j).property.1) i
  rw [hval, interference_update, ← hval] at h₁
  change potential h s (WithLp.toLp 2 fun j => (update σ i a j).val) -
    potential h s (WithLp.toLp 2 fun j => (σ j).val) =
      (game h s P).payoff (fun j => (update σ i a j).val) i -
        (game h s P).payoff (fun j => (σ j).val) i
  rw [h₁, h₂]
  ring

omit [DecidableEq N] [Fintype Q] in
private theorem total_pos (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q) {p : PiLp 2 fun _ => Q → ℝ}
    (hp : p ∈ {p : PiLp 2 fun _ : N => Q → ℝ | ∀ i q, 0 ≤ p i q}) (q : Q) :
    0 < s q + ∑ j, h j q * p j q :=
  add_pos_of_pos_of_nonneg (hs q) (Finset.sum_nonneg fun j _ => mul_nonneg (hh j q).le (hp j q))

/-- The feasible allocations form a convex set. -/
private theorem convex_feasible : Convex ℝ (game h s P).feasible := by
  intro x hx y hy a b ha hb hab i
  refine ⟨fun q => add_nonneg (mul_nonneg ha ((hx i).1 q)) (mul_nonneg hb ((hy i).1 q)), ?_⟩
  change ∑ q, (a * x i q + b * y i q) ≤ P i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  calc a * ∑ q, x i q + b * ∑ q, y i q ≤ a * P i + b * P i := by
        gcongr
        exacts [(hx i).2, (hy i).2]
    _ = P i := by rw [← add_mul, hab, one_mul]

/-- The potential is concave. -/
theorem concaveOn_potential (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q) :
    ConcaveOn ℝ (game h s P).feasible (potential h s) := by
  refine ⟨convex_feasible, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [potential, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (total_pos hh hs (fun i => (hx i).1) q)
    (total_pos hh hs (fun i => (hy i).1) q) ha hb hab
  simp only [smul_eq_mul] at hlog
  refine hlog.trans_eq (congrArg Real.log ?_)
  change _ = s q + ∑ j, h j q * (a * x j q + b * y j q)
  have : ∑ j, h j q * (a * x j q + b * y j q) =
      a * ∑ j, h j q * x j q + b * ∑ j, h j q * y j q := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  linear_combination s q * hab

/-- The potential is differentiable at every feasible allocation. -/
private theorem differentiableAt_potential (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q)
    {p : PiLp 2 fun _ : N => Q → ℝ} (hp : p ∈ (game h s P).feasible) :
    DifferentiableAt ℝ (potential h s) p := by
  have hcoord (j : N) (q : Q) :
      DifferentiableAt ℝ (fun p : PiLp 2 fun _ : N => Q → ℝ => p j q) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Q => ℝ) q).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : N => Q → ℝ) j)).differentiableAt
  exact DifferentiableAt.fun_sum fun q _ => DifferentiableAt.log
    ((DifferentiableAt.fun_sum fun j _ => (hcoord j q).const_mul (h j q)).const_add (s q))
    (total_pos hh hs (fun i => (hp i).1) q).ne'

/-- **An allocation is a Nash equilibrium if and only if it maximizes the potential.** -/
theorem isNashEquilibrium_iff_isMaxOn (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q)
    (σ : (game h s P).toStrategicGame.Profile) :
    (game h s P).toStrategicGame.IsNashEquilibrium σ ↔
      IsMaxOn (potential h s) (game h s P).feasible ((game h s P).profileEquiv σ) :=
  ConstrainedGame.isNashEquilibrium_iff_isMaxOn_potential
    (isExactPotential hh hs).isOrdinalPotential (concaveOn_potential hh hs) σ
    (differentiableAt_potential hh hs ((game h s P).profileEquiv σ).property).differentiableWithinAt

/-- **An equilibrium exists.** -/
theorem exists_isNashEquilibrium (hh : ∀ i q, 0 < h i q) (hs : ∀ q, 0 < s q)
    (hP : ∀ i, 0 ≤ P i) : ∃ σ, (game h s P).toStrategicGame.IsNashEquilibrium σ := by
  have hK (i : N) : IsCompact ((game h s P).actions i) := by
    refine (isCompact_Icc (a := (0 : Q → ℝ)) (b := fun _ => P i)).of_isClosed_subset ?_
      fun p hp => ⟨hp.1, fun q =>
        (Finset.single_le_sum (fun q _ => hp.1 q) (Finset.mem_univ q)).trans hp.2⟩
    change IsClosed {p : Q → ℝ | (∀ q, 0 ≤ p q) ∧ ∑ q, p q ≤ P i}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun q => isClosed_le continuous_const (continuous_apply q)).inter
      (isClosed_le (continuous_finsetSum _ fun q _ => continuous_apply q) continuous_const)
  let _ (i : N) : TopologicalSpace ((game h s P).toStrategicGame.strategy i) :=
    (inferInstance : TopologicalSpace ((game h s P).actions i))
  have _ (i : N) : CompactSpace ((game h s P).toStrategicGame.strategy i) :=
    isCompact_iff_compactSpace.mp (hK i)
  have _ : Nonempty (game h s P).toStrategicGame.Profile :=
    ⟨fun i => ⟨0, fun _ => le_rfl, by simpa using hP i⟩⟩
  have hc : Continuous fun σ : (game h s P).toStrategicGame.Profile =>
      potential h s ((game h s P).profileEquiv σ) := by
    have hd : ContinuousOn (potential h s) (game h s P).feasible := fun p hp =>
      (differentiableAt_potential hh hs hp).continuousAt.continuousWithinAt
    refine hd.comp_continuous ?_ fun σ => ((game h s P).profileEquiv σ).property
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  exact (isExactPotential hh hs).isOrdinalPotential.isGeneralizedOrdinalPotential
    |>.exists_isNashEquilibrium_of_upperSemicontinuous hc.upperSemicontinuous

/-- **Nash equilibria are exactly the water-filling profiles.** User `i` spends the full budget
to raise the channels with low normalized interference `interference h s p i q / h i q` to a
common level, leaving channels above that level unused.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
§8.2.1.1. -/
theorem isNashEquilibrium_iff_waterFill [Nonempty Q] (hh : ∀ i q, 0 < h i q)
    (hs : ∀ q, 0 < s q) (hP : ∀ i, 0 < P i) (σ : (game h s P).toStrategicGame.Profile) :
    (game h s P).toStrategicGame.IsNashEquilibrium σ ↔
      ∀ i, ∃ ν, (σ i).val =
        waterFill (fun q => interference h s (fun j => (σ j).val) i q / h i q) ν ∧
          ∑ q, (σ i).val q = P i := by
  rw [ConstrainedGame.isNashEquilibrium_iff_isMaxOn]
  refine forall_congr' fun i => ?_
  have hI := interference_pos hh hs (p := fun j => (σ j).val) (fun j => (σ j).property.1) i
  rw [← isMaxOn_sum_log_iff_exists (fun q => div_pos (hI q) (hh i q)) (hP i)
    (σ i).property.1 (σ i).property.2]
  -- The two objectives differ by a constant.
  let c : ℝ := ∑ q, Real.log (h i q / interference h s (fun j => (σ j).val) i q)
  have hobj {a : Q → ℝ} (ha : a ∈ (game h s P).actions i) :
      (game h s P).ownPayoff ((game h s P).profileEquiv σ).val i a =
        ∑ q, Real.log (interference h s (fun j => (σ j).val) i q / h i q + a q) + c := by
    change ∑ q, Real.log (1 + h i q * update (fun j => (σ j).val) i a i q /
      interference h s (update (fun j => (σ j).val) i a) i q) = _
    rw [interference_update, update_self, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h₁ := hI q
    have h₂ := hh i q
    have h₃ := ha.1 q
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  simp only [isMaxOn_iff]
  refine forall₂_congr fun a ha => ?_
  rw [hobj ha, hobj (σ i).property, add_le_add_iff_right]

end

end GameTheoryLib.Examples.PowerAllocation
