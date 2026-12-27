module

public import GameTheoryLib.Repeated.Approachability.Response
public import GameTheoryLib.Repeated.IncompleteInformation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import GameTheoryLib.MathlibExtras.StdSimplex
import GameTheoryLib.Repeated.Approachability.Steering
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# What the uninformed player can guarantee

The first player does not know the state, so they consider the costs in all states at once. This
gives a repeated game with vector payoffs. Let `a` be a linear function above the value of the
average game. Then the set of vectors below `a` satisfies Blackwell's condition. The steering
strategy keeps the average cost close to `a` in every state at the same time, whatever the second
player knows or does.
-/

namespace GameTheoryLib.IncompleteInfoGame

public section

open Convexity MathlibExtras MeasureTheory VectorGame

variable {S U W : Type*} (G : IncompleteInfoGame S U W)

/-- The costs in all states, as a game with vector payoffs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), equation (14.133). -/
@[expose]
def costVector : VectorGame U W (EuclideanSpace ℝ S) :=
  ⟨fun u w => WithLp.toLp 2 fun s => G.cost s u w⟩

/-- The coordinates of the average cost vector are the average costs in the states. -/
theorem average_costVector_apply {n : ℕ} (h : Fin n → U × W) (s : S) :
    G.costVector.average h s = (G.stateGame s).average h := by
  simp [average, costVector, stateGame]

/-- The vectors whose coordinates are at most those of `a`. -/
@[expose]
def below (a : S → ℝ) : Set (EuclideanSpace ℝ S) := {x | ∀ s, x s ≤ a s}

private theorem isClosed_below (a : S → ℝ) : IsClosed (below a) := by
  simp only [below, Set.ofPred_forall]
  exact isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const

private theorem convex_below (a : S → ℝ) : Convex ℝ (below a) := by
  intro x hx y hy α β hα hβ hαβ s
  calc α * x s + β * y s ≤ α * a s + β * a s :=
        add_le_add (mul_le_mul_of_nonneg_left (hx s) hα) (mul_le_mul_of_nonneg_left (hy s) hβ)
    _ = a s := by rw [← add_mul, hαβ, one_mul]

variable [Finite U] [Finite W]

/-- If the linear function given by `a` lies above the value of the average game, then every
mixture of the second player has a response whose expected cost is at most `a s` in every state
`s`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33 (f) to (m),
equations (14.134) to (14.136). The source proves an equivalence. -/
theorem isResponsive_costVector [Finite S] [Nonempty U] [Nonempty W] {a : S → ℝ}
    (ha : ∀ q, G.averageGameValue q ≤ q.iConvexComb a) :
    G.costVector.IsResponsive (below a) := by
  classical
  let := Fintype.ofFinite S
  refine (isResponsive_iff_forall_halfspace (isClosed_below a) (convex_below a)).mpr
    fun f c hf => ?_
  -- The half-space is given by weights of the states, which are not negative.
  let b (s : S) : ℝ := f (EuclideanSpace.single s 1)
  have hfb (x : EuclideanSpace ℝ S) : f x = ∑ s, b s * x s := by
    have hx : x = ∑ s, x s • EuclideanSpace.single s (1 : ℝ) := by
      ext s
      simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hfa : f (WithLp.toLp 2 a) ≤ c := hf _ fun _ => le_rfl
  have hb (s : S) : 0 ≤ b s := by
    by_contra! hs
    let t := (c - f (WithLp.toLp 2 a) + 1) / -b s
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have h₁ := hf (WithLp.toLp 2 a - t • EuclideanSpace.single s 1) fun s' => by
      rcases eq_or_ne s' s with rfl | h
      · simpa using ht
      · simp [h]
    rw [map_sub, map_smul, smul_eq_mul] at h₁
    have h₂ : t * b s = -(c - f (WithLp.toLp 2 a) + 1) := by
      change (c - f (WithLp.toLp 2 a) + 1) / -b s * b s = _
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hs.ne]
    change _ - t * b s ≤ c at h₁
    linarith
  rcases (Finset.sum_nonneg fun s (_ : s ∈ Finset.univ) => hb s).eq_or_lt with hB | hB
  · -- If all weights are zero, there is nothing to prove.
    have hb₀ (s : S) : b s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hb s).mp hB.symm s (Finset.mem_univ s)
    have hf₀ (x : EuclideanSpace ℝ S) : f x = 0 := by simp [hfb, hb₀]
    refine ⟨.single (Classical.arbitrary U), fun w => ?_⟩
    rw [iConvexComb_single, hf₀]
    exact (hf₀ _).ge.trans hfa
  · -- Otherwise, play optimally in the average game for the normalized weights.
    let B := ∑ s, b s
    let q : StdSimplex ℝ S := ⟨Finsupp.equivFunOnFinite.symm fun s => b s / B,
      fun s => div_nonneg (hb s) hB.le, by
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        change ∑ s, b s / B = 1
        rw [← Finset.sum_div, div_self hB.ne']⟩
    have hq (g : S → ℝ) : ∑ s, b s * g s = B * q.iConvexComb g := by
      rw [iConvexComb_eq_univ_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      change _ = B * (b s / B * g s)
      field_simp [B, hB.ne']
    obtain ⟨x, hx⟩ := G.exists_forall_le_averageGameValue q
    refine ⟨x, fun w => ?_⟩
    calc x.iConvexComb (fun u => f (G.costVector.payoff u w))
        = B * x.iConvexComb fun u => q.iConvexComb fun s => G.cost s u w := by
          rw [← iConvexComb_const_mul]
          congr 1
          funext u
          rw [hfb]
          exact hq _
      _ ≤ B * q.iConvexComb a := mul_le_mul_of_nonneg_left ((hx w).trans (ha q)) hB.le
      _ = f (WithLp.toLp 2 a) := by rw [hfb, ← hq]
      _ ≤ c := hfa

variable [Fintype S] [MeasurableSpace U] [MeasurableSpace W] [MeasurableSingletonClass U]
  [MeasurableSingletonClass W]

/-- The square of a mean is at most the mean of the squares. -/
private theorem sq_integral_le {σ : Strategy U W U} {τ : Strategy U W W} {n : ℕ}
    (f : (Fin n → U × W) → ℝ) :
    (∫ x, f (Trajectory.past n x) ∂pathLaw σ τ) ^ 2 ≤
      ∫ x, f (Trajectory.past n x) ^ 2 ∂pathLaw σ τ := by
  set m := ∫ x, f (Trajectory.past n x) ∂pathLaw σ τ with hm
  have h₀ : 0 ≤ ∫ x, (f (Trajectory.past n x) - m) ^ 2 ∂pathLaw σ τ :=
    integral_nonneg fun _ => sq_nonneg _
  have h₁ (x : ℕ → U × W) : (f (Trajectory.past n x) - m) ^ 2 =
      f (Trajectory.past n x) ^ 2 - (2 * m * f (Trajectory.past n x) - m ^ 2) := by ring
  simp_rw [h₁] at h₀
  rw [integral_sub (Trajectory.integrable_past n fun h => f h ^ 2)
    (Trajectory.integrable_past n fun h => 2 * m * f h - m ^ 2),
    integral_sub (Trajectory.integrable_past n fun h => 2 * m * f h) (integrable_const _),
    integral_const_mul, ← hm, integral_const, probReal_univ, one_smul] at h₀
  linarith

/-- Let `a` be a linear function above the value of the average game. The first player has one
strategy whose expected average cost after `n` stages is at most `a s + 2 * M / √n` in every state
`s`, against every strategy of the second player. Here `M` bounds the distances between the
vectors of costs.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33 (m), which says that
the target is approachable, without a rate. -/
theorem exists_forall_integral_average_le [Nonempty U] [Nonempty W] {a : S → ℝ}
    (ha : ∀ q, G.averageGameValue q ≤ q.iConvexComb a) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u w u' w', ∑ s, (G.cost s u w - G.cost s u' w') ^ 2 ≤ M ^ 2) :
    ∃ σ : Strategy U W U, ∀ (τ : Strategy U W W) (s : S) (n : ℕ), 0 < n →
      ∫ x, (G.stateGame s).average (Trajectory.past n x) ∂pathLaw σ τ ≤ a s + 2 * M / √n := by
  have hne : (below a).Nonempty := ⟨WithLp.toLp 2 a, fun _ => le_rfl⟩
  obtain ⟨σ, hσ⟩ := (G.isResponsive_costVector ha).exists_forall_integral_sq_infDist_le
    (isClosed_below a).isComplete (convex_below a) (M := M) fun u w u' w' => by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.mpr ⟨hM₀, ?_⟩
      simpa [costVector] using hM u w u' w'
  refine ⟨σ, fun τ s n hn => ?_⟩
  have hdist (y : EuclideanSpace ℝ S) : y s ≤ a s + Metric.infDist y (below a) := by
    rw [← sub_le_iff_le_add', Metric.le_infDist hne]
    intro z hz
    have h₁ : ‖(y - z) s‖ ≤ ‖y - z‖ := PiLp.norm_apply_le _ s
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h₁
    rw [dist_eq_norm]
    linarith [le_abs_self (y s - z s), hz s]
  let d (h : Fin n → U × W) : ℝ := Metric.infDist (G.costVector.average h) (below a)
  have hn' : (0 : ℝ) < √n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hd : ∫ x, d (Trajectory.past n x) ∂pathLaw σ τ ≤ 2 * M / √n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    refine ((sq_integral_le d).trans (hσ τ n hn)).trans_eq ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∫ x, (G.stateGame s).average (Trajectory.past n x) ∂pathLaw σ τ
      ≤ ∫ x, (a s + d (Trajectory.past n x)) ∂pathLaw σ τ :=
        integral_mono (Trajectory.integrable_past n fun h => (G.stateGame s).average h)
          (Trajectory.integrable_past n fun h => a s + d h) fun x => by
            rw [← G.average_costVector_apply]
            exact hdist _
    _ = a s + ∫ x, d (Trajectory.past n x) ∂pathLaw σ τ := by
        rw [integral_add (integrable_const _) (Trajectory.integrable_past n d), integral_const,
          probReal_univ, one_smul]
    _ ≤ a s + 2 * M / √n := by linarith

/-- For every `c` above the concave envelope of the value of the average game, the first player has
a strategy whose expected average cost after `n` stages is at most `c + 2 * M / √n`, against every
strategy of the informed player.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Exercise 14.33 (n) and (o). There, one
strategy works for every `c`. -/
theorem exists_forall_expectedCost_le [Nonempty U] [Nonempty W] {p : StdSimplex ℝ S} {c : ℝ}
    (hc : concaveEnvelope G.averageGameValue p < c) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ u w u' w', ∑ s, (G.cost s u w - G.cost s u' w') ^ 2 ≤ M ^ 2) :
    ∃ σ : Strategy U W U, ∀ (τ : S → Strategy U W W) (n : ℕ), 0 < n →
      G.expectedCost p σ τ n ≤ c + 2 * M / √n := by
  obtain ⟨a, ha, hac⟩ := exists_iConvexComb_lt G.continuous_averageGameValue p hc
  obtain ⟨σ, hσ⟩ := G.exists_forall_integral_average_le ha hM₀ hM
  refine ⟨σ, fun τ n hn => ?_⟩
  calc G.expectedCost p σ τ n ≤ p.iConvexComb a + 2 * M / √n :=
        iConvexComb_le_add p fun s _ => hσ (τ s) s n hn
    _ ≤ c + 2 * M / √n := by linarith

end

end GameTheoryLib.IncompleteInfoGame
