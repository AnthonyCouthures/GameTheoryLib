module

public import GameTheoryLib.MathlibExtras.StdSimplex
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.Topology.Algebra.Ring.Real

import GameTheoryLib.MathlibExtras.KyFan
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Mutual best replies on a product of simplices

Consider finitely many players with finitely many actions. The payoff of an action is any
continuous function of the mixed actions of all players. Then every player can have a best reply at
the same time. A mixed action is a best reply if no other one has a higher average payoff, where the
payoffs of the actions stay the same.

Since the payoffs can also depend on the own mixed action, this covers more than Nash equilibria of
finite games. With one player it is the existence of equilibria in population games.
-/

namespace GameTheoryLib.MathlibExtras

public section

open Convexity Function Set

/-- If the payoffs `F p i a` of finitely many actions are continuous in the mixed actions `p` of
finitely many players, then for some `p`, the mixed action of every player has the highest average
payoff. The proof applies Ky Fan's inequality to the sum of the gains of all players. -/
theorem exists_forall_iConvexComb_le {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, Finite (A i)]
    [∀ i, Nonempty (A i)] {F : (∀ i, StdSimplex ℝ (A i)) → ∀ i, A i → ℝ}
    (hF : ∀ i a, Continuous fun p => F p i a) :
    ∃ p, ∀ i (q : StdSimplex ℝ (A i)), q.iConvexComb (F p i) ≤ (p i).iConvexComb (F p i) := by
  classical
  let := Fintype.ofFinite ι
  let (i : ι) := Fintype.ofFinite (A i)
  -- Describe the mixed actions by their weights.
  let e : (∀ i, StdSimplex ℝ (A i)) → ∀ i, A i → ℝ := Pi.map fun i p => ⇑p.weights
  have he : Topology.IsInducing e :=
    .piMap fun i => (StdSimplex.isEmbedding_toFun_comp_weights ℝ (A i)).isInducing
  have hinj : Injective e := .piMap fun i =>
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (A i)).injective
  have : Nonempty (∀ i, StdSimplex ℝ (A i)) := ⟨fun i => .single (Classical.arbitrary (A i))⟩
  have hconv : Convex ℝ (range e) := by
    rw [range_piMap]
    exact convex_pi fun i _ => convex_range_weights (A i)
  let ψ (u v : ∀ i, A i → ℝ) : ℝ := ∑ i, ∑ a, (v i a - u i a) * F (invFun e u) i a
  have hψ (p q : ∀ i, StdSimplex ℝ (A i)) :
      ψ (e p) (e q) = ∑ i, ((q i).iConvexComb (F p i) - (p i).iConvexComb (F p i)) := by
    simp only [ψ, leftInverse_invFun hinj p, iConvexComb_eq_univ_sum, ← Finset.sum_sub_distrib,
      ← sub_mul]
    rfl
  obtain ⟨_, ⟨p, rfl⟩, hp⟩ := exists_forall_nonpos_of_quasiconcaveOn (ψ := ψ) (range_nonempty e)
    (isCompact_range he.continuous)
    (by
      rintro _ ⟨q, rfl⟩ _ ⟨p, rfl⟩
      rw [ContinuousWithinAt, ← he.map_nhds_eq, Filter.tendsto_map'_iff]
      refine Continuous.tendsto (f := fun p => ψ (e p) (e q)) ?_ p
      simp only [hψ, iConvexComb_eq_univ_sum]
      exact continuous_finsetSum _ fun i _ =>
        (continuous_finsetSum _ fun a _ => continuous_const.mul (hF i a)).sub
          (continuous_finsetSum _ fun a _ =>
            ((StdSimplex.continuous_weights_apply ℝ a).comp (continuous_apply i)).mul (hF i a)))
    (fun u _ => by
      refine ConcaveOn.quasiconcaveOn ⟨hconv, fun v _ w _ a b _ _ hab => le_of_eq ?_⟩
      simp only [ψ, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply,
        Pi.smul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
      linear_combination -hab * u i c * F (invFun e u) i c)
    (fun u _ => by simp [ψ])
  refine ⟨p, fun i q => ?_⟩
  -- Only player `i` moves.
  have h := hp _ ⟨update p i q, rfl⟩
  rw [hψ, Finset.sum_eq_single i (fun j _ hj => by rw [update_of_ne hj, sub_self]) (by simp),
    update_self] at h
  exact sub_nonpos.mp h

end

end GameTheoryLib.MathlibExtras
