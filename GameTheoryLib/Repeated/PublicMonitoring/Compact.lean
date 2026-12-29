module

public import GameTheoryLib.Repeated.PublicMonitoring.SelfGeneration
public import GameTheoryLib.Repeated.Discounted.MixedMinmax

import GameTheoryLib.MathlibExtras.ConcaveEnvelope
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Compact public decompositions

The public generating operator preserves compactness and decreasing
intersections of compact sets. Ordinary and publicly correlated
equilibrium payoffs each form a compact set.
-/

namespace GameTheoryLib.PublicGame

public section

open MathlibExtras Convexity StrategicGame

variable {N Y Ω W : Type*} [Fintype N] [DecidableEq N] {G : PublicGame N Y}

open Set

variable (D : PublicGame N Y) [∀ j, Finite (D.game.stage.strategy j)] [Finite Y]

/-- Joint continuity in the independent marginals and the signal promises. -/
theorem continuous_eval :
    Continuous (fun p : D.game.stage.mixedExtension.Profile × (Y → N → ℝ) => D.eval p.1 p.2) := by
  let (j : N) := Fintype.ofFinite (D.game.stage.strategy j)
  let := Fintype.ofFinite Y
  refine continuous_pi fun i => ?_
  simp only [eval_eq, iConvexComb_eq_univ_sum, independentProduct_weights, promise]
  fun_prop

private abbrev Witness (D : PublicGame N Y) :=
  D.game.stage.mixedExtension.Profile × (Y → N → ℝ)

private def valid (K : Set (N → ℝ)) : Set D.Witness :=
  {p | (∀ y, p.2 y ∈ K) ∧ ∀ i x,
    D.eval (deviate p.1 i (.single x)) p.2 i ≤ D.eval p.1 p.2 i}

private theorem compact_valid {K : Set (N → ℝ)} (hK : IsCompact K) : IsCompact (D.valid K) := by
  have hc : IsClosed {p : D.Witness | ∀ i x,
      D.eval (deviate p.1 i (.single x)) p.2 i ≤ D.eval p.1 p.2 i} := by
    simp only [ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun x => isClosed_le ?_ ?_
    · exact (continuous_apply i).comp (D.continuous_eval.comp
        ((continuous_fst.update i continuous_const).prodMk continuous_snd))
    · exact (continuous_apply i).comp D.continuous_eval
  have h := (isCompact_univ (X := D.game.stage.mixedExtension.Profile)).prod
    (isCompact_univ_pi fun _ : Y => hK)
  convert h.inter_right hc using 1
  ext p
  simp [valid]

omit [∀ j, Finite (D.game.stage.strategy j)] [Finite Y] in
private theorem mem_B_iff {K : Set (N → ℝ)} {v : N → ℝ} :
    v ∈ D.B K ↔ ∃ p ∈ D.valid K, D.eval p.1 p.2 = v := by
  constructor
  · rintro ⟨α, γ, hγ, he⟩
    obtain ⟨rfl, hi⟩ := (D.enforces_iff _ _ _).mp he
    exact ⟨(α, γ), ⟨hγ, hi⟩, rfl⟩
  · rintro ⟨⟨α, γ⟩, ⟨hγ, hi⟩, rfl⟩
    exact ⟨α, γ, hγ, (D.enforces_iff _ _ _).mpr ⟨rfl, hi⟩⟩

/-- The generating operator preserves compactness.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 7.3.2. -/
theorem isCompact_B {K : Set (N → ℝ)} (hK : IsCompact K) : IsCompact (D.B K) := by
  have he : D.B K = (fun p : D.Witness => D.eval p.1 p.2) '' D.valid K :=
    Set.ext fun _ => D.mem_B_iff
  rw [he]
  exact (D.compact_valid hK).image D.continuous_eval

/-- A common decomposition exists for a decreasing sequence of compact
promise sets. The whole signal-indexed vector is retained in the limit. -/
theorem B_iInter {K : ℕ → Set (N → ℝ)} (hK : ∀ n, IsCompact (K n)) (hd : Antitone K) :
    D.B (⋂ n, K n) = ⋂ n, D.B (K n) := by
  refine Subset.antisymm (subset_iInter fun n => D.monotone_B (iInter_subset K n)) ?_
  intro v hv
  let T (n : ℕ) := D.valid (K n) ∩ {p | D.eval p.1 p.2 = v}
  have hc (n) : IsCompact (T n) :=
    (D.compact_valid (hK n)).inter_right (isClosed_eq D.continuous_eval continuous_const)
  have hn (n) : (T n).Nonempty := by
    obtain ⟨p, hp, he⟩ := D.mem_B_iff.mp (mem_iInter.mp hv n)
    exact ⟨p, hp, he⟩
  have hs (n : ℕ) : T (n + 1) ⊆ T n :=
    fun p h => ⟨⟨fun y => hd (Nat.le_succ n) (h.1.1 y), h.1.2⟩, h.2⟩
  let (i : N) : T2Space (MixedStrategy (D.game.stage.strategy i)) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T
    hs hn (hc 0) (fun n => (hc n).isClosed)
  have hh := mem_iInter.mp hp
  exact D.mem_B_iff.mpr ⟨p, ⟨fun y => mem_iInter.mpr fun n => (hh n).1.1 y,
    (hh 0).1.2⟩, (hh 0).2⟩

/-- Boundedness puts the closure in a compact box. -/
theorem isCompact_closure_payoffs (Ω : Type*) [Finite Ω] : IsCompact (closure (D.payoffs Ω)) := by
  choose M hM using D.payoffs_bounded Ω
  refine (isCompact_Icc (a := -M) (b := M)).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_Icc)
  exact fun v hv => ⟨fun i => (abs_le.mp (hM i v hv)).1, fun i => (abs_le.mp (hM i v hv)).2⟩

private theorem close_payoffs (Ω : Type*) [Finite Ω]
    (hc : IsCompact (D.generated Ω (closure (D.payoffs Ω)))) :
    IsCompact (D.payoffs Ω) := by
  have hs : closure (D.payoffs Ω) ⊆ D.generated Ω (closure (D.payoffs Ω)) :=
    closure_minimal ((D.factorization Ω).subset.trans
      (D.monotone_generated Ω subset_closure)) hc.isClosed
  have hb (i : N) : ∃ M, ∀ v ∈ closure (D.payoffs Ω), |v i| ≤ M := by
    obtain ⟨M, hM⟩ := D.payoffs_bounded Ω i
    exact ⟨M, fun _ hv => closure_minimal (t := {v : N → ℝ | |v i| ≤ M})
      (fun v => hM v) (isClosed_le (continuous_apply i).abs continuous_const) hv⟩
  have he := Subset.antisymm (hs.trans (selfGeneration hb hs)) subset_closure
  exact he ▸ D.isCompact_closure_payoffs Ω

/-- Ordinary public equilibrium payoffs form a compact set.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Corollary 7.3.1. -/
theorem isCompact_ppePayoffs : IsCompact D.ppePayoffs := by
  apply D.close_payoffs Unit
  rw [generated_unit]
  exact D.isCompact_B (D.isCompact_closure_payoffs _)

/-- Finite public randomization gives a compact convex equilibrium payoff set. -/
theorem isCompact_correlatedPayoffs : IsCompact D.correlatedPayoffs := by
  apply D.close_payoffs (Labels N)
  rw [generated_labels]
  exact isCompact_convexHull (D.isCompact_B (D.isCompact_closure_payoffs _))

end

end GameTheoryLib.PublicGame
