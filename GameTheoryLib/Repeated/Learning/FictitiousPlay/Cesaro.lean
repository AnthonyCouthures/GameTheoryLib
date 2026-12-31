module

public import GameTheoryLib.Repeated.Learning.FictitiousPlay.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import GameTheoryLib.MathlibExtras.MultiAffine
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cesàro convergence in beliefs

For empirical beliefs in finite games, convergence to approximate equilibrium is
equivalent to the fraction of failures tending to zero at each positive tolerance.
-/

namespace GameTheoryLib.StrategicGame

public section

open Convexity Filter Finset Function MathlibExtras Topology

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- A play converges in beliefs to equilibrium in the Cesàro mean when, for every `ε > 0`,
the fraction of rounds whose beliefs fail to be an `ε`-equilibrium tends to zero.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, equation (1.1). -/
@[expose] noncomputable def ConvergesInBeliefsCesaro (G : StrategicGame N ℝ)
    (s : ℕ → G.Profile) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun T : ℕ =>
      letI := Classical.decPred fun t =>
        ¬ G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t)
      (((range T).filter fun t =>
        ¬ G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t)).card : ℝ) / T)
      atTop (𝓝 0)

variable [∀ i, Finite (G.strategy i)] {s : ℕ → G.Profile}

/-- In any finite strategic game, the beliefs of a sequence of pure profiles converge to
equilibrium if and only if they converge to equilibrium in the Cesàro mean.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), Lemma 1. -/
theorem convergesInBeliefs_iff_cesaro :
    G.ConvergesInBeliefs s ↔ G.ConvergesInBeliefsCesaro s := by
  constructor
  · intro h ε hε
    let bad := fun t => ¬ G.mixedExtension.IsApproxNashEquilibrium ε (G.beliefs s t)
    let _ := Classical.decPred bad
    have hzero : Tendsto (fun t => if bad t then (1 : ℝ) else 0) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h ε hε] with t ht
      simp [bad, ht]
    simpa only [Finset.sum_boole, div_eq_mul_inv, mul_comm, bad] using hzero.cesaro
  · intro h ε hε
    obtain ⟨B, hB₀, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ σ i, |G.payoff σ i| ≤ B := by
      have : Finite (G.Profile × N) := inferInstance
      obtain ⟨B, hB⟩ := (Set.finite_range fun p : G.Profile × N => |G.payoff p.1 p.2|).bddAbove
      exact ⟨max B 0, le_max_right _ _, fun σ i => (hB ⟨(σ, i), rfl⟩).trans (le_max_left _ _)⟩
    -- One-step bound on every player's unilateral deviation gain.
    let L : ℝ := 4 * B * (Fintype.card N : ℝ) + 1
    have hL : 0 < L := by positivity
    have hstep (t : ℕ) (i : N) (q : MixedStrategy (G.strategy i)) :
        (G.expectedPayoff (deviate (G.beliefs s t) i q) i -
          G.expectedPayoff (G.beliefs s t) i) -
        (G.expectedPayoff (deviate (G.beliefs s (t + 1)) i q) i -
          G.expectedPayoff (G.beliefs s (t + 1)) i) ≤ L / ((t : ℝ) + 1) := by
      let μ := G.beliefs s
      let ν : ℕ → G.mixedExtension.Profile := fun k j => .single (s (k + 1) j)
      let δ : ℝ := 1 / ((t : ℝ) + 2)
      have hδ : 0 ≤ δ := by positivity
      have hU (ρ : G.mixedExtension.Profile) : |G.expectedPayoff ρ i| ≤ B := by
        rw [G.expectedPayoff_eq_expectedValue]
        exact abs_expectedValue_le (fun σ => hB σ i) ρ
      have hmix (ρ : G.mixedExtension.Profile) (j : N) :
          G.expectedPayoff (update ρ j (μ (t + 1) j)) i =
            (1 - δ) * G.expectedPayoff (update ρ j (μ t j)) i +
              δ * G.expectedPayoff (update ρ j (ν t j)) i := by
        simp only [μ, δ, ν, G.expectedPayoff_eq_expectedValue]
        rw [G.expectedValue_update _ ρ j (G.beliefs s (t + 1) j), iConvexComb_beliefs_succ,
          ← G.expectedValue_update _ ρ j (G.beliefs s t j)]
      have h₁ := abs_piecewise_sub_le hδ hU hmix (univ.erase i)
        (σ := update (μ t) i q) fun j hj => update_of_ne (ne_of_mem_erase hj) _ _
      have hpw : (univ.erase i).piecewise (μ (t + 1)) (update (μ t) i q) =
          update (μ (t + 1)) i q := by
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
      rw [hpw] at h₁
      have h₂ := abs_piecewise_sub_le hδ hU hmix univ (σ := μ t) fun _ _ => rfl
      rw [piecewise_univ, card_univ] at h₂
      have hcard : (#(univ.erase i) : ℝ) ≤ Fintype.card N := by exact_mod_cast card_le_univ _
      have hδle : δ ≤ 1 / ((t : ℝ) + 1) := by
        dsimp only [δ]
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have h3 : 4 * B * δ * (Fintype.card N : ℝ) ≤ L / ((t : ℝ) + 1) := by
        have hpos : 0 ≤ 4 * B * (Fintype.card N : ℝ) := by positivity
        calc 4 * B * δ * (Fintype.card N : ℝ)
            = (4 * B * (Fintype.card N : ℝ)) * δ := by ring
          _ ≤ (4 * B * (Fintype.card N : ℝ)) * (1 / ((t : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left hδle hpos
          _ ≤ L * (1 / ((t : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              dsimp only [L]; linarith
          _ = L / ((t : ℝ) + 1) := by ring
      have h4 : 2 * B * δ * (#(univ.erase i) : ℝ) ≤ 2 * B * δ * (Fintype.card N : ℝ) :=
        mul_le_mul_of_nonneg_left hcard (by positivity)
      simp only [deviate]
      linarith only [(abs_le.mp h₁).1, (abs_le.mp h₂).2, h3, h4]
    -- Multi-step telescoping bound starting from round `T`.
    have htele (T k : ℕ) (i : N) (q : MixedStrategy (G.strategy i)) :
        (G.expectedPayoff (deviate (G.beliefs s T) i q) i -
          G.expectedPayoff (G.beliefs s T) i) -
        (G.expectedPayoff (deviate (G.beliefs s (T + k)) i q) i -
          G.expectedPayoff (G.beliefs s (T + k)) i) ≤ (k : ℝ) * (L / ((T : ℝ) + 1)) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hle : L / (((T + k : ℕ) : ℝ) + 1) ≤ L / ((T : ℝ) + 1) :=
          div_le_div_of_nonneg_left hL.le (by positivity) (by push_cast; linarith)
        have hs' := hstep (T + k) i q
        rw [← Nat.add_assoc]
        push_cast
        linarith only [ih, hs', hle]
    let c : ℝ := ε / (4 * L)
    have hc : 0 < c := by positivity
    let η : ℝ := c / (2 * (1 + c))
    have hη : 0 < η := by positivity
    have hces := (h (ε / 2) (half_pos hε)).eventually (gt_mem_nhds hη)
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hces
    refine eventually_atTop.mpr ⟨max T₀ 1, fun T hT => ?_⟩
    have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast (le_max_right T₀ 1).trans hT
    have hTT₀ : T₀ ≤ T := (le_max_left T₀ 1).trans hT
    by_contra hnot
    simp only [IsApproxNashEquilibrium, not_forall, not_le] at hnot
    obtain ⟨i, q, hq⟩ := hnot
    let K : ℕ := ⌊c * (T : ℝ)⌋₊
    let T' : ℕ := T + K + 1
    have hT'ge : T₀ ≤ T' := hTT₀.trans (by omega)
    have hbad (k : ℕ) (hk : k ≤ K) :
        ¬ G.mixedExtension.IsApproxNashEquilibrium (ε / 2) (G.beliefs s (T + k)) := by
      intro heq
      have h1 := heq i q
      have h2 := htele T k i q
      have hk_le : (k : ℝ) ≤ c * (T : ℝ) :=
        (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
      have hbound : (k : ℝ) * (L / ((T : ℝ) + 1)) ≤ ε / 4 := by
        have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
        have hfrac : (T : ℝ) / ((T : ℝ) + 1) ≤ 1 := (div_le_one hTpos).mpr (by linarith)
        calc (k : ℝ) * (L / ((T : ℝ) + 1))
            ≤ (c * (T : ℝ)) * (L / ((T : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_right hk_le (by positivity)
          _ = (c * L) * ((T : ℝ) / ((T : ℝ) + 1)) := by ring
          _ ≤ (c * L) * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
          _ = ε / 4 := by dsimp only [c]; field_simp
      linarith only [hq, h1, h2, hbound, hε]
    let _ := Classical.decPred fun t =>
      ¬ G.mixedExtension.IsApproxNashEquilibrium (ε / 2) (G.beliefs s t)
    have hsub : Icc T (T + K) ⊆ (range T').filter fun t =>
        ¬ G.mixedExtension.IsApproxNashEquilibrium (ε / 2) (G.beliefs s t) := by
      intro t ht
      rw [mem_Icc] at ht
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      have hteq : t = T + (t - T) := by omega
      rw [hteq]
      exact hbad (t - T) (by omega)
    have hcard_ge : ((K + 1 : ℕ) : ℝ) ≤ (((range T').filter fun t =>
        ¬ G.mixedExtension.IsApproxNashEquilibrium (ε / 2) (G.beliefs s t)).card : ℝ) := by
      have := card_le_card hsub
      rw [Nat.card_Icc] at this
      have hsimp : T + K + 1 - T = K + 1 := by omega
      rw [hsimp] at this
      exact_mod_cast this
    have hlt := hT₀ T' hT'ge
    have hT'pos : (0 : ℝ) < T' := by positivity
    rw [div_lt_iff₀ hT'pos] at hlt
    have hKgt : c * (T : ℝ) < (K : ℝ) + 1 := Nat.lt_floor_add_one (c * (T : ℝ))
    have hT'le : (T' : ℝ) ≤ 2 * (1 + c) * (T : ℝ) := by
      have hKle : (K : ℝ) ≤ c * (T : ℝ) := Nat.floor_le (by positivity)
      have : (T' : ℝ) = (T : ℝ) + (K : ℝ) + 1 := by dsimp only [T']; push_cast; ring
      nlinarith only [this, hKle, hT1, hc]
    have hηT' : η * (T' : ℝ) ≤ c * (T : ℝ) := by
      calc η * (T' : ℝ) ≤ η * (2 * (1 + c) * (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hT'le hη.le
        _ = c * (T : ℝ) := by dsimp only [η]; field_simp
    push_cast at hcard_ge
    linarith only [hKgt, hcard_ge, hlt, hηT']

end

end GameTheoryLib.StrategicGame
