module

public import GameTheoryLib.Information.Experiments.Defs

import GameTheoryLib.MathlibExtras.StdSimplex
import Mathlib.Data.Finset.Max

/-!
# Blackwell comparison of experiments

A decision maker with the finer signal can simulate the coarser one before
acting. The resulting rule has the same action law in every state, so the
attainable risk set can only shrink under garbling. This proves the forward
direction of Blackwell's *Equivalent Comparisons of Experiments* (1953)
for randomized rules.
-/

namespace GameTheoryLib.Experiment

public section

open Convexity MathlibExtras

variable {Θ Y Z W A : Type*}

/-- Sampling the intermediate signal inside the rule preserves the entire output law. -/
theorem postprocess_assoc (P : Experiment Θ Y) (K : Experiment Y Z) (δ : Experiment Z A) :
    P.postprocess (K.postprocess δ) = (P.postprocess K).postprocess δ :=
  funext fun θ => iConvexComb_assoc (P θ) K δ

@[simp]
theorem postprocess_id (P : Experiment Θ Y) :
    P.postprocess (deterministic id) = P :=
  funext fun θ => (P θ).iConvexComb_single

/-- A deterministic decoder lifts a rule by precomposition, as in
`DynamicGame.Refinement.lift` at a fixed time. -/
@[simp]
theorem deterministic_postprocess (decode : Y → Z) (δ : Experiment Z A) :
    (deterministic decode).postprocess δ = δ ∘ decode :=
  funext fun y => iConvexComb_single (decode y) δ

/-- Recovering a coarse observation from a fine one gives a point-mass garbling. -/
theorem isGarblingOf_of_decode {fine : Θ → Y} {coarse : Θ → Z}
    (decode : Y → Z) (h : ∀ θ, decode (fine θ) = coarse θ) :
    (deterministic coarse).IsGarblingOf (deterministic fine) := by
  refine ⟨deterministic decode, ?_⟩
  rw [deterministic_postprocess]
  exact funext fun θ => congrArg (StdSimplex.single (R := ℝ)) (h θ)

/-- Iterating the signal and action averages computes the risk of a rule. -/
theorem risk_eq (P : Experiment Θ Y) (loss : Θ → A → ℝ) (δ : Experiment Y A) (θ : Θ) :
    P.risk loss δ θ = (P θ).iConvexComb fun y => (δ y).iConvexComb (loss θ) :=
  (iConvexComb_assoc (P θ) δ (loss θ)).symm

/-- Lifting a rule through a garbling preserves its risk simultaneously at all states.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), §4.3. -/
theorem risk_postprocess (P : Experiment Θ Y) (K : Experiment Y Z) (loss : Θ → A → ℝ)
    (δ : Experiment Z A) :
    P.risk loss (K.postprocess δ) = (P.postprocess K).risk loss δ := by
  funext θ
  rw [risk, risk, postprocess_assoc]

/-- Any prior gives a lower bound on minimax risk. It suffices to compare the
average with the largest risk on the finite support of the prior.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §28.3.2. -/
theorem bayesRisk_le_minimaxRisk (P : Experiment Θ Y) (loss : Θ → A → ℝ)
    (π : StdSimplex ℝ Θ) : P.bayesRisk loss π ≤ P.minimaxRisk loss := by
  refine iInf_mono fun δ => ?_
  obtain ⟨θ, _, hθ⟩ := π.weights.support.exists_max_image (P.risk loss δ)
    π.support_weights_nonempty
  refine le_iSup_of_le θ (EReal.coe_le_coe ?_)
  simpa only [avgRisk, iConvexComb_const, add_zero] using
    iConvexComb_le_add π (f := P.risk loss δ) (g := fun _ => P.risk loss δ θ) (c := 0)
      (fun t ht => le_add_of_le_of_nonneg (hθ t ht) le_rfl)

namespace IsGarblingOf

variable {P : Experiment Θ Y} {Q : Experiment Θ Z} {R : Experiment Θ W}

/-- Retaining the signal is a garbling. -/
theorem refl (P : Experiment Θ Y) : P.IsGarblingOf P :=
  ⟨deterministic id, P.postprocess_id⟩

/-- Successive garblings can be implemented with one channel. -/
theorem trans (h : R.IsGarblingOf Q) (g : Q.IsGarblingOf P) : R.IsGarblingOf P := by
  obtain ⟨K, rfl⟩ := g
  obtain ⟨L, rfl⟩ := h
  exact ⟨K.postprocess L, P.postprocess_assoc K L⟩

/-- Every risk vector attainable after garbling was attainable before it.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), §4.3. -/
theorem riskSet_subset (h : Q.IsGarblingOf P) (loss : Θ → A → ℝ) :
    Q.riskSet loss ⊆ P.riskSet loss := by
  obtain ⟨K, rfl⟩ := h
  rintro _ ⟨δ, rfl⟩
  exact ⟨K.postprocess δ, P.risk_postprocess K loss δ⟩

/-- Risk-set inclusion compares the optimum of any criterion on risk vectors. -/
theorem iInf_le {L : Type*} [CompleteSemilatticeInf L] (h : Q.IsGarblingOf P) (loss : Θ → A → ℝ)
    (criterion : (Θ → ℝ) → L) :
    (⨅ δ, criterion (P.risk loss δ)) ≤ ⨅ δ, criterion (Q.risk loss δ) := by
  apply sInf_le_sInf
  rw [Set.range_comp' criterion (Q.risk loss), Set.range_comp' criterion (P.risk loss)]
  exact Set.image_mono (h.riskSet_subset loss)

/-- Garbling cannot lower optimal Bayes risk under any finitely supported prior.

Reference: Yüksel & Başar, *Stochastic Networked Control Systems* (2013), Theorem 4.3.2. -/
theorem bayesRisk_le (h : Q.IsGarblingOf P) (loss : Θ → A → ℝ) (π : StdSimplex ℝ Θ) :
    P.bayesRisk loss π ≤ Q.bayesRisk loss π :=
  h.iInf_le loss fun r => Real.toEReal (π.iConvexComb r)

/-- Garbling cannot lower minimax risk, even without a least favorable prior.

Reference: Polyanskiy & Wu, *Information Theory: From Coding to Learning* (2025), §§28.3.2, 33.7. -/
theorem minimaxRisk_le (h : Q.IsGarblingOf P) (loss : Θ → A → ℝ) :
    P.minimaxRisk loss ≤ Q.minimaxRisk loss :=
  h.iInf_le loss fun r => ⨆ θ, (r θ : EReal)

end IsGarblingOf

end

end GameTheoryLib.Experiment
