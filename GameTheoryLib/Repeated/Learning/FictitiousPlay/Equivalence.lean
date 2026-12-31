module

public import GameTheoryLib.NormalForm.BestResponseEquivalence
public import GameTheoryLib.Repeated.Learning.FictitiousPlay.Basic

/-!
# Fictitious play under mixed best-response equivalence

Best-response equivalence preserves the possible plays and, in finite games,
their convergence in beliefs.
-/

namespace GameTheoryLib.StrategicGame

public section

variable {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}

/-- Mixed best-response equivalence preserves fictitious play processes. -/
theorem IsMixedBestResponseEquiv.isFictitiousPlay_iff {s : ℕ → G.Profile} {v : G.Profile → N → ℝ}
    (h : G.IsMixedBestResponseEquiv v) :
    G.IsFictitiousPlay s ↔ (G.withPayoff v).IsFictitiousPlay s :=
  forall₂_congr fun t i => h (G.beliefs s t) i (.single (s (t + 1) i))

variable [∀ i, Finite (G.strategy i)] {s : ℕ → G.Profile}

/-- Mixed best-response equivalence preserves convergence in beliefs. -/
theorem IsMixedBestResponseEquiv.convergesInBeliefs_iff {v : G.Profile → N → ℝ}
    (h : G.IsMixedBestResponseEquiv v) :
    G.ConvergesInBeliefs s ↔ (G.withPayoff v).ConvergesInBeliefs s := by
  have hsymm : (G.withPayoff v).IsMixedBestResponseEquiv G.payoff := fun μ i q => (h μ i q).symm
  constructor
  · intro hG ε hε
    obtain ⟨δ, hδ, htr⟩ := hsymm.exists_isApproxNashEquilibrium hε
    filter_upwards [hG δ hδ] with t ht
    exact htr _ ht
  · intro hv ε hε
    obtain ⟨δ, hδ, htr⟩ := h.exists_isApproxNashEquilibrium hε
    filter_upwards [hv δ hδ] with t ht
    exact htr _ ht

/-- Mixed best-response equivalence preserves the fictitious play property.

Reference: Monderer & Shapley, *Fictitious Play Property for Games with Identical
Interests* (1996), §1, p. 263. -/
theorem IsMixedBestResponseEquiv.hasFictitiousPlayProperty_iff {v : G.Profile → N → ℝ}
    (h : G.IsMixedBestResponseEquiv v) :
    G.HasFictitiousPlayProperty ↔ (G.withPayoff v).HasFictitiousPlayProperty :=
  forall_congr' fun _ => imp_congr h.isFictitiousPlay_iff h.convergesInBeliefs_iff

end

end GameTheoryLib.StrategicGame
