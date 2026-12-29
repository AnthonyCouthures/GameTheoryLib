module

public import GameTheoryLib.Repeated.Discounted.SelfGeneration

import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Simple strategies and optimal penal codes

A player who changes action alone starts their own punishment path tomorrow,
even if already being punished. One code of worst equilibrium paths suffices
for every equilibrium outcome.
-/

namespace GameTheoryLib.RepeatedGame

public section

variable {N : Type*} (G : RepeatedGame N)

/-- Payoff from date `t` onward, restarting discounting at that date. -/
@[expose] noncomputable def tailPayoff (y : ℕ → G.stage.Profile) (t : ℕ) :=
  G.pathPayoff G.discount (fun k => y (t + k))

@[simp]
theorem tailPayoff_zero (y : ℕ → G.stage.Profile) :
    G.tailPayoff y 0 = G.pathPayoff G.discount y := by simp [tailPayoff]

variable (y : ℕ → G.stage.Profile) (p : N → ℕ → G.stage.Profile)

/-- The main path has label `none`. Punishment paths have label `some i`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 2.6.1. -/
@[expose] noncomputable def simpleAutomaton : G.Automaton (Option N × ℕ) where
  output z := z.1.elim y p z.2
  step z b := G.respond (z.1.elim y p z.2) b (z.1, z.2 + 1) (fun i => (some i, 0))

/-- Follow `y`, restarting `p i` after any unilateral change by player `i`. -/
@[expose] noncomputable def simpleProfile : G.Profile :=
  (G.simpleAutomaton y p).profile (none, 0)

private theorem outcome_simpleAutomaton (j : Option N) (t : ℕ) :
    G.outcome ((G.simpleAutomaton y p).profile (j, t)) = fun k => j.elim y p (t + k) := by
  let A := G.simpleAutomaton y p
  have hr (k : ℕ) : A.run (j, t) k = (j, t + k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Automaton.run, ih]
      simp [A, simpleAutomaton, Nat.add_assoc]
  funext k
  rw [A.outcome_profile, hr]
  rfl

@[simp]
theorem outcome_simpleProfile : G.outcome (G.simpleProfile y p) = y := by
  simp [simpleProfile, outcome_simpleAutomaton]

variable [DecidableEq N]

/-- Only accessible dates and actual changes of action require checks. A
singleton action set, for instance, cannot trigger its own punishment.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 2.6.1. -/
theorem isSubgamePerfect_simpleProfile_iff (hb : ∀ i, G.BoundedPayoff i) :
    G.IsSubgamePerfect (G.simpleProfile y p) ↔
      ∀ (j : Option N) (t : ℕ), (G.simpleAutomaton y p).Accessible (none, 0) (j, t) →
        ∀ i (x : G.stage.strategy i), x ≠ j.elim y p t i →
          (1 - G.discount) * G.stage.payoff (StrategicGame.deviate (j.elim y p t) i x) i +
            G.discount * G.pathPayoff G.discount (p i) i ≤ G.tailPayoff (j.elim y p) t i := by
  let A := G.simpleAutomaton y p
  have he (j : Option N) (t : ℕ) (i : N) (x : G.stage.strategy i)
      (hx : x ≠ j.elim y p t i) :
      A.step (j, t) (StrategicGame.deviate (A.output (j, t)) i x) = (some i, 0) := by
    simp only [A, simpleAutomaton, G.respond_deviate _ _ _ hx]
  have hv (j : Option N) (t : ℕ) :
      G.payoffAt G.discount (A.profile (j, t)) = G.tailPayoff (j.elim y p) t := by
    unfold payoffAt
    rw [outcome_simpleAutomaton]
    rfl
  rw [simpleProfile, A.isSubgamePerfect_iff _ hb]
  constructor
  · intro h j t hz i x hx
    have H := h (j, t) hz i x
    dsimp only at H
    rw [he j t i x hx, hv, hv, tailPayoff_zero] at H
    exact H
  · rintro h ⟨j, t⟩ hz i x
    dsimp only
    by_cases hx : x = A.output (j, t) i
    · subst x
      rw [StrategicGame.deviate_eq_self]
      have h := G.payoffAt_eq G.discount_nonneg G.discount_lt_one (hb i) (A.profile (j, t))
      change _ = (1 - _) * G.stage.payoff (A.output (j, t)) i +
        _ * G.payoffAt _ (G.after _ (A.output (j, t))) i at h
      rw [A.after_profile] at h
      exact h.ge
    rw [he j t i x hx, hv, hv, tailPayoff_zero]
    exact h j t hz i x hx

/-- All dates of path `y` deter deviations priced at the starts of the paths `p`.
Including the prescribed action gives a convenient sufficient condition. -/
@[expose] def Deters : Prop :=
  ∀ t i (x : G.stage.strategy i),
    (1 - G.discount) * G.stage.payoff (StrategicGame.deviate (y t) i x) i +
      G.discount * G.pathPayoff G.discount (p i) i ≤ G.tailPayoff y t i

/-- The uniform penal-code test implies subgame perfection. -/
theorem isSubgamePerfect_simpleProfile (hb : ∀ i, G.BoundedPayoff i)
    (hy : G.Deters y p) (hp : ∀ i, G.Deters (p i) p) :
    G.IsSubgamePerfect (G.simpleProfile y p) := by
  apply (G.isSubgamePerfect_simpleProfile_iff y p hb).mpr
  rintro (_ | j) t _ i x _
  · exact hy t i x
  · exact hp j t i x

/-- A penal code that is credible on every punishment path and gives each
deviator the least equilibrium payoff available to them.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 2.6.2. -/
@[expose] def IsOptimalPenalCode : Prop :=
  (∀ i, G.IsSubgamePerfect (G.simpleProfile (p i) p)) ∧
  ∀ i, ∀ v ∈ G.spePayoffs, G.pathPayoff G.discount (p i) i ≤ v i

variable {G y p}

/-- Every tail of a perfect outcome is itself a perfect outcome. -/
theorem IsSubgamePerfect.tail {σ : G.Profile} (h : G.IsSubgamePerfect σ) (t : ℕ) :
    ∃ τ, G.IsSubgamePerfect τ ∧ G.outcome τ = fun n => G.outcome σ (t + n) := by
  induction t with
  | zero => exact ⟨σ, h, by simp⟩
  | succ t ih =>
    obtain ⟨τ, hτ, he⟩ := ih
    refine ⟨_, hτ.after (G.outcome τ 0), ?_⟩
    funext n
    rw [← outcome_succ, he, Nat.succ_add]
    rfl

private theorem deters_of_worst (hb : ∀ i, G.BoundedPayoff i)
    (hp : ∀ i, ∀ v ∈ G.spePayoffs, G.pathPayoff G.discount (p i) i ≤ v i)
    {σ : G.Profile} (h : G.IsSubgamePerfect σ) : G.Deters (G.outcome σ) p := by
  intro t i x
  obtain ⟨τ, hτ, he⟩ := h.tail t
  have hd := (G.isSubgamePerfect_iff_noOneShotGain hb τ).mp hτ i 0 Fin.elim0 x
  simp only [continuation_snoc, continuation_empty] at hd
  let b := StrategicGame.deviate (G.outcome τ 0) i x
  have hh := hp i _ ⟨_, hτ.after b, rfl⟩
  have H := le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh G.discount_nonneg)) hd
  have ha : G.action τ Fin.elim0 = G.outcome σ t := congrFun he 0
  rw [ha, payoffAt, he] at H
  exact H

/-- Taking worst SPE outcomes yields an optimal code, without any further
assumption on the action spaces.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 2.6.1(1). -/
theorem isOptimalPenalCode_of_worst (hb : ∀ i, G.BoundedPayoff i)
    (hs : ∀ i, ∃ σ, G.IsSubgamePerfect σ ∧ G.outcome σ = p i)
    (hp : ∀ i, ∀ v ∈ G.spePayoffs, G.pathPayoff G.discount (p i) i ≤ v i) :
    G.IsOptimalPenalCode p := by
  have hd (i : N) : G.Deters (p i) p := by
    obtain ⟨σ, hσ, he⟩ := hs i
    rw [← he]
    exact deters_of_worst hb hp hσ
  exact ⟨fun i => G.isSubgamePerfect_simpleProfile _ p hb (hd i) hd, hp⟩

/-- Abreu's optimal penal codes exist whenever the compact continuous game
has at least one pure SPE.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 2.6.1. -/
theorem exists_isOptimalPenalCode [∀ i, TopologicalSpace (G.stage.strategy i)]
    [∀ i, CompactSpace (G.stage.strategy i)] (hc : Continuous G.stage.payoff)
    (hne : G.spePayoffs.Nonempty) : ∃ p, G.IsOptimalPenalCode p := by
  choose v hv hmin using fun i : N =>
    (G.isCompact_spePayoffs hc).exists_isMinOn hne (continuous_apply i).continuousOn
  choose σ hσ he using fun i =>
    show ∃ σ, G.IsSubgamePerfect σ ∧ G.payoffAt G.discount σ = v i from hv i
  refine ⟨fun i => G.outcome (σ i), isOptimalPenalCode_of_worst
    (G.stage.boundedPayoff_of_continuous hc) (fun i => ⟨σ i, hσ i, rfl⟩) ?_⟩
  intro i w hw
  change G.payoffAt G.discount (σ i) i ≤ _
  rw [he]
  exact hmin i hw

/-- With optimal punishments the all-actions inequality is also necessary.
It suffices to check the main path, since the code is already credible.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 2.6.1. -/
theorem IsOptimalPenalCode.simpleProfile_iff_deters (hp : G.IsOptimalPenalCode p)
    (hb : ∀ i, G.BoundedPayoff i) (y : ℕ → G.stage.Profile) :
    G.IsSubgamePerfect (G.simpleProfile y p) ↔ G.Deters y p := by
  constructor
  · intro hs
    simpa only [outcome_simpleProfile] using deters_of_worst hb hp.2 hs
  · intro hd
    apply G.isSubgamePerfect_simpleProfile y p hb hd
    intro i
    simpa only [outcome_simpleProfile] using deters_of_worst hb hp.2 (hp.1 i)

/-- One fixed optimal code supports precisely the paths of all pure SPEs.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 2.6.1(2). -/
theorem IsOptimalPenalCode.supports_iff (hp : G.IsOptimalPenalCode p)
    (hb : ∀ i, G.BoundedPayoff i) (y : ℕ → G.stage.Profile) :
    G.IsSubgamePerfect (G.simpleProfile y p) ↔
      ∃ σ, G.IsSubgamePerfect σ ∧ G.outcome σ = y := by
  refine ⟨fun h => ⟨_, h, G.outcome_simpleProfile y p⟩, ?_⟩
  rintro ⟨σ, hσ, rfl⟩
  exact (hp.simpleProfile_iff_deters hb _).mpr (deters_of_worst hb hp.2 hσ)

/-- In a compact continuous game, restricting to simple profiles preserves
the set of equilibrium outcomes, including the empty set.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 2.6.1(2). -/
theorem exists_simpleProfile_iff [∀ i, TopologicalSpace (G.stage.strategy i)]
    [∀ i, CompactSpace (G.stage.strategy i)] (hc : Continuous G.stage.payoff)
    (y : ℕ → G.stage.Profile) :
    (∃ p, G.IsSubgamePerfect (G.simpleProfile y p)) ↔
      ∃ σ, G.IsSubgamePerfect σ ∧ G.outcome σ = y := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨_, hp, G.outcome_simpleProfile y p⟩
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨p, hp⟩ := exists_isOptimalPenalCode (G := G) hc ⟨_, σ, hσ, rfl⟩
    exact ⟨p, (hp.supports_iff (G.stage.boundedPayoff_of_continuous hc) _).mpr ⟨σ, hσ, rfl⟩⟩

end

end GameTheoryLib.RepeatedGame
