module

public import GameTheoryLib.NormalForm.Decomposition.Hodge
public import GameTheoryLib.NormalForm.Pareto

/-!
# Nonstrategic shifts and Pareto optimality

Subtracting each player's best payoff against the current opponents
gives the negative of that player's regret. This realizes the conclusions
of [CMOP11-arXiv] §5.3 with a single shift, including when a fiber contains
no equilibrium. A pure equilibrium is needed for exact coincidence.
-/

namespace GameTheoryLib.PayoffSpace

public section

variable {N : Type*} (A : N → Type*) [DecidableEq N] [∀ i, Fintype (A i)]

/-- Subtract each player's best attainable payoff against the same opponents.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (arXiv v2, 2010), §5.3, Lemma 5.4. -/
@[expose] noncomputable def negativeRegret (u : PayoffSpace A ℝ) : PayoffSpace A ℝ :=
  ofFun fun p i => u p i - Finset.univ.sup' ⟨p i, Finset.mem_univ _⟩
    (fun a => u (Function.update p i a) i)

/-- The subtracted maximum depends only on the opponents. -/
theorem payoffDiff_negativeRegret (u : PayoffSpace A ℝ) :
    payoffDiff A (negativeRegret A u) = payoffDiff A u := by
  ext p i a
  simp only [payoffDiff_apply, negativeRegret, ofFun_apply, Function.update_idem,
    sub_sub_sub_cancel_right]

/-- Keeping the current action is feasible, so negative regret is nonpositive. -/
theorem negativeRegret_nonpos (u : PayoffSpace A ℝ) (p : ∀ i, A i) (i : N) :
    negativeRegret A u p i ≤ 0 := by
  apply sub_nonpos.mpr
  simpa only [Function.update_eq_self] using Finset.le_sup'
    (fun a => u (Function.update p i a) i) (Finset.mem_univ (p i))

/-- The shifted payoffs all vanish exactly at the original pure equilibria.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (arXiv v2, 2010), Lemma 5.4(ii). -/
theorem negativeRegret_eq_zero_iff (u : PayoffSpace A ℝ) (p : ∀ i, A i) :
    (∀ i, negativeRegret A u p i = 0) ↔ (StrategicGame.ofPayoff A u).IsNashEquilibrium p := by
  refine forall_congr' fun i => ?_
  rw [← (negativeRegret_nonpos A u p i).ge_iff_eq, negativeRegret, ofFun_apply, sub_nonneg]
  constructor
  · intro h a
    exact (Finset.le_sup' (fun b => u (Function.update p i b) i) (Finset.mem_univ a)).trans h
  · intro h
    exact Finset.sup'_le _ _ fun a _ => h a

/-- Every pure equilibrium is Pareto optimal after the shift. This inclusion
also holds in games without a pure equilibrium.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), footnote 7. -/
theorem isParetoOptimal_negativeRegret_of_isNashEquilibrium {u : PayoffSpace A ℝ}
    {p : ∀ i, A i} (hp : (StrategicGame.ofPayoff A u).IsNashEquilibrium p) :
    (StrategicGame.ofPayoff A (negativeRegret A u)).IsParetoOptimal p := by
  rintro q ⟨-, i, hi⟩
  exact hi.not_ge ((negativeRegret_nonpos A u q i).trans_eq
    (((negativeRegret_eq_zero_iff A u p).mpr hp i).symm))

/-- When one pure equilibrium exists it dominates every nonequilibrium in
the shifted game, giving exact coincidence.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (arXiv v2, 2010), Theorem 5.9 with a pure NE. -/
theorem isParetoOptimal_negativeRegret_iff {u : PayoffSpace A ℝ}
    (hne : ∃ q, (StrategicGame.ofPayoff A u).IsNashEquilibrium q) (p : ∀ i, A i) :
    (StrategicGame.ofPayoff A (negativeRegret A u)).IsParetoOptimal p ↔
      (StrategicGame.ofPayoff A u).IsNashEquilibrium p := by
  refine ⟨fun hp => ?_, isParetoOptimal_negativeRegret_of_isNashEquilibrium A⟩
  obtain ⟨q, hq⟩ := hne
  have hz := (negativeRegret_eq_zero_iff A u q).mpr hq
  have hw (i : N) := (negativeRegret_nonpos A u p i).trans_eq (hz i).symm
  apply (negativeRegret_eq_zero_iff A u p).mp
  intro i
  exact (le_antisymm (hw i) (le_of_not_gt fun h => hp q ⟨hw, i, h⟩)).trans (hz i)

variable [Fintype N]

/-- Equality of payoff differences means exactly that both strategic Hodge
components agree. -/
theorem payoffDiff_eq_iff_components_eq (u v : PayoffSpace A ℝ) :
    payoffDiff A u = payoffDiff A v ↔
      potentialComponent A u = potentialComponent A v ∧
      harmonicComponent A u = harmonicComponent A v := by
  constructor
  · intro h
    have hn : u - v ∈ nonStrategicSubspace A := by
      change payoffDiff A (u - v) = 0
      rw [map_sub, h, sub_self]
    rw [← sub_eq_zero, ← map_sub, potentialComponent_eq_zero_iff,
      ← sub_eq_zero (a := harmonicComponent A u), ← map_sub, harmonicComponent_eq_zero_iff,
      harmonicSubspace_eq_sup, potentialSubspace_eq_sup]
    exact ⟨Submodule.mem_sup_right hn, Submodule.mem_sup_right hn⟩
  · rintro ⟨hp, hh⟩
    rw [← payoffDiff_strategic_eq A u, hp, hh, payoffDiff_strategic_eq]

/-- The shift leaves both strategic components intact.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (arXiv v2, 2010), Lemma 5.4(i). -/
theorem negativeRegret_components (u : PayoffSpace A ℝ) :
    potentialComponent A (negativeRegret A u) = potentialComponent A u ∧
      harmonicComponent A (negativeRegret A u) = harmonicComponent A u :=
  (payoffDiff_eq_iff_components_eq A _ _).mp (payoffDiff_negativeRegret A u)

omit [Fintype N] [∀ i, Fintype (A i)] in
/-- On a nonempty finite profile space, a nonstrategic shift can align the
pure Nash and Pareto sets exactly if and only if a pure equilibrium exists.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (arXiv v2, 2010), corrected Theorem 5.9. -/
theorem exists_pareto_iff_nash_iff [Finite N] [∀ i, Finite (A i)] [Nonempty (∀ i, A i)]
    (u : PayoffSpace A ℝ) :
    (∃ v, payoffDiff A v = payoffDiff A u ∧ ∀ p,
      (StrategicGame.ofPayoff A v).IsParetoOptimal p ↔
        (StrategicGame.ofPayoff A v).IsNashEquilibrium p) ↔
      ∃ p, (StrategicGame.ofPayoff A u).IsNashEquilibrium p := by
  let := Fintype.ofFinite N
  let : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite (A i)
  constructor
  · rintro ⟨v, hd, he⟩
    obtain ⟨p, hp⟩ := (StrategicGame.ofPayoff A v).exists_isParetoOptimal
    exact ⟨p, (isNashEquilibrium_iff_of_payoffDiff_eq A hd p).mp ((he p).mp hp)⟩
  · intro h
    have hd := payoffDiff_negativeRegret A u
    exact ⟨_, hd, fun p => (isParetoOptimal_negativeRegret_iff A h p).trans
      (isNashEquilibrium_iff_of_payoffDiff_eq A hd p).symm⟩

end

end GameTheoryLib.PayoffSpace
