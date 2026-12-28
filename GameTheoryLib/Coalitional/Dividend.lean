module

public import GameTheoryLib.Coalitional.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

import GameTheoryLib.MathlibExtras.FinsetInversion
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
# Dividends and unanimity games

The worth of a coalition is the sum of the dividends of its subsets. This determines the
dividends, and an alternating sum computes them. In a unanimity game a coalition is worth one
if it contains a given set of players. With finitely many players, the dividends are the
coefficients of a game in terms of the unanimity games.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N U : Type*}

section Dividend

variable [AddCommGroup U]

/-- The part of the worth of `S` that its proper subsets do not explain. The worth of every
coalition is the sum of the dividends of its subsets (`sum_powerset_dividend`). Hart & Mas-Colell
and Ui instead call `dividend S` divided by the number of members the dividend of `S`.

Reference: Ui, *A Shapley Value Representation of Potential Games* (February 1999 version),
Lemma 3. -/
@[expose]
def dividend (G : CoalitionalGame N U) (S : Finset N) : U :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • G.worth T

variable (G : CoalitionalGame N U)

/-- A coalition is worth the sum of the dividends of its subsets. -/
theorem sum_powerset_dividend (S : Finset N) : ∑ T ∈ S.powerset, G.dividend T = G.worth S :=
  MathlibExtras.sum_powerset_sum_powerset_neg_one_pow G.worth S

@[simp]
theorem dividend_empty : G.dividend ∅ = 0 := by simp [dividend]

variable {G}

/-- The dividends are the only function whose sums over subsets give the worths. -/
theorem eq_dividend {d : Finset N → U} (h : ∀ S, ∑ T ∈ S.powerset, d T = G.worth S) :
    d = G.dividend :=
  MathlibExtras.eq_of_sum_powerset_eq fun S => (h S).trans (G.sum_powerset_dividend S).symm

@[simp]
theorem dividend_add (G H : CoalitionalGame N U) (S : Finset N) :
    (G + H).dividend S = G.dividend S + H.dividend S := by
  simp only [dividend, worth_add, smul_add, Finset.sum_add_distrib]

end Dividend

section Unanimity

variable [DecidableEq N]

/-- The game in which a coalition is worth `1` if it contains `R`, and `0` otherwise. For
`R = ∅` this is the zero game, because the empty coalition is worth nothing.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 19.19, where it is called
the carrier game. -/
@[expose]
def unanimityGame [Zero U] [One U] (R : Finset N) : CoalitionalGame N U where
  worth S := if R.Nonempty ∧ R ⊆ S then 1 else 0
  worth_empty := ite_eq_right fun h => h.1.ne_empty (Finset.subset_empty.mp h.2)

/-- With finitely many players, a game is a combination of unanimity games. Its dividends are
the coefficients.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.20; Ui, *A Shapley Value
Representation of Potential Games* (February 1999 version), Lemma 3. The lemma also states that the
coefficients are unique, which is `eq_dividend`. -/
theorem sum_dividend_smul_unanimityGame [Fintype N] [Ring U] (G : CoalitionalGame N U) :
    ∑ R, G.dividend R • unanimityGame R = G := by
  ext S
  rw [worth_sum, ← G.sum_powerset_dividend S]
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) (fun R hR => ?_) fun R hR => ?_
  · have hRS : ¬ R ⊆ S := by simpa using hR
    simp [unanimityGame, hRS]
  · rcases R.eq_empty_or_nonempty with rfl | hne
    · simp
    · simp [unanimityGame, hne, Finset.mem_powerset.mp hR]

end Unanimity

end

end GameTheoryLib.CoalitionalGame
