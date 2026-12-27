# Bon63 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](8.md#8e-balanced-games) of
Bondareva, *Several Applications of Linear Programming Methods to the Theory of
Cooperative Games*, Problemy Kibernetiki 10, 119–139 (1963, in Russian).
“Proved” refers to the Lean statement or counterexample. Numbers and pages
follow the English translation by Eugene Wesley in *Selected Russian Papers on Game
Theory 1959–1965* (Econometric Research Program, Princeton University, 1968). They
were checked visually, for §§1 and 2 only. The Russian original was not
compared, so these points may come from the translation.

Theorem 2.1 stands. In Lean, the condition is for coverings by all coalitions, and in the source only for
coalitions with a positive worth or with one player. The points below are not in Lean.

| Finding | English translation | Status |
|---|---|---|
| [Coalition of all players](#coalition-of-all-players) | Theorem 2.2, p. 90, and Theorem 2.3, p. 92 | Missing restriction |
| [Direction of the linear program](#direction-of-the-linear-program) | Note after Theorem 2.2, p. 91 | Misprint |
| [Zero vectors](#zero-vectors) | Lemma 2.1, p. 86 | Missing hypothesis |
| [Dimension and number](#dimension-and-number) | Lemma 1.4, p. 85, and proof of Theorem 2.1, p. 90 | Misprints |

## Coalition of all players

Theorem 2.2 says that the core has the largest possible dimension if and only if
$\sum_j\lambda_jv(S_j)<1$ for all reduced coverings. The coverings use the coalitions with a positive
worth and those with one player (p. 82). The set $I_n$ of all players is worth 1, so it is one of them,
and it covers the players alone. This covering gives $\sum_j\lambda_jv(S_j)=1$, so the condition would
never hold. The theorem needs coverings by coalitions other than $I_n$. Theorem 2.1 is not affected,
because equality is allowed there.

Theorem 2.3 has the same problem. It says that the dimension of the core is less than $n-1$ if and only
if $\sum_j\lambda_jv(S_j)=1$ for some reduced covering. The covering by $I_n$ alone always satisfies this.
The theorem also prints "core" where a covering is meant.

## Direction of the linear program

The note asks to minimize $\sum_j\lambda_jv(S_j)$ over the coverings and to compare the optimal value
with 1. It should say maximize. In the majority game with three players, the coalitions with one player
give the minimum 0, but the core is empty
([Majority.lean](../GameTheoryLib/Examples/Coalitional/Majority.lean)).

## Zero vectors

Lemma 2.1 is stated for vectors $A_j$ with nonnegative entries. They must also be different from zero.
For one variable, $A_1=0$ and $v_1=1$, the system asks for $0\ge1$ and has no solution. But no
$\lambda_1$ satisfies $\lambda_1A_1=1$, so the condition of the lemma holds. The vectors of nonempty
coalitions are not zero, so the theorems are not affected.

## Dimension and number

Lemma 1.4 regards a covering $(\lambda_1,\dots,\lambda_m)$ as a point of a space of dimension $n$. The
dimension is $m$. The proof of Theorem 2.1 cites Lemma 1.5 for the convexity of the set of coverings.
This is Lemma 1.4.

The definition of domination on p. 81 does not say that the coalition $S$ is not empty. The empty
coalition would let every imputation dominate every other.

## Author follow-up

No correspondence is recorded.
