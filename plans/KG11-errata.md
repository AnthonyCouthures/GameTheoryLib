# KG11 · Errata and proof notes

These are GameTheoryLib's working notes from the [Lean formalization](5E.md) of Kamenica & Gentzkow,
*Bayesian Persuasion*, American Economic Review 101(6), 2590–2615 (2011). “Proved” refers to the Lean
statement or counterexample. Numbers and pages follow the published article. They were checked in the
text of its PDF, for the introduction, §§I–III and the proofs of Propositions 1 and 2 and Lemma 3. The
online appendix was not read.

The results that the library uses, Proposition 1 and Corollary 2, stand. Corollary 2, and the parts of
Proposition 1 that it needs, are proved for finitely many actions. The equivalence in Proposition 1 for
each single value is not stated in Lean. Lemma 3 and the first two claims of Proposition 2 also stand, but are not in Lean. The
last claim of Proposition 2 needs a stronger assumption on the actions.

| Finding | Published article | Status |
|---|---|---|
| [When the sender benefits](#when-the-sender-benefits) | Introduction, p. 2593 | Missing condition, counterexample proved |
| [Two equal actions](#two-equal-actions) | Model, p. 2594, and proof of Proposition 2, p. 2611 | Assumption too weak, not in Lean |
| [Beliefs with two best actions](#beliefs-with-two-best-actions) | After Proposition 2, p. 2601, and proof, p. 2611 | Wrong reason and small gap, not in Lean |
| [Size of the change](#size-of-the-change) | Proof of Lemma 3, p. 2613 | Missing condition, not in Lean |
| [Concave best actions](#concave-best-actions) | After Remark 1, p. 2600 | Missing condition, not in Lean |
| [Upper bound by the expected state](#upper-bound-by-the-expected-state) | Example, p. 2604 | Wrong set of actions, not in Lean |

## When the sender benefits

The introduction says that the sender benefits from persuasion whenever the receiver has finitely many
actions and there is some information that the sender would share. This needs one more condition: the
receiver strictly prefers their action at the prior. Proposition 2 has it, and the introduction mentions
it one page earlier (p. 2592). The proposition also says that the condition holds generically. So only the
summary on p. 2593 is too short.

In [UnsharedNews.lean](../GameTheoryLib/Examples/Information/UnsharedNews.lean), the receiver is indifferent
between two actions at the prior. There is information that the sender would share
(`exists_lt_senderValue`), but no experiment gives them more than no experiment
(`expectedSenderPayoff_le_senderValue`). Every action is the only best one for some belief
(`exists_forall_lt`), as the proof of Proposition 2 assumes (p. 2611).

## Two equal actions

The model assumes that every action is a best one for some belief (p. 2594). The proof of Proposition 2
uses more: every action is the *only* best one for some belief (p. 2611). The weaker assumption is not
enough for the last claim of the proposition, that with finitely many actions the receiver's preference
is strict at the prior generically. If two actions always give the receiver the same payoff, they are
both optimal or both not optimal at every belief. With no other actions, the preference is never strict.
The repair is to make the stronger assumption in the model.

## Beliefs with two best actions

The text after Proposition 2 says that the receiver is indifferent between two actions only at finitely
many beliefs. This holds for two states. With $n\ge3$ states, these beliefs can form a set of dimension
$n-2$, for example $\mu(\omega_1)=\mu(\omega_2)$.

The proof shows that the set has measure zero in $\mathbb R^n$. But the set $\Delta(\Omega)$ of all beliefs
also has measure zero in $\mathbb R^n$, so its own measure of dimension $n-1$ is needed. The repair is short.
For two actions, let $\beta(\omega)$ be the difference of the payoffs in the state $\omega$. With the
stronger assumption above, the proof finds a state with $\beta(\omega)\ne0$. The belief that is certain of this state is not in the hyperplane
$\langle\beta,\mu\rangle=0$. So this hyperplane does not contain $\Delta(\Omega)$ and meets it in a set of
measure zero.

## Size of the change

The proof of Lemma 3 moves weight from $\mu_l$ and $\mu_r$ to $\mu_m$ and allows every
$\varepsilon\in(0,1)$. The new weight of $\mu_r$ is $\tau(\mu_r)-(1-\gamma)\varepsilon\tau(\mu_l)$, and it
can be negative. For $\tau(\mu_l)=0.8$, $\tau(\mu_r)=0.1$, $\gamma=0.5$ and $\varepsilon=0.5$ it is
$-0.1$. Choose $\varepsilon$ small enough. The rest of the proof does not change.

## Concave best actions

Let the sender's payoff $v(a)$ not depend on the state, and let $\hat a(\mu)$ be the receiver's action at the
belief $\mu$. The text says that the sender does not benefit if $\hat a$ and $v$ are concave, and that they
benefit if both are convex and one of them is not concave. Then $v(\hat a(\mu))$ would have to be concave
or convex. This needs $v$ to be nondecreasing.

For example, take two states 0 and 1, actions in $[0,1]$, and the receiver's payoffs $a-a^3/3$ in state 1 and
$-a^3/3$ in state 0. If $\mu$ is the probability of state 1, the best action is $\hat a(\mu)=\sqrt\mu$. For
$v(a)=-a$, both functions are concave. But $v(\hat a(\mu))=-\sqrt\mu$ is strictly convex, so the sender
benefits at every prior except 0 and 1.

## Upper bound by the expected state

The example has $A=[0,1]$, the states $-1,0,1$, the receiver's payoff $-(a-\omega)^2$ and the sender's payoff
$a^2$. It says that the sender's payoff at a belief is $(\mathbb E\omega)^2$. But the best action in $[0,1]$
is $\max(0,\mathbb E\omega)$, so a negative expected state gives 0. The example works for $A=[-1,1]$.

## Author follow-up

No correspondence is recorded.
