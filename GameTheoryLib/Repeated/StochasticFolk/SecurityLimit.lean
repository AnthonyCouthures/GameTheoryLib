module

public import GameTheoryLib.Repeated.StochasticFolk.Patience

import GameTheoryLib.MathlibExtras.MarkovLimit
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Limits of stationary payoffs and pure minmax values

Stationary strategies induce finite Markov chains. Although pure minmax
ranges over all histories, stationary coalition moves and responses suffice
at each discount. There are finitely many of them, so their convergence
is uniform over all these choices.
-/

namespace GameTheoryLib.StochasticGame

public section

open Filter MathlibExtras
open scoped Topology

variable {N S : Type*} {A : N → Type*} (G : StochasticGame N S A)
  [Finite N] [Finite S] [∀ i, Finite (A i)]

/-- A fixed stationary profile has normalized limiting payoffs, possibly
different at each initial state. -/
theorem exists_tendsto_purePolicy (a : S → ∀ i, A i) (i : N) :
    ∃ g : S → ℝ, ∀ s, Tendsto (fun d => (G.withDiscount d).pureValue (purePolicy a) s i)
      atTop (𝓝 (g s)) := by
  let P (s : S) := G.transition s (a s)
  let f (s : S) := G.payoff s (a s) i
  obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
  obtain ⟨g, hg⟩ := exists_tendsto_markovAverage P tendsto_discount (fun d => d.2) f
  refine ⟨g, fun s => (hg s).congr (fun d => ?_)⟩
  exact ((G.withDiscount d).pureValue_eq_of_backup a i (markovAverage P d.val f)
    (markovAverage_eq d.2.1 d.2.2 (fun y => hb y (a y) i)) s).symm

variable [DecidableEq N] [∀ i, Nonempty (A i)]

/-- At each discount one stationary coalition policy bounds all stationary
responses from above, and against any stationary coalition policy some
stationary response reaches the minmax from every state. -/
theorem stationary_minmax_bounds (i : N) :
    let U := fun (a : S → ∀ j, A j) (x : S → A i) s =>
      G.pureValue (purePolicy (fun y => Function.update (a y) i (x y))) s i
    (∃ a, ∀ x, U a x ≤ G.pureMinmax i) ∧ ∀ b, ∃ x, G.pureMinmax i ≤ U b x := by
  obtain ⟨a, ha⟩ := G.exists_securityPolicy i
  constructor
  · refine ⟨a, fun x => G.le_of_backup _ _ i (fun s => Function.update (a s) i (x s))
      (fun s => (G.purePolicy_eq _ s i).le) (fun s => (ha s).2.1 (x s))⟩
  · intro b
    choose x hx using fun s => (ha s).2.2 (b s)
    exact ⟨x, G.le_of_backup _ _ i (fun s => Function.update (b s) i (x s))
      hx (fun s => (G.purePolicy_eq _ s i).ge)⟩

/-- Statewise limiting pure security level.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (5.7.2). -/
@[expose] noncomputable def limitingMinmax (i : N) (s : S) : ℝ :=
  limUnder atTop fun d => (G.withDiscount d).pureMinmax i s

/-- The statewise minmax over unrestricted pure strategies converges as
the players grow patient. No communication hypothesis is necessary.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 196. -/
theorem tendsto_pureMinmax (i : N) (s : S) :
    Tendsto (fun d => (G.withDiscount d).pureMinmax i s) atTop (𝓝 (G.limitingMinmax i s)) := by
  let p (a : S → ∀ j, A j) (x : S → A i) := fun y => Function.update (a y) i (x y)
  choose g hg using fun a x => G.exists_tendsto_purePolicy (p a x) i
  choose r hr using fun a => Finite.exists_max (fun x => g a x s)
  obtain ⟨b, hb⟩ := Finite.exists_min (fun a => g a (r a) s)
  refine tendsto_nhds_limUnder ⟨g b (r b) s, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have he : ∀ᶠ d : Discount in atTop, ∀ a x,
      |(G.withDiscount d).pureValue (purePolicy (p a x)) s i - g a x s| < ε :=
    eventually_all.mpr fun a => eventually_all.mpr fun x => by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hg a x s) ε hε
  filter_upwards [he] with d hd
  obtain ⟨⟨a, ha⟩, h⟩ := (G.withDiscount d).stationary_minmax_bounds i
  obtain ⟨x, hx⟩ := h b
  rw [Real.dist_eq, abs_lt]
  constructor
  · have hl := (abs_lt.mp (hd a (r a))).1
    unfold p at hl
    linarith only [ha (r a) s, hb a, hl]
  · have hu := (abs_lt.mp (hd b x)).2
    unfold p at hu
    linarith only [hx s, hr b x, hu]

end

end GameTheoryLib.StochasticGame
