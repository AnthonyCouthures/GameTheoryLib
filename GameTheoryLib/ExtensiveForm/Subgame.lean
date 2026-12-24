module

public import GameTheoryLib.ExtensiveForm.NormalForm
public import GameTheoryLib.ExtensiveForm.PerfectRecall

/-!
# Subgames and pure subgame perfection

An edge path distinguishes occurrences even when two continuations are
identical. A subgame keeps whole information sets. Players maximize expected
payoffs using their original plans, whose unused coordinates do not affect
continuation payoffs.
-/

namespace GameTheoryLib

@[expose] public section

universe u v w

variable {N : Type u} {I : InformationSets.{u, v, w} N}

namespace GameTree

/-- A path from a tree to a particular occurrence of a subtree. -/
inductive Path : GameTree I → GameTree I → Type (max u v (w + 1)) where
  /-- Stay at the current root. -/
  | root {t} : Path t t
  /-- Follow a draw, including a draw of probability zero. -/
  | chance {B : Type w} [finite : Finite B] {p : Convexity.StdSimplex ℝ B} {next : B → GameTree I}
      {r} (b : B) (tail : Path (next b) r) : Path (.chance p next) r
  /-- Follow the indicated action, whether played or not. -/
  | decision {i : N} {h : I.label i} {next : I.action i h → GameTree I}
      {r} (a : I.action i h) (tail : Path (next a) r) : Path (.decision i h next) r

variable {t r : GameTree I}

/-- An information set met below a path also occurs in the original tree. -/
theorem Path.occurs (p : Path t r) {k : Σ i, I.label i} (hk : r.Occurs k) : t.Occurs k := by
  induction p with
  | root => exact hk
  | chance b _ ih => exact ⟨b, ih hk⟩
  | decision a _ ih => exact Or.inr ⟨a, ih hk⟩

/-- An information set of the selected subtree cannot occur in any sibling. -/
def Isolated {B : Type*} (next : B → GameTree I) (a : B) (r : GameTree I) : Prop :=
  ∀ ⦃k⦄, r.Occurs k → ∀ ⦃b⦄, (next b).Occurs k → b = a

/-- A subgame retains whole information sets. At each step the labels of
the final subtree must be absent from the skipped siblings and the parent.
The whole game and terminal continuations are included.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §7.1. -/
def Path.IsSubgame : {t r : GameTree I} → Path t r → Prop
  | _, _, .root => True
  | _, r, .chance (finite := _) (next := next) b p => p.IsSubgame ∧ Isolated next b r
  | _, r, .decision (i := i) (h := h) (next := next) a p =>
      p.IsSubgame ∧ ¬r.Occurs ⟨i, h⟩ ∧ Isolated next a r

/-- A proper subgame has a nonempty path from the initial root. -/
def Path.IsProperSubgame : {t r : GameTree I} → Path t r → Prop
  | _, _, .root => False
  | _, _, p@(.chance (finite := _) _ _) => p.IsSubgame
  | _, _, p@(.decision _ _) => p.IsSubgame

/-- Each label occurs in at most one child. -/
def Separate {B : Type*} (next : B → GameTree I) : Prop :=
  ∀ a, Isolated next a (next a)

/-- Each decision label occurs at most once in the entire tree. This
excludes both recurrence along a path and pooling across branches.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §3.6. -/
def PerfectInformation : GameTree I → Prop
  | .terminal _ => True
  | .chance (finite := _) _ next => Separate next ∧ ∀ b, (next b).PerfectInformation
  | .decision i h next => Separate next ∧ ∀ a,
      ¬(next a).Occurs ⟨i, h⟩ ∧ (next a).PerfectInformation

/-- Perfect information passes to every subtree. -/
theorem PerfectInformation.subtree (ht : t.PerfectInformation) (p : Path t r) :
    r.PerfectInformation := by
  induction p with
  | root => exact ht
  | chance b _ ih => exact ih (ht.2 b)
  | decision a _ ih => exact ih (ht.2 a).2

/-- With singleton information sets every path determines a subgame. -/
theorem PerfectInformation.isSubgame (ht : t.PerfectInformation) (p : Path t r) :
    p.IsSubgame := by
  induction p with
  | root => trivial
  | chance b p ih =>
    exact ⟨ih (ht.2 b), fun _ hk => ht.1 b (p.occurs hk)⟩
  | decision a p ih =>
    exact ⟨ih (ht.2 a).2, fun hk => (ht.2 a).1 (p.occurs hk),
      fun _ hk => ht.1 a (p.occurs hk)⟩

/-- Only coordinates in the subtree matter when restricting complete plans. -/
theorem expectedPayoff_congr {s q : I.Profile} (t : GameTree I)
    (hs : ∀ i h, t.Occurs ⟨i, h⟩ → s i h = q i h) (j : N) :
    t.expectedPayoff s j = t.expectedPayoff q j := by
  induction t with
  | terminal => rfl
  | chance p next ih =>
    rw [expectedPayoff, expectedPayoff]
    exact congrArg p.iConvexComb (funext fun b => ih b fun i h hk => hs i h ⟨b, hk⟩)
  | decision i h next ih =>
    rw [expectedPayoff, expectedPayoff, hs i h (Or.inl rfl)]
    exact ih _ fun j k hk => hs j k (Or.inr ⟨_, hk⟩)

variable [DecidableEq N]

/-- Every experience is witnessed by an occurrence of the specified label. -/
theorem Experience.occurs {i : N} {h : I.label i} {e e' : List (I.Move i)}
    (he : t.Experience i h e e') : t.Occurs ⟨i, h⟩ := by
  induction t generalizing e with
  | terminal => exact he.elim
  | chance p next ih =>
    obtain ⟨b, hb⟩ := he
    exact ⟨b, ih b hb⟩
  | decision j k next ih =>
    obtain ⟨hk, -⟩ | ⟨a, ha⟩ := he
    · exact Or.inl hk.symm
    · exact Or.inr ⟨a, ih a ha⟩

/-- A singleton information set determines the record of earlier own moves. -/
theorem PerfectInformation.perfectRecall (ht : t.PerfectInformation) (i : N) :
    t.PerfectRecall i := by
  intro h e₁ e₂
  generalize ([] : List (I.Move i)) = e
  induction t generalizing e with
  | terminal => exact fun he => he.elim
  | chance p next ih =>
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hba := ht.1 a ha.occurs hb.occurs
    subst b
    exact ih a (ht.2 a) e ha hb
  | decision j k next ih =>
    rintro (⟨he, rfl⟩ | ⟨a, ha⟩) (⟨he', rfl⟩ | ⟨b, hb⟩)
    · rfl
    · exact absurd (he.symm ▸ hb.occurs) (ht.2 b).1
    · exact absurd (he'.symm ▸ ha.occurs) (ht.2 a).1
    · have hba := ht.1 a ha.occurs hb.occurs
      subst b
      exact ih a (ht.2 a).2 _ ha hb

/-- Pure Nash optimality starting at the current node, against changes of
the player's entire plan. -/
def IsNashEquilibrium (t : GameTree I) (s : I.Profile) : Prop :=
  ∀ i (d : I.Strategy i), t.expectedPayoff (Function.update s i d) i ≤ t.expectedPayoff s i

/-- Pure Nash optimality at every subgame, including the root and all
off-path subgames.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 7.2. -/
def IsSubgamePerfect (t : GameTree I) (s : I.Profile) : Prop :=
  ∀ ⦃r⦄ (p : Path t r), p.IsSubgame → r.IsNashEquilibrium s

/-- Subgame perfection implies Nash optimality at the root. -/
theorem IsSubgamePerfect.isNashEquilibrium {s : I.Profile} (hs : t.IsSubgamePerfect s) :
    t.IsNashEquilibrium s :=
  hs .root trivial

end GameTree

namespace ExtensiveGame

variable (G : ExtensiveGame N)

/-- Every information set of the game is a singleton. -/
abbrev PerfectInformation := G.tree.PerfectInformation

/-- Subgame perfection for a profile of complete plans. -/
abbrev IsSubgamePerfect [DecidableEq N] (s : G.Profile) := G.tree.IsSubgamePerfect s

/-- A subgame-perfect profile is Nash in the strategic reduction. -/
theorem isNashEquilibrium_of_isSubgamePerfect [DecidableEq N] {s : G.Profile}
    (hs : G.IsSubgamePerfect s) : G.toNormalForm.IsNashEquilibrium s :=
  (G.isNashEquilibrium_iff s).mp hs.isNashEquilibrium

end ExtensiveGame

end

end GameTheoryLib
