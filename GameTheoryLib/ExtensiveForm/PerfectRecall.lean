module

public import GameTheoryLib.ExtensiveForm.Basic

/-!
# Perfect recall

A player's experience at a node is the ordered list of the information sets
they met earlier and the actions they took there. Perfect recall requires all
nodes of one information set to carry the same experience. It rules out
meeting an information set twice along a history, and it makes the set of
plans that do not exclude an information set independent of the node.
-/

namespace GameTheoryLib

@[expose] public section

universe u v w

variable {N : Type u}

namespace InformationSets

variable (I : InformationSets.{u, v, w} N)

/-- An information set of player `i` together with an action available there. -/
abbrev Move (i : N) := Σ h : I.label i, I.action i h

/-- The plans that choose every recorded action at its information set. -/
def agreeing {i : N} (e : List (I.Move i)) : Set (I.Strategy i) :=
  {s | ∀ x ∈ e, s x.1 = x.2}

@[simp]
theorem agreeing_nil (i : N) : I.agreeing ([] : List (I.Move i)) = Set.univ :=
  Set.eq_univ_of_forall fun _ _ hx => absurd hx List.not_mem_nil

/-- One more recorded move restricts the plans at its information set. -/
theorem agreeing_append_singleton {i : N} (e : List (I.Move i)) (x : I.Move i) :
    I.agreeing (e ++ [x]) = I.agreeing e ∩ {s | s x.1 = x.2} := by
  ext s
  simp [agreeing, or_imp, forall_and]

variable [DecidableEq N]

/-- Player `i`'s record after action `a` at a decision of player `j`. Moves of
the other players are not recorded. -/
def record (i : N) {j : N} (k : I.label j) (a : I.action j k) (e : List (I.Move i)) :
    List (I.Move i) :=
  if hj : j = i then e ++ [hj ▸ (⟨k, a⟩ : I.Move j)] else e

@[simp]
theorem record_self (i : N) (k : I.label i) (a : I.action i k) (e : List (I.Move i)) :
    I.record i k a e = e ++ [⟨k, a⟩] :=
  dite_eq_left rfl

/-- Moves of other players leave the record unchanged. -/
theorem record_of_ne {i j : N} (hj : j ≠ i) (k : I.label j) (a : I.action j k)
    (e : List (I.Move i)) : I.record i k a e = e :=
  dite_eq_right hj

/-- Records only grow. -/
theorem prefix_record (i : N) {j : N} (k : I.label j) (a : I.action j k)
    (e : List (I.Move i)) : e <+: I.record i k a e := by
  by_cases hj : j = i
  · subst hj
    rw [record_self]
    exact List.prefix_append e _
  · rw [record_of_ne I hj]

end InformationSets

namespace GameTree

variable {I : InformationSets.{u, v, w} N}

/-- No terminal history meets an information set of player `i` twice. -/
def NoAbsentMindedness (i : N) : GameTree I → Prop
  | .terminal _ => True
  | .chance (finite := _) _ next => ∀ c, (next c).NoAbsentMindedness i
  | .decision j k next => ∀ a,
      (j = i → ¬(next a).Occurs ⟨j, k⟩) ∧ (next a).NoAbsentMindedness i

variable [DecidableEq N]

/-- `t.Experience i h e e'` holds when the tree `t`, entered by player `i` with
record `e`, has a node in information set `h` of player `i` that is reached
with record `e'`. -/
def Experience (i : N) (h : I.label i) : GameTree I → List (I.Move i) → List (I.Move i) → Prop
  | .terminal _, _, _ => False
  | .chance (finite := _) _ next, e, e' => ∃ c, (next c).Experience i h e e'
  | .decision j k next, e, e' =>
      ((⟨j, k⟩ : Σ j, I.label j) = ⟨i, h⟩ ∧ e' = e) ∨
        ∃ a, (next a).Experience i h (I.record i k a e) e'

/-- Player `i` has perfect recall when all nodes of each of their information
sets are reached with the same ordered record of their own earlier
information sets and actions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 6.13. -/
def PerfectRecall (t : GameTree I) (i : N) : Prop :=
  ∀ h e₁ e₂, t.Experience i h [] e₁ → t.Experience i h [] e₂ → e₁ = e₂

/-- The plans of player `i` that do not exclude information set `h`: they
choose the recorded actions on the way to some node of `h`.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), §6.2. -/
def reaching (t : GameTree I) (i : N) (h : I.label i) : Set (I.Strategy i) :=
  {s | ∃ e, t.Experience i h [] e ∧ s ∈ I.agreeing e}

variable {i : N} {h : I.label i}

/-- The record on entering a subtree is kept at each of its nodes. -/
theorem Experience.prefix {t : GameTree I} {e e' : List (I.Move i)}
    (he : t.Experience i h e e') : e <+: e' := by
  induction t generalizing e with
  | terminal u => exact he.elim
  | chance p next ih =>
    obtain ⟨c, hc⟩ := he
    exact ih c hc
  | decision j k next ih =>
    obtain ⟨-, rfl⟩ | ⟨a, ha⟩ := he
    · exact List.prefix_refl _
    · exact (I.prefix_record i k a e).trans (ih a ha)

/-- An information set that occurs in a subtree has a node with some record. -/
theorem exists_experience_of_occurs {t : GameTree I} (ht : t.Occurs ⟨i, h⟩)
    (e : List (I.Move i)) : ∃ e', t.Experience i h e e' := by
  induction t generalizing e with
  | terminal u => exact ht.elim
  | chance p next ih =>
    obtain ⟨c, hc⟩ := ht
    obtain ⟨e', he'⟩ := ih c hc e
    exact ⟨e', c, he'⟩
  | decision j k next ih =>
    obtain hjk | ⟨a, ha⟩ := ht
    · exact ⟨e, Or.inl ⟨hjk.symm, rfl⟩⟩
    · obtain ⟨e', he'⟩ := ih a ha (I.record i k a e)
      exact ⟨e', Or.inr ⟨a, he'⟩⟩

private theorem noAbsentMindedness_of_unique (t : GameTree I) (e : List (I.Move i))
    (ht : ∀ h e₁ e₂, t.Experience i h e e₁ → t.Experience i h e e₂ → e₁ = e₂) :
    t.NoAbsentMindedness i := by
  induction t generalizing e with
  | terminal u => trivial
  | chance p next ih =>
    exact fun c => ih c e fun h e₁ e₂ h₁ h₂ => ht h e₁ e₂ ⟨c, h₁⟩ ⟨c, h₂⟩
  | decision j k next ih =>
    refine fun a => ⟨fun hj hocc => ?_, ih a (I.record i k a e) fun h e₁ e₂ h₁ h₂ =>
      ht h e₁ e₂ (Or.inr ⟨a, h₁⟩) (Or.inr ⟨a, h₂⟩)⟩
    subst hj
    obtain ⟨e', he'⟩ := exists_experience_of_occurs hocc (I.record j k a e)
    have hlen := he'.prefix.length_le
    rw [ht k e' e (Or.inr ⟨a, he'⟩) (Or.inl ⟨rfl, rfl⟩), I.record_self, List.length_append,
      List.length_singleton] at hlen
    exact absurd hlen (Nat.not_succ_le_self _)

/-- Under perfect recall no history meets an information set of the player twice. -/
theorem PerfectRecall.noAbsentMindedness {t : GameTree I} (ht : t.PerfectRecall i) :
    t.NoAbsentMindedness i :=
  noAbsentMindedness_of_unique t [] ht

/-- Under perfect recall the plans that do not exclude an information set are
those agreeing with the record at any one of its nodes.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 6.14. -/
theorem PerfectRecall.reaching_eq {t : GameTree I} (ht : t.PerfectRecall i)
    {e : List (I.Move i)} (he : t.Experience i h [] e) : t.reaching i h = I.agreeing e := by
  ext s
  refine ⟨?_, fun hs => ⟨e, he, hs⟩⟩
  rintro ⟨e', he', hs⟩
  rwa [ht h e e' he he']

end GameTree

namespace ExtensiveGame

variable [DecidableEq N] (G : ExtensiveGame N)

/-- Player `i` remembers their own earlier information sets and actions.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 6.13. -/
abbrev PerfectRecall (i : N) : Prop := G.tree.PerfectRecall i

/-- No terminal history meets an information set of player `i` twice. -/
abbrev NoAbsentMindedness (i : N) : Prop := G.tree.NoAbsentMindedness i

end ExtensiveGame

end

end GameTheoryLib
