module

public import GameTheoryLib.ExtensiveForm.Subgame

public import Mathlib.Data.Fintype.EquivFin

/-!
# Simultaneous moves in a tree

Serialize a finite set of players. Each uses the same information label
across all earlier choices in the round. When continuations have fresh,
pairwise disjoint labels, subgame perfection tests the whole simultaneous
round and every joint-action continuation.
-/

namespace GameTheoryLib.GameTree

@[expose] public section

variable {N : Type*} {I : InformationSets N} [DecidableEq N]
  (H : ∀ i, I.label i) (f : (∀ i, I.action i (H i)) → GameTree I)

/-- Complete a simultaneous action by filling the remaining player coordinates. -/
def moves : List N → (∀ i, I.action i (H i)) → GameTree I
  | [], a => f a
  | i :: l, a => .decision i (H i) fun x => moves l (Function.update a i x)

private theorem moves_payoff (s : I.Profile) (j : N)
    (l : List N) (a : ∀ i, I.action i (H i)) (ha : ∀ i ∉ l, a i = s i (H i)) :
    (moves H f l a).expectedPayoff s j = (f fun i => s i (H i)).expectedPayoff s j := by
  induction l generalizing a with
  | nil =>
    have he : a = fun i => s i (H i) := funext fun i => ha i List.not_mem_nil
    rw [he, moves]
  | cons i l ih =>
    rw [moves, expectedPayoff]
    apply ih
    intro k hk
    by_cases h : k = i
    · subst k
      exact Function.update_self ..
    · rw [Function.update_of_ne h]
      exact ha k (by simp [h, hk])

private theorem moves_occurs {l : List N} {a : ∀ i, I.action i (H i)}
    {k : Σ i, I.label i} (hk : (moves H f l a).Occurs k) :
    (∃ i, k = ⟨i, H i⟩) ∨ ∃ b, (f b).Occurs k ∧ ∀ i ∉ l, b i = a i := by
  induction l generalizing a with
  | nil => exact Or.inr ⟨a, hk, fun _ _ => rfl⟩
  | cons i l ih =>
    obtain he | ⟨x, hx⟩ := hk
    · exact Or.inl ⟨i, he⟩
    rcases ih hx with h | ⟨b, hb, he⟩
    · exact Or.inl h
    refine Or.inr ⟨b, hb, fun j hj => ?_⟩
    simp only [List.mem_cons, not_or] at hj
    rw [he j hj.2, Function.update_of_ne hj.1]

private theorem moves_path {l : List N} (hl : l.Nodup) {a b : ∀ i, I.action i (H i)}
    (ha : ∀ i ∉ l, a i = b i) {r : GameTree I} (p : Path (f b) r) (hp : p.IsSubgame)
    (hfresh : ∀ i, ¬r.Occurs ⟨i, H i⟩) (hsep : Isolated f b r) :
    ∃ q : Path (moves H f l a) r, q.IsSubgame := by
  induction l generalizing a with
  | nil =>
    have he : a = b := funext fun i => ha i List.not_mem_nil
    subst a
    exact ⟨p, hp⟩
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hu : ∀ j ∉ l, Function.update a i (b i) j = b j := by
      intro j hj
      by_cases h : j = i
      · subst j
        exact Function.update_self ..
      · rw [Function.update_of_ne h]
        exact ha j (by simp [h, hj])
    obtain ⟨q, hq⟩ := ih hl hu
    rw [moves]
    refine ⟨.decision (b i) q, hq, hfresh i, ?_⟩
    intro k hk x hx
    rcases moves_occurs H f hx with ⟨j, rfl⟩ | ⟨c, hc, he⟩
    · exact (hfresh j hk).elim
    · have hcb := hsep hk hc
      subst c
      exact ((he i hi).trans (Function.update_self ..)).symm

private theorem moves_subgame (l : List N) (a : ∀ i, I.action i (H i)) {r : GameTree I}
    (p : Path (moves H f l a) r) (hp : p.IsSubgame) :
    (∃ b, ∃ q : Path (f b) r, q.IsSubgame) ∨
      ((∀ (s : I.Profile) j, r.expectedPayoff s j = (moves H f l a).expectedPayoff s j) ∧
        ∀ c, ∃ k, r.Occurs k ∧ (moves H f l c).Occurs k) := by
  induction l generalizing a with
  | nil => exact Or.inl ⟨a, p, hp⟩
  | cons i l ih =>
    change Path (.decision i (H i) fun x => moves H f l (Function.update a i x)) r at p
    cases p with
    | root =>
      exact Or.inr ⟨fun _ _ => rfl, fun _ => ⟨_, Or.inl rfl, Or.inl rfl⟩⟩
    | decision x p =>
      rcases ih _ p hp.1 with h | ⟨he, hshare⟩
      · exact Or.inl h
      right
      constructor
      · intro s j
        obtain ⟨k, hk, hk'⟩ := hshare (Function.update a i (s i (H i)))
        have hx : s i (H i) = x := hp.2.2 hk hk'
        rw [he, moves, expectedPayoff, hx]
      · intro c
        obtain ⟨k, hk, hk'⟩ := hshare (Function.update c i x)
        exact ⟨k, hk, Or.inr ⟨x, hk'⟩⟩

variable [Finite N]

/-- An arbitrary order for serializing a finite set of players. -/
noncomputable def players (N : Type*) [Finite N] : List N :=
  letI := Fintype.ofFinite N
  Finset.univ.toList

omit [DecidableEq N] in
private theorem mem_players (i : N) : i ∈ players N := by
  let _ := Fintype.ofFinite N
  simp [players]

/-- All players move at one public history. The information label for a
player does not reveal the actions already taken in this round. -/
noncomputable def simultaneous : GameTree I :=
  moves H f (players N) (fun _ => Classical.arbitrary _)

/-- The serialized decisions select precisely the joint action of the profile. -/
theorem simultaneous_expectedPayoff (s : I.Profile) (j : N) :
    (simultaneous H f).expectedPayoff s j = (f fun i => s i (H i)).expectedPayoff s j :=
  moves_payoff H f s j _ _ fun i hi => (hi (mem_players i)).elim

/-- Labels in a simultaneous round are current or belong to a continuation. -/
theorem simultaneous_occurs {k : Σ i, I.label i} (hk : (simultaneous H f).Occurs k) :
    (∃ i, k = ⟨i, H i⟩) ∨ ∃ b, (f b).Occurs k :=
  (moves_occurs H f hk).imp_right fun ⟨b, hb, _⟩ => ⟨b, hb⟩

/-- With fresh and separated continuation labels, subgame perfection checks
Nash at the round and subgame perfection after each joint action. An interior
node either splits a current label or skips only forced actions. -/
theorem simultaneous_isSubgamePerfect_iff
    (hfresh : ∀ a i, ¬(f a).Occurs ⟨i, H i⟩) (hsep : Separate f) (s : I.Profile) :
    (simultaneous H f).IsSubgamePerfect s ↔
      (simultaneous H f).IsNashEquilibrium s ∧ ∀ a, (f a).IsSubgamePerfect s := by
  constructor
  · intro hs
    refine ⟨hs.isNashEquilibrium, fun a r p hp => ?_⟩
    have hl : (players N).Nodup := by
      let _ := Fintype.ofFinite N
      exact Finset.nodup_toList (Finset.univ : Finset N)
    obtain ⟨q, hq⟩ := moves_path H f hl (a := fun _ => Classical.arbitrary _)
      (fun i hi => (hi (mem_players i)).elim) p hp
      (fun i hk => hfresh a i (p.occurs hk)) (fun _ hk => hsep a (p.occurs hk))
    exact hs q hq
  · rintro ⟨hn, hs⟩ r p hp
    rcases moves_subgame H f _ _ p hp with ⟨b, q, hq⟩ | ⟨he, -⟩
    · exact hs b q hq
    · intro i d
      rw [he, he]
      exact hn i d

end

end GameTheoryLib.GameTree
