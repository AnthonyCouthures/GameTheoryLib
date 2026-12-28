module

public import GameTheoryLib.Dynamic.FeedbackNash
public import GameTheoryLib.ExtensiveForm.Simultaneous

/-!
# Feedback Nash and subgame perfection

An extensive tree unfolds a deterministic game from a public history.
A round hides the current actions until the next history. Terminal payoffs
negate accumulated costs. The family of all continuation trees tests exactly
the histories quantified over by feedback Nash, including histories that no
play from a fixed initial state can reach.
-/

namespace GameTheoryLib.DynamicGame

@[expose] public section

open GameTree

variable {N X : Type*} {A : N → Type*} {T : ℕ} [Finite N] [Finite X]
  [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]

/-- One information set per player and public history, independent of the
other actions in the current round. Plans include unused histories. -/
abbrev historyInfo (T : ℕ) (X : Type*) [Finite X] (A : N → Type*)
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] : InformationSets N where
  label _ := Σ t : Fin T, History X (∀ i, A i) t
  action i _ := A i

/-- Turn the curried full-history policies into complete contingency plans. -/
def historyPlan (σ : ∀ i, (t : Fin T) → History X (∀ j, A j) t → A i) :
    (historyInfo T X A).Profile :=
  fun i k => σ i k.1 k.2

/-- A feedback policy reads just the time and the state of the public history. -/
def feedbackPlan (p : Fin T → X → ∀ i, A i) : (historyInfo T X A).Profile :=
  historyPlan fun i t h => p t h.state i

variable [DecidableEq N] (G : DynamicGame T X (∀ i, A i) (N → ℝ))

/-- Unfold a continuation, carrying the cost already incurred to the leaves.
At a round all players observe exactly the same history.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§5.2, Definitions 5.1 and 5.3. -/
noncomputable def historyTree (s : Fin (T + 1)) :
    History X (∀ i, A i) s → (N → ℝ) → GameTree (historyInfo T X A) :=
  Fin.reverseInduction
    (motive := fun s => History X (∀ i, A i) s → (N → ℝ) → GameTree (historyInfo T X A))
    (fun h c => .terminal fun i => -(c i + G.terminalCost h.state i))
    (fun t rest h c => simultaneous (I := historyInfo T X A) (fun _ => ⟨t, h⟩) fun a =>
      rest (G.nextHistory t h a) (c + G.stageCost t h.state a)) s

@[simp]
theorem historyTree_last (h : History X (∀ i, A i) T) (c : N → ℝ) :
    G.historyTree (Fin.last T) h c = .terminal fun i => -(c i + G.terminalCost h.state i) := by
  rw [historyTree, Fin.reverseInduction_last]

/-- One simultaneous round and one transition extend the history. -/
theorem historyTree_castSucc (t : Fin T) (h : History X (∀ i, A i) t) (c : N → ℝ) :
    G.historyTree t.castSucc h c =
      simultaneous (I := historyInfo T X A) (fun _ => ⟨t, h⟩) fun a =>
        G.historyTree t.succ (G.nextHistory t h a) (c + G.stageCost t h.state a) := by
  rw [historyTree, Fin.reverseInduction_castSucc]
  rfl

/-- Extensive payoff is minus prefix cost minus cost to go for arbitrary
full-history policies, including deviations. -/
theorem historyTree_expectedPayoff (s : Fin (T + 1)) (h : History X (∀ i, A i) s)
    (c : N → ℝ) (σ : ∀ i, (t : Fin T) → History X (∀ j, A j) t → A i) (i : N) :
    (G.historyTree s h c).expectedPayoff (historyPlan σ) i =
      -(c i + G.costToGo (profileRule fullHistory σ) s h i) := by
  induction s using Fin.reverseInduction generalizing c with
  | last => rw [historyTree_last, expectedPayoff, costToGo_last]
  | cast t ih =>
    rw [historyTree_castSucc, simultaneous_expectedPayoff, ih, costToGo_castSucc,
      Pi.add_apply, Pi.add_apply, add_assoc]
    rfl

private theorem update_historyPlan (σ : ∀ i, (t : Fin T) → History X (∀ j, A j) t → A i)
    (i : N) (d : (t : Fin T) → History X (∀ j, A j) t → A i) :
    Function.update (historyPlan σ) i (fun k => d k.1 k.2) =
      historyPlan (Function.update σ i d) := by
  funext j k
  by_cases he : j = i
  · subst j
    rw [Function.update_self, historyPlan, Function.update_self]
  · rw [Function.update_of_ne he, historyPlan, historyPlan, Function.update_of_ne he]

/-- Changing a whole plan is exactly a full-history policy deviation. The
fixed prefix cost cancels from the comparison. -/
theorem historyTree_isNashEquilibrium_iff (s : Fin (T + 1)) (h : History X (∀ i, A i) s)
    (c : N → ℝ) (σ : ∀ i, (t : Fin T) → History X (∀ j, A j) t → A i) :
    (G.historyTree s h c).IsNashEquilibrium (historyPlan σ) ↔
      (G.subgame fullHistory s h).IsNashEquilibrium σ := by
  have cmp (i : N) (d : (t : Fin T) → History X (∀ j, A j) t → A i) :
      (G.historyTree s h c).expectedPayoff
        (Function.update (historyPlan σ) i (fun k => d k.1 k.2)) i ≤
        (G.historyTree s h c).expectedPayoff (historyPlan σ) i ↔
      G.costToGo (profileRule fullHistory σ) s h i ≤
        G.costToGo (profileRule fullHistory (Function.update σ i d)) s h i := by
    rw [update_historyPlan, historyTree_expectedPayoff, historyTree_expectedPayoff,
      neg_le_neg_iff, add_le_add_iff_left]
  exact ⟨fun hn i d => (cmp i d).mp (hn i _),
    fun hn i d => (cmp i (fun t k => d ⟨t, k⟩)).mpr (hn i _)⟩

private theorem label_time (s : Fin (T + 1)) (h : History X (∀ i, A i) s) (c : N → ℝ)
    (k : Σ i, (historyInfo T X A).label i) (hk : (G.historyTree s h c).Occurs k) :
    s.val ≤ k.2.1.val := by
  induction s using Fin.reverseInduction generalizing c with
  | last => rw [historyTree_last] at hk; exact hk.elim
  | cast t ih =>
    rw [historyTree_castSucc] at hk
    rcases simultaneous_occurs _ _ hk with ⟨j, rfl⟩ | ⟨a, ha⟩
    · exact le_rfl
    · exact (Nat.le_succ _).trans (ih _ _ ha)

private theorem nextHistory_injective {U C S : Type*} (D : DynamicGame T S U C)
    (t : Fin T) (h h' : History S U t) (a b : U) (he : D.nextHistory t h a = D.nextHistory t h' b) :
    h = h' ∧ a = b := by
  have hp := congrArg History.past he
  simp only [nextHistory, Fin.snoc_inj, Prod.mk.injEq] at hp
  cases h
  cases h'
  exact ⟨by rw [History.mk.injEq]; exact ⟨hp.1, hp.2.1⟩, hp.2.2⟩

private theorem label_history (s : Fin (T + 1)) (h h' : History X (∀ i, A i) s)
    (c c' : N → ℝ) (k : Σ i, (historyInfo T X A).label i)
    (hk : (G.historyTree s h c).Occurs k) (hk' : (G.historyTree s h' c').Occurs k) : h = h' := by
  induction s using Fin.reverseInduction generalizing c c' with
  | last => rw [historyTree_last] at hk; exact hk.elim
  | cast t ih =>
    rw [historyTree_castSucc] at hk hk'
    rcases simultaneous_occurs _ _ hk with ⟨j, rfl⟩ | ⟨a, ha⟩ <;>
      rcases simultaneous_occurs _ _ hk' with ⟨l, hl⟩ | ⟨b, hb⟩
    · simpa using congrArg (fun z : Σ i, (historyInfo T X A).label i =>
        (z.2 : Σ t : Fin T, History X (∀ i, A i) t)) hl
    · exact absurd (G.label_time _ _ _ _ hb) (Nat.not_succ_le_self _)
    · subst k
      exact absurd (G.label_time _ _ _ _ ha) (Nat.not_succ_le_self _)
    · exact (nextHistory_injective G t h h' a b (ih _ _ _ _ ha hb)).1

/-- In a nonterminal continuation, test the current subgame and all
continuations after a complete simultaneous round. -/
theorem historyTree_isSubgamePerfect_castSucc (t : Fin T) (h : History X (∀ i, A i) t)
    (c : N → ℝ) (s : (historyInfo T X A).Profile) :
    (G.historyTree t.castSucc h c).IsSubgamePerfect s ↔
      (G.historyTree t.castSucc h c).IsNashEquilibrium s ∧ ∀ a,
        (G.historyTree t.succ (G.nextHistory t h a) (c + G.stageCost t h.state a)).IsSubgamePerfect
          s := by
  rw [historyTree_castSucc]
  apply simultaneous_isSubgamePerfect_iff
  · intro a i hk
    exact absurd (G.label_time _ _ _ _ hk) (Nat.not_succ_le_self _)
  · intro a k ha b hb
    exact (nextHistory_injective G t h h b a (G.label_history _ _ _ _ _ k hb ha)).2

/-- All public continuations of a starting history, allowing arbitrary
joint actions at each subsequent stage. -/
inductive Reaches {T : ℕ} {X U C : Type*} (G : DynamicGame T X U C) (s : Fin (T + 1))
    (h : History X U s) : (t : Fin (T + 1)) → History X U t → Prop where
  /-- The empty sequence of moves. -/
  | here : Reaches G s h s h
  /-- Append one joint action and the resulting transition. -/
  | step {t : Fin T} {k : History X U t} (prev : Reaches G s h t.castSucc k) (a : U) :
      Reaches G s h t.succ (G.nextHistory t k a)

/-- From a fixed initial history, subgame perfection is precisely full-history
Nash at all reachable histories, including off-path ones.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§§5.2, 5.6. -/
theorem historyTree_isSubgamePerfect_iff (s : Fin (T + 1)) (h : History X (∀ i, A i) s)
    (c : N → ℝ) (σ : ∀ i, (t : Fin T) → History X (∀ j, A j) t → A i) :
    (G.historyTree s h c).IsSubgamePerfect (historyPlan σ) ↔
      ∀ t k, G.Reaches s h t k → (G.subgame fullHistory t k).IsNashEquilibrium σ := by
  constructor
  · intro hs t k hr
    have hex : ∃ d, (G.historyTree t k d).IsSubgamePerfect (historyPlan σ) := by
      induction hr with
      | here => exact ⟨c, hs⟩
      | step prev a ih =>
        obtain ⟨d, hd⟩ := ih
        exact ⟨_, ((G.historyTree_isSubgamePerfect_castSucc _ _ d _).mp hd).2 a⟩
    obtain ⟨d, hd⟩ := hex
    exact (G.historyTree_isNashEquilibrium_iff t k d σ).mp hd.isNashEquilibrium
  · intro hn
    suffices ∀ t k, G.Reaches s h t k → ∀ d,
        (G.historyTree t k d).IsSubgamePerfect (historyPlan σ) from this s h .here c
    intro t
    induction t using Fin.reverseInduction with
    | last =>
      intro k hr d
      rw [historyTree_last]
      intro r p hp
      cases p
      exact fun _ _ => le_rfl
    | cast t ih =>
      intro k hr d
      rw [historyTree_isSubgamePerfect_castSucc, historyTree_isNashEquilibrium_iff]
      exact ⟨hn _ _ hr, fun a => ih _ (.step hr a) _⟩

/-- Phase 3C tests all histories, even those inconsistent with the dynamics.
Equivalently the induced plan is subgame perfect in every continuation tree.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Definition 6.2. -/
theorem isFeedbackNash_iff_isSubgamePerfect (p : Fin T → X → ∀ i, A i) :
    G.IsFeedbackNash p ↔ ∀ s h, (G.historyTree s h 0).IsSubgamePerfect (feedbackPlan p) := by
  let σ := fun i (t : Fin T) (k : History X (∀ j, A j) t) => p t k.state i
  constructor
  · intro hn s h
    exact (G.historyTree_isSubgamePerfect_iff s h 0 σ).mpr fun t k _ => hn t k
  · intro hs s h
    exact (G.historyTree_isSubgamePerfect_iff s h 0 σ).mp (hs s h) s h .here

end

end GameTheoryLib.DynamicGame
