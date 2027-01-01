import GameTheoryLib.ExtensiveForm

open GameTheoryLib GameTheoryLib.MathlibExtras Convexity

section BoardGames

open BoardGame

variable {P : Type*} (G : BoardGame P)

-- At most one of the three cases of Zermelo's theorem holds.
example (p : P) (h : G.CanWin .white p) : ¬ G.CanWin .black p ∧ ¬ G.CanAvoidLoss .black p :=
  ⟨fun hb => h.not_canAvoidLoss_other hb.canAvoidLoss, h.not_canAvoidLoss_other⟩

-- A game in which every play ends, and never with a draw, cannot be balanced.
example (hG : WellFounded (Function.swap G.move)) (hd : ∀ p, G.IsOver p → G.winner p ≠ none)
    (p : P) : ¬ (G.CanAvoidLoss .white p ∧ G.CanAvoidLoss .black p) := by
  rintro ⟨hw, hb⟩
  exact (canWin_or_canWin hG hd p).elim (·.not_canAvoidLoss_other hb) (·.not_canAvoidLoss_other hw)

-- If neither side can force a win, then both can avoid a loss.
example (p : P) (hw : ¬ G.CanWin .white p) (hb : ¬ G.CanWin .black p) :
    G.CanAvoidLoss .white p ∧ G.CanAvoidLoss .black p :=
  ((G.canWin_or_canWin_or_canAvoidLoss p).resolve_left hw).resolve_left hb

example (i : Side) (p : P) (h : ¬ G.CanAvoidLoss i.other p) : G.CanWin i p :=
  not_not.mp (h ∘ G.not_canWin_iff.mp)

-- From a winning position, a strategy that only looks at the current position is enough.
example {i : Side} {p : P} (h : G.CanWin i p) : ∃ σ hσ, (G.positional (i := i) σ hσ).Wins p := by
  obtain ⟨σ, hσ, hw⟩ := G.exists_positional_wins i
  exact ⟨σ, hσ, hw p (G.canWin_iff_mem_winningSet.mp h)⟩

-- The same holds for a strategy that avoids a loss.
example {i : Side} {p : P} (h : ¬ G.CanWin i.other p) :
    ∃ σ hσ, (G.positional (i := i) σ hσ).NeverLoses p := by
  obtain ⟨σ, hσ, hw⟩ := G.exists_positional_neverLoses i
  exact ⟨σ, hσ, hw p (h ∘ G.canWin_iff_mem_winningSet.mpr)⟩

end BoardGames

section Reduction

variable {N : Type*} (G : ExtensiveGame N) (s : G.Profile) (i : N)

example : Finite (G.Strategy i) := inferInstance
example : Nonempty (G.Strategy i) := inferInstance
example : Finite G.Leaf := inferInstance

example : G.toNormalForm.payoff s i = (G.outcome s).iConvexComb (fun z => G.tree.payoff z i) :=
  (G.toNormalForm_payoff s i).trans (G.tree.expectedPayoff_eq s i)

example [Fintype G.Leaf] :
    G.toNormalForm.payoff s i = ∑ z : G.Leaf, (G.outcome s).weights z * G.tree.payoff z i :=
  G.toNormalForm_payoff_eq_sum s i

variable [DecidableEq N]

example : G.IsNashEquilibrium s ↔ G.toNormalForm.IsNashEquilibrium s :=
  G.isNashEquilibrium_iff s

variable [Fintype N] (μ ν : G.MixedProfile)

example : Finite G.Profile := inferInstance

example [Fintype G.Profile] (z : G.Leaf) :
    (G.mixedOutcome μ).weights z =
      ∑ a : G.Profile, (∏ j, (μ j).weights (a j)) * (G.outcome a).weights z :=
  G.mixedOutcome_weights μ z

example (f : G.Leaf → ℝ) :
    (G.mixedOutcome μ).iConvexComb f =
      ∑ a ∈ Fintype.piFinset (fun j => (μ j).weights.support),
        (∏ j, (μ j).weights (a j)) * (G.outcome a).iConvexComb f :=
  G.mixedOutcome_expectation μ f

example : G.toNormalForm.expectedPayoff μ i =
    (G.mixedOutcome μ).iConvexComb (fun z => G.tree.payoff z i) :=
  G.mixedExtension_payoff μ i

example [Fintype G.Leaf] :
    G.toNormalForm.mixedExtension.payoff μ i =
      ∑ z : G.Leaf, (G.mixedOutcome μ).weights z * G.tree.payoff z i :=
  G.mixedExtension_payoff_eq_sum μ i

example (h : G.mixedOutcome μ = G.mixedOutcome ν) :
    G.toNormalForm.expectedPayoff μ i = G.toNormalForm.expectedPayoff ν i :=
  congrFun (G.mixedExtension_payoff_eq_of_mixedOutcome_eq h) i

example : G.IsMixedNashEquilibrium μ ↔ G.toNormalForm.mixedExtension.IsNashEquilibrium μ :=
  G.isMixedNashEquilibrium_iff μ

example (hn : G.IsMixedNashEquilibrium μ) {a : G.Strategy i} (ha : a ∈ (μ i).weights.support)
    (b : G.Strategy i) :
    (G.mixedOutcome (Function.update μ i (.single b))).iConvexComb
        (fun z => G.tree.payoff z i) ≤
      (G.mixedOutcome (Function.update μ i (.single a))).iConvexComb
        (fun z => G.tree.payoff z i) :=
  (G.isMixedNashEquilibrium_iff_support μ).mp hn i a ha b

example : G.mixedOutcome (fun j => .single (s j)) = G.outcome s :=
  G.mixedOutcome_single s

example (h : G.toNormalForm.IsNashEquilibrium s) :
    G.IsMixedNashEquilibrium (fun j => .single (s j)) :=
  (G.isMixedNashEquilibrium_single_iff s).mpr ((G.isNashEquilibrium_iff s).mpr h)

end Reduction

section Kuhn

variable {N : Type*} [DecidableEq N] (G : ExtensiveGame N) (i : N)

example (s : G.Profile) : G.behavioralOutcome (fun j => G.info.toBehavioral (s j)) = G.outcome s :=
  G.behavioralOutcome_toBehavioral s

example (hi : G.PerfectRecall i) : G.NoAbsentMindedness i := hi.noAbsentMindedness

-- A lottery on plans can be replaced by local randomization against any opponents.
example (hi : G.PerfectRecall i) (μ : MixedStrategy (G.Strategy i)) :
    ∃ β : G.BehavioralStrategy i, ∀ b : G.BehavioralProfile,
      G.behavioralOutcome (Function.update b i β) =
        μ.iConvexComb fun s =>
          G.behavioralOutcome (Function.update b i (G.info.toBehavioral s)) :=
  ((G.kuhn hi).1 μ).imp fun _ h => h.behavioralOutcome_update

-- The converse only needs each information set to be met at most once.
example (hi : G.NoAbsentMindedness i) (β : G.BehavioralStrategy i) (b : G.BehavioralProfile) :
    G.behavioralOutcome (Function.update b i β) =
      (G.info.mixedOfBehavioral β).iConvexComb fun s =>
        G.behavioralOutcome (Function.update b i (G.info.toBehavioral s)) :=
  (GameTree.realizationEquivalent_mixedOfBehavioral hi β).behavioralOutcome_update b

example [Fintype (G.info.label i)] (β : G.BehavioralStrategy i) (s : G.Strategy i) :
    (G.info.mixedOfBehavioral β).weights s = ∏ h, (β h).weights (s h) :=
  G.info.mixedOfBehavioral_weights β s

-- The product rule leaves the lottery free where the plans reaching `h` have weight zero.
example (hi : G.PerfectRecall i) (μ : MixedStrategy (G.Strategy i)) (β : G.BehavioralStrategy i)
    (hβ : ∀ h a, eventWeight μ (G.tree.reaching i h) * (β h).weights a =
      eventWeight μ (G.tree.reaching i h ∩ {s | s h = a})) :
    G.RealizationEquivalent i μ β :=
  hi.realizationEquivalent hβ

example (μ : MixedStrategy (G.Strategy i)) (h : G.info.label i) (a : G.info.action i h)
    (hμ : eventWeight μ (G.tree.reaching i h) ≠ 0) :
    (G.tree.conditionalBehavioral μ h).weights a =
      eventWeight μ (G.tree.reaching i h ∩ {s | s h = a}) / eventWeight μ (G.tree.reaching i h) :=
  G.tree.conditionalBehavioral_weights μ h a hμ

variable [Fintype N]

example (b : G.BehavioralProfile) (z : G.Leaf) :
    (G.behavioralOutcome b).weights z =
      G.tree.chanceWeight z * ∏ j, G.tree.realization j (b j) z :=
  G.tree.behavioralOutcome_weights b z

example (hG : ∀ j, G.PerfectRecall j) (μ : G.MixedProfile) :
    ∃ b : G.BehavioralProfile, G.behavioralOutcome b = G.mixedOutcome μ :=
  G.exists_behavioralOutcome_eq_mixedOutcome hG μ

example (hG : ∀ j, G.NoAbsentMindedness j) (b : G.BehavioralProfile) :
    G.mixedOutcome (fun j => G.info.mixedOfBehavioral (b j)) = G.behavioralOutcome b :=
  G.mixedOutcome_mixedOfBehavioral hG b

example (hG : ∀ j, G.PerfectRecall j) (μ : G.MixedProfile) :
    ∃ b : G.BehavioralProfile, ∀ j,
      ((G.behavioralOutcome b).iConvexComb fun z => G.tree.payoff z j) =
        G.toNormalForm.expectedPayoff μ j :=
  G.exists_behavioral_payoff_eq hG μ

end Kuhn

namespace HiddenCoin

-- Nature chooses a bit. The two decision nodes share the same information set.
-- Equal terminal payoffs must not collapse distinct histories.
abbrev info : InformationSets Unit where
  label _ := Unit
  action _ _ := Bool

noncomputable def guess (bit : Bool) : GameTree info :=
  .decision () () fun a => .terminal fun _ => if a = bit then 1 else 0

noncomputable def game (p : StdSimplex ℝ Bool) : ExtensiveGame Unit where
  info := info
  tree := .chance p guess
  occurs _ _ := ⟨true, Or.inl rfl⟩

example (p : StdSimplex ℝ Bool) (bit a : Bool) :
    ((game p).outcome (fun _ _ => true)).weights ⟨bit, a, PUnit.unit⟩ =
      if a then p.weights bit else 0 := by
  change ((GameTree.chance p guess).outcome (fun _ _ => true)).weights
    ⟨bit, a, PUnit.unit⟩ = _
  erw [GameTree.outcome_chance_weights]
  unfold guess
  erw [GameTree.outcome_decision_weights]
  cases a <;> simp
  erw [StdSimplex.weights_single, Finsupp.single_eq_same, mul_one]

-- The same information set can recur on one path. A lottery over complete
-- plans can never switch from false to true between the two visits.
noncomputable abbrev repeated : ExtensiveGame Unit where
  info := info
  tree := .decision () () guess
  occurs _ _ := Or.inl rfl

example (μ : repeated.MixedProfile) :
    (repeated.mixedOutcome μ).weights ⟨false, true, PUnit.unit⟩ = 0 := by
  have zero (s : repeated.Profile) :
      (repeated.outcome s).weights ⟨false, true, PUnit.unit⟩ = 0 := by
    change ((GameTree.decision (I := info) () () guess).outcome s).weights
      ⟨false, true, PUnit.unit⟩ = 0
    erw [GameTree.outcome_decision_weights]
    unfold guess
    erw [GameTree.outcome_decision_weights]
    cases (s () () : Bool) <;> simp
  erw [ExtensiveGame.mixedOutcome, weights_iConvexComb_apply]
  exact (congrArg (fun f : repeated.Profile → ℝ => (independentProduct μ).iConvexComb f)
    (funext zero)).trans (iConvexComb_const _ _)

-- Local randomization draws afresh at the second visit, so it can switch.
example : ¬ repeated.NoAbsentMindedness () := fun h => (h true).1 rfl (Or.inl rfl)

def switch : repeated.Leaf := ⟨false, true, PUnit.unit⟩

example : (repeated.behavioralOutcome fun _ _ => .barycenter).weights switch = 1 / 4 := by
  rw [ExtensiveGame.behavioralOutcome, GameTree.behavioralOutcome_weights, Fintype.prod_unique]
  change 1 * (info.localWeight () (fun _ => .barycenter) () () false *
    (info.localWeight () (fun _ => .barycenter) () () true * 1)) = _
  simp only [info.localWeight_self, StdSimplex.weights_barycenter_apply, Fintype.card_bool]
  norm_num

-- Nature's hidden bit is the only chance edge on a history.
example (p : StdSimplex ℝ Bool) (bit a : Bool) :
    (game p).tree.chanceWeight ⟨bit, a, PUnit.unit⟩ = p.weights bit :=
  mul_one _

-- The player never moves twice on a history and has nothing to remember.
example (p : StdSimplex ℝ Bool) : (game p).PerfectRecall () := by
  have key : ∀ e, (game p).tree.Experience () () [] e → e = [] := by
    rintro e ⟨bit, ⟨-, rfl⟩ | ⟨a, ha⟩⟩
    · rfl
    · exact ha.elim
  intro h e₁ e₂ h₁ h₂
  rw [key e₁ h₁, key e₂ h₂]

-- A decision shared across chance branches is not itself a subgame.
-- Even a zero-probability sibling prevents the split.
example (p : StdSimplex ℝ Bool) :
    ¬(GameTree.Path.chance (p := p) (next := guess) true .root).IsSubgame := by
  intro hs
  have hi : GameTree.Isolated guess true (guess true) := hs.2
  have he : false = true := hi (k := ⟨(), ()⟩) (Or.inl rfl) (b := false) (Or.inl rfl)
  contradiction

example (p : StdSimplex ℝ Bool) : ¬(game p).PerfectInformation := by
  intro hp
  have hi : GameTree.Isolated guess true (guess true) := hp.1 true
  have he : false = true := hi (k := ⟨(), ()⟩) (Or.inl rfl) (b := false) (Or.inl rfl)
  contradiction

example :
    ¬(GameTree.Path.decision (I := info) (i := ()) (h := ()) (next := guess) true .root).IsSubgame :=
  fun hs => hs.2.1 (Or.inl rfl)

end HiddenCoin

section BackwardInduction

open GameTree

variable {N : Type*} [DecidableEq N] (G : ExtensiveGame N) (hi : G.PerfectInformation)
  {r : GameTree G.info} (p : Path G.tree r)

include hi

example (i : N) : G.PerfectRecall i := hi.perfectRecall i

example : ∃ s, G.IsSubgamePerfect s := G.exists_isSubgamePerfect hi

example : G.toNormalForm.IsNashEquilibrium G.tree.backwardInduction :=
  G.isNashEquilibrium_of_isSubgamePerfect hi.isSubgamePerfect

include p

example : r.PerfectInformation := hi.subtree p

example (i : N) : r.expectedPayoff G.tree.backwardInduction i = r.backwardValue i :=
  G.backwardInduction_payoff hi p i

example (i : N) (d : G.Strategy i) :
    r.expectedPayoff (Function.update G.tree.backwardInduction i d) i ≤ r.backwardValue i := by
  rw [← G.backwardInduction_payoff hi p i]
  exact hi.isSubgamePerfect p (hi.isSubgame p) i d

end BackwardInduction

section ZeroSumTree

open GameTree TwoPlayer

variable {I : InformationSets TwoPlayer} {t r : GameTree I}
  (hz : t.IsZeroSum) (ht : t.PerfectInformation) (p : Path t r)

include hz ht p

example : r.toZeroSum.IsSaddlePoint (t.backwardInduction row) (t.backwardInduction col) :=
  hz.backwardInduction_saddle ht p

example : r.toZeroSum.lowerValue = -r.backwardValue row ∧
    r.toZeroSum.upperValue = r.backwardValue col := by
  rw [← (hz.subtree p).backwardValue_col (ht.subtree p)]
  exact hz.backwardInduction_values ht p

end ZeroSumTree

section Feedback

open DynamicGame

variable {N X : Type*} {A : N → Type*} {T : ℕ} [Finite N] [Finite X] [DecidableEq N]
  [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
  (G : DynamicGame T X (∀ i, A i) (N → ℝ)) (p : Fin T → X → ∀ i, A i)

example : G.IsFeedbackNash p ↔
    ∀ s h, (G.historyTree s h 0).IsSubgamePerfect (feedbackPlan p) :=
  G.isFeedbackNash_iff_isSubgamePerfect p

example (x : X) (i : N) :
    (G.historyTree 0 ⟨Fin.elim0, x⟩ 0).expectedPayoff (feedbackPlan p) i =
      -G.totalCost x (fun t h => p t h.state) i := by
  rw [feedbackPlan, historyTree_expectedPayoff, costToGo_zero, Pi.zero_apply, zero_add]
  rfl

example (x : X) (h : G.IsFeedbackNash p) :
    (G.historyTree 0 ⟨Fin.elim0, x⟩ 0).IsSubgamePerfect (feedbackPlan p) :=
  (G.isFeedbackNash_iff_isSubgamePerfect p).mp h _ _

example (s : Fin (T + 1)) (h : History X (∀ i, A i) s)
    (hs : (G.historyTree s h 0).IsSubgamePerfect (feedbackPlan p))
    (t : Fin (T + 1)) (k : History X (∀ i, A i) t) (hk : G.Reaches s h t k) :
    (G.subgame fullHistory t k).IsNashEquilibrium (fun i j l => p j l.state i) :=
  (G.historyTree_isSubgamePerfect_iff s h 0 (fun i j l => p j l.state i)).mp hs t k hk

end Feedback

namespace UnreachableState

open DynamicGame

-- The only stage costs one for inaction in state true and zero otherwise.
noncomputable def game : DynamicGame 1 Bool (Unit → Bool) (Unit → ℝ) where
  transition _ x _ := x
  stageCost _ x a _ := if x && !(a ()) then 1 else 0
  terminalCost _ _ := 0

def idle : Fin 1 → Bool → Unit → Bool := fun _ _ _ => false

def start (x : Bool) : History Bool (Unit → Bool) 0 := ⟨Fin.elim0, x⟩

-- The fixed tree from false sees no profitable move.
example : (game.historyTree 0 (start false) 0).IsSubgamePerfect (feedbackPlan idle) := by
  change (game.historyTree (0 : Fin 1).castSucc (start false) 0).IsSubgamePerfect
    (historyPlan (fun i t h => idle t h.state i))
  rw [historyTree_isSubgamePerfect_castSucc, historyTree_isNashEquilibrium_iff]
  constructor
  · intro i d
    change game.costToGo _ (0 : Fin 1).castSucc (start false) i ≤
      game.costToGo _ (0 : Fin 1).castSucc (start false) i
    rw [costToGo_castSucc, costToGo_castSucc]
    erw [costToGo_last]
    exact le_rfl
  · intro a
    erw [historyTree_last]
    intro r q hq
    cases q
    exact fun _ _ => le_rfl

-- Phase 3C also tests the other starting state.
example : ¬game.IsFeedbackNash idle := by
  intro hn
  have h := hn 0 (start true) () (fun _ _ => true)
  change game.costToGo _ (0 : Fin 1).castSucc (start true) () ≤
    game.costToGo _ (0 : Fin 1).castSucc (start true) () at h
  rw [costToGo_castSucc, costToGo_castSucc] at h
  erw [costToGo_last] at h
  change (1 : ℝ) + 0 ≤ 0 + 0 at h
  norm_num at h

end UnreachableState
