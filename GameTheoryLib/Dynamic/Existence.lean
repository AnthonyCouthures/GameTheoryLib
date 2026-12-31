module

public import GameTheoryLib.Dynamic.FeedbackNash
public import GameTheoryLib.Dynamic.Minimax

import Mathlib.Data.Fintype.Lattice

/-!
# Existence of feedback equilibria

The verification theorems assume an equilibrium of each stage game with the right cost to go. This
file constructs it. If the stage games have equilibria for all costs to go, then backward induction
gives a feedback equilibrium of the dynamic game.

One case needs no assumption on the stage games. If only one player moves at each time and state,
and all players have finitely many actions, then the mover chooses a cheapest action.
-/

namespace GameTheoryLib.DynamicGame

public section

variable {T : ℕ} {X C : Type*}

/-- Backward induction with a choice at each step. If each step has a choice for the values in `K`,
and the values it produces are in `K` again, then values and choices exist for the whole horizon. -/
private theorem exists_backward {S : Fin T → Type*} {V : Type*} {K : Fin (T + 1) → Set V} {v : V}
    (hv : v ∈ K (Fin.last T)) {r : (t : Fin T) → V → S t → V → Prop}
    (h : ∀ t, ∀ w ∈ K t.succ, ∃ p, ∃ w' ∈ K t.castSucc, r t w p w') :
    ∃ (W : Fin (T + 1) → V) (p : (t : Fin T) → S t),
      W (Fin.last T) = v ∧ ∀ t, r t (W t.succ) (p t) (W t.castSucc) := by
  choose! p w' hw' hr using h
  let W (s : Fin (T + 1)) : V := Fin.reverseInduction (motive := fun _ => V) v (fun t w => w' t w) s
  have hlast : W (Fin.last T) = v := by simp only [W, Fin.reverseInduction_last]
  have hstep (t : Fin T) : W t.castSucc = w' t (W t.succ) := by
    simp only [W, Fin.reverseInduction_castSucc]
  have hK (s : Fin (T + 1)) : W s ∈ K s := by
    induction s using Fin.reverseInduction with
    | last => rwa [hlast]
    | cast t ih => rw [hstep]; exact hw' t _ ih
  exact ⟨W, fun t => p t (W t.succ) (hK _), hlast, fun t => by rw [hstep]; exact hr t _ (hK _)⟩

section Nash

variable {N : Type*} {A : N → Type*} [DecidableEq N] [Add C] [Preorder C] [AddLeftMono C]
  {G : DynamicGame T X (∀ i, A i) (N → C)}

/-- **Existence of feedback Nash equilibria.** The set `K t` contains possible costs to go at time
`t`. Suppose that for each cost to go in `K (t + 1)`, the stage games at time `t` have equilibria at
all states, and that the costs under these equilibria are in `K t`. Then the game has a feedback
Nash equilibrium.

The set can record properties that the stage games need, such as convexity.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Theorem 6.6. -/
theorem exists_isFeedbackNash_of_mem {K : Fin (T + 1) → Set (X → N → C)}
    (hT : G.terminalCost ∈ K (Fin.last T))
    (h : ∀ t, ∀ v ∈ K t.succ, ∃ p : X → ∀ i, A i,
      (∀ x, (G.stageGame t x v).IsNashEquilibrium (p x)) ∧
        (fun x => G.stageCost t x (p x) + v (G.transition t x (p x))) ∈ K t.castSucc) :
    ∃ p, G.IsFeedbackNash p := by
  obtain ⟨V, p, hV, hp⟩ := exists_backward (S := fun _ => X → ∀ i, A i) (r := fun t v p v' =>
    (∀ x, (G.stageGame t x v).IsNashEquilibrium (p x)) ∧
      ∀ x, G.stageCost t x (p x) + v (G.transition t x (p x)) = v' x) hT
    fun t v hv => (h t v hv).imp fun p hp => ⟨_, hp.2, hp.1, fun _ => rfl⟩
  exact ⟨p, G.isFeedbackNash_of_stageNash hV (fun t => (hp t).1) fun t => (hp t).2⟩

/-- If the stage games have equilibria for all costs to go, then the game has a feedback Nash
equilibrium.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
§6.2.2, Theorem 6.6. -/
theorem exists_isFeedbackNash (h : ∀ t x v, ∃ a, (G.stageGame t x v).IsNashEquilibrium a) :
    ∃ p, G.IsFeedbackNash p :=
  exists_isFeedbackNash_of_mem (K := fun _ => Set.univ) (Set.mem_univ _) fun t v _ => by
    choose p hp using fun x => h t x v
    exact ⟨p, hp, Set.mem_univ _⟩

end Nash

/-- **Games in which one player moves at a time.** At each time and state, only the action of the
player `mover t x` affects the next state and the costs. If all players have finitely many actions,
then the game has a feedback Nash equilibrium. There can be any number of players and states.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 7.9, for finite game trees with
perfect information. -/
theorem exists_isFeedbackNash_of_mover {N : Type*} {A : N → Type*} [DecidableEq N]
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)] [Add C] [LinearOrder C] [AddLeftMono C]
    {G : DynamicGame T X (∀ i, A i) (N → C)} (mover : Fin T → X → N)
    (htrans : ∀ t x a b, a (mover t x) = b (mover t x) → G.transition t x a = G.transition t x b)
    (hcost : ∀ t x a b, a (mover t x) = b (mover t x) → G.stageCost t x a = G.stageCost t x b) :
    ∃ p, G.IsFeedbackNash p := by
  refine exists_isFeedbackNash fun t x v => ?_
  let a₀ : ∀ i, A i := fun _ => Classical.arbitrary _
  let i := mover t x
  let cost (b : A i) : C := G.stageCost t x (Function.update a₀ i b) i +
    v (G.transition t x (Function.update a₀ i b)) i
  obtain ⟨b, hb⟩ := Finite.exists_min cost
  refine ⟨Function.update a₀ i b, fun j d => ?_⟩
  change A j at d
  change G.stageCost t x (Function.update a₀ i b) j +
      v (G.transition t x (Function.update a₀ i b)) j ≤
    G.stageCost t x (Function.update (Function.update a₀ i b) j d) j +
      v (G.transition t x (Function.update (Function.update a₀ i b) j d)) j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_idem]
    exact hb d
  · have he : Function.update a₀ i b (mover t x) =
        Function.update (Function.update a₀ i b) j d (mover t x) :=
      (Function.update_of_ne (Ne.symm hj) d _).symm
    rw [← hcost t x _ _ he, ← htrans t x _ _ he]

section Saddle

variable {U W : Type*} [Add C] [Preorder C] [AddLeftMono C] {G : DynamicGame T X (U × W) C}

/-- **Existence of feedback saddles.** The set `K t` contains possible costs to go at time `t`.
Suppose that for each cost to go in `K (t + 1)`, the continuation games at time `t` have saddle
points at all states, and that their values are in `K t`. Then the game has a feedback saddle.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
Corollary 6.2. -/
theorem exists_isFeedbackSaddle_of_mem {K : Fin (T + 1) → Set (X → C)}
    (hT : G.terminalCost ∈ K (Fin.last T))
    (h : ∀ t, ∀ v ∈ K t.succ, ∃ (p : X → U) (q : X → W),
      (∀ x, (G.continuationGame t x v).IsSaddlePoint (p x) (q x)) ∧
        (fun x => (G.continuationGame t x v).cost (p x) (q x)) ∈ K t.castSucc) :
    ∃ p q, G.IsFeedbackSaddle p q := by
  obtain ⟨V, p, hV, hp⟩ := exists_backward (S := fun _ => (X → U) × (X → W)) (r := fun t v p v' =>
    (∀ x, (G.continuationGame t x v).IsSaddlePoint (p.1 x) (p.2 x)) ∧
      ∀ x, (G.continuationGame t x v).cost (p.1 x) (p.2 x) = v' x) hT fun t v hv => by
    obtain ⟨p, q, hs, hK⟩ := h t v hv
    exact ⟨(p, q), _, hK, hs, fun _ => rfl⟩
  exact ⟨fun t => (p t).1, fun t => (p t).2,
    G.isFeedbackSaddle_of_stageSaddle hV (fun t => (hp t).1) fun t => (hp t).2⟩

/-- If the continuation games have saddle points for all costs to go, then the game has a feedback
saddle.

Reference: Başar & Olsder, *Dynamic Noncooperative Game Theory* (2nd ed.),
Corollary 6.2. -/
theorem exists_isFeedbackSaddle
    (h : ∀ t x v, ∃ u w, (G.continuationGame t x v).IsSaddlePoint u w) :
    ∃ p q, G.IsFeedbackSaddle p q :=
  exists_isFeedbackSaddle_of_mem (K := fun _ => Set.univ) (Set.mem_univ _) fun t v _ => by
    choose p q hs using fun x => h t x v
    exact ⟨p, q, hs, Set.mem_univ _⟩

end Saddle

end

end GameTheoryLib.DynamicGame
