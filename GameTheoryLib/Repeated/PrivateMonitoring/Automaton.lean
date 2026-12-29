module

public import GameTheoryLib.Repeated.PrivateMonitoring.Strategies

/-!
# Local automata and belief-free play

A local state may be a finite memory, a promised payoff, or the entire
private history. Indexing the state spaces by date synchronizes time
without revealing any state to any other player.
-/

namespace GameTheoryLib.PrivateGame

@[expose] public section

variable {N : Type*} {Z : N → Type*} {G : PrivateGame N Z}
  {W : ℕ → N → Type*}

/-- Each player acts on their own state and updates it with their own observation.
Constant state spaces and rules give ordinary stationary automata.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Remark 12.2.3. -/
structure Plan (G : PrivateGame N Z) (W : ℕ → N → Type*) where
  /-- Local behavioral prescription. -/
  play : ∀ t i, W t i → MixedStrategy (G.game.stage.strategy i)
  /-- Local transition including the realized own action. -/
  next : ∀ t i, W t i → G.Observation i → W (t + 1) i

/-- Store the complete private histories in the local states. -/
def ofHistory (G : PrivateGame N Z) (σ : G.Profile) : G.Plan (fun t i => G.History i t) where
  play t i h := σ i t h
  next _ _ h z := Fin.snoc h z

namespace Plan

variable (A : G.Plan W)

/-- Read a private continuation history, beginning in a specified state. -/
def strategy (i : N) (t : ℕ) (s : W t i) : G.Strategy i
  | 0, _ => A.play t i s
  | n + 1, h => strategy i (t + 1) (A.next t i s (h 0)) n (Fin.tail h)

/-- Private strategies induced by an arbitrary tuple of initial states. -/
def profile (t : ℕ) (w : ∀ i, W t i) : G.Profile := fun i => A.strategy i t (w i)

/-- The simultaneous stage prescriptions at a tuple of states. -/
def action (t : ℕ) (w : ∀ i, W t i) : ∀ i, MixedStrategy (G.game.stage.strategy i) :=
  fun i => A.play t i (w i)

/-- Advance every local state using its own component of the outcome. -/
def step (t : ℕ) (w : ∀ i, W t i) (o : G.Outcome) : ∀ i, W (t + 1) i :=
  fun i => A.next t i (w i) (G.observe i o)

@[simp]
theorem action_profile (t : ℕ) (w : ∀ i, W t i) :
    G.action (A.profile t w) = A.action t w := rfl

@[simp]
theorem after_profile (t : ℕ) (w : ∀ i, W t i) (o : G.Outcome) :
    G.after (A.profile t w) o = A.profile (t + 1) (A.step t w o) := by
  funext i n h
  simp [after, profile, strategy, step]

/-- Joint state reached along an arbitrary realized path. -/
def run (t : ℕ) (w : ∀ i, W t i) : {n : ℕ} → (Fin n → G.Outcome) → ∀ i, W (t + n) i
  | 0, _ => w
  | n + 1, h => A.step (t + n) (run t w (Fin.init h)) (h (Fin.last n))

@[simp]
theorem run_snoc (t : ℕ) (w : ∀ i, W t i) {n : ℕ} (h : Fin n → G.Outcome) (o : G.Outcome) :
    A.run t w (Fin.snoc h o) = A.step (t + n) (A.run t w h) o := by
  simp [run]

@[simp]
theorem tails_profile (t : ℕ) (w : ∀ i, W t i) {n : ℕ} (h : Fin n → G.Outcome) :
    G.tails (A.profile t w) h = A.profile (t + n) (A.run t w h) := by
  induction h using Fin.snocInduction with
  | elim0 => rfl
  | snoc h o ih =>
    rw [tails_snoc, ih, after_profile, run_snoc]
    rfl

end Plan

private theorem strategy_cast (σ : G.Profile) (i : N) {n m : ℕ} (e : n = m)
    (h : G.History i m) : σ i n (h ∘ Fin.cast e) = σ i m h := by
  subst m
  rfl

/-- Restarting the full-history automaton appends the new private history
to the player's own prefix. -/
theorem profile_ofHistory (σ : G.Profile) (t : ℕ) (h : ∀ i, G.History i t) (i : N)
    (n : ℕ) (k : G.History i n) :
    (G.ofHistory σ).profile t h i n k = σ i (t + n) (Fin.append (h i) k) := by
  unfold Plan.profile
  generalize h i = u
  clear h
  induction k using Fin.consInduction generalizing t with
  | elim0 => rw [Fin.append_elim0]; rfl
  | cons x k ih =>
    rw [Plan.strategy, Fin.cons_zero, Fin.tail_cons, ih, ← strategy_cast σ i
      (Nat.succ_add_eq_add_succ ..) (Fin.append u (Fin.cons x k)), ← Fin.append_left_snoc]
    rfl

@[simp]
theorem profile_ofHistory_empty (σ : G.Profile) :
    (G.ofHistory σ).profile 0 (fun _ => Fin.elim0) = σ := by
  funext i n h
  rw [profile_ofHistory, Fin.elim0_append, strategy_cast σ i]

variable [Fintype N] [DecidableEq N] [Finite G.game.stage.Profile] [Finite (∀ i, Z i)]

/-- Expected continuation payoff at a tuple of private states. -/
noncomputable def Plan.payoff (A : G.Plan W) (t : ℕ) (w : ∀ i, W t i) : N → ℝ :=
  G.payoff (A.profile t w)

/-- Every tuple of contemporaneous local states gives mutual best replies.
For inclusive stationary automata this is the textbook all-state criterion.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Definition 14.1.2. -/
def Plan.IsBeliefFree (A : G.Plan W) : Prop :=
  ∀ t w, G.strategicForm.IsNashEquilibrium (A.profile t w)

/-- Mutual best replies at every tuple of same-date private histories,
including histories reached by deviations or having zero probability.

Reference: Ely, Hörner & Olszewski, *Belief-Free Equilibria in Repeated Games*
(2005), Definition 1. -/
def IsBeliefFree (G : PrivateGame N Z) [Finite G.game.stage.Profile] (σ : G.Profile) : Prop :=
  (G.ofHistory σ).IsBeliefFree

/-- Payoffs from the empty histories of belief-free profiles. -/
def beliefFreePayoffs (G : PrivateGame N Z) [Finite G.game.stage.Profile] : Set (N → ℝ) :=
  {v | ∃ σ, G.IsBeliefFree σ ∧ G.payoff σ = v}

namespace Plan

variable {A : G.Plan W}

/-- The all-state test implies the history test from any initial tuple.
Even a tuple of incompatible private records determines a tuple of states. -/
theorem IsBeliefFree.profile (ha : A.IsBeliefFree) (t : ℕ) (w : ∀ i, W t i) :
    G.IsBeliefFree (A.profile t w) := by
  intro n h
  let B := G.ofHistory (A.profile t w)
  suffices ∃ u, B.profile n h = A.profile (t + n) u by
    obtain ⟨u, hu⟩ := this
    exact hu.symm ▸ ha (t + n) u
  induction n with
  | zero =>
    have he : h = fun _ => Fin.elim0 := Subsingleton.elim _ _
    exact ⟨w, he.symm ▸ profile_ofHistory_empty _⟩
  | succ n ih =>
    let k : ∀ i, G.History i n := fun i => Fin.init (h i)
    let o : G.Outcome := (fun i => (h i (Fin.last n)).1, fun i => (h i (Fin.last n)).2)
    obtain ⟨u, hu⟩ := ih k
    have hh : B.step n k o = h := by
      funext i
      exact Fin.snoc_init_self (h i)
    refine ⟨A.step (t + n) u o, ?_⟩
    rw [← hh, ← after_profile, hu, after_profile]
    rfl

/-- At fixed opponents' states, every own initial state attains the same payoff.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Lemma 14.1.1. -/
theorem IsBeliefFree.payoff_eq (ha : A.IsBeliefFree) {t : ℕ} (u w : ∀ i, W t i) (i : N)
    (h : ∀ j, j ≠ i → u j = w j) : A.payoff t u i = A.payoff t w i := by
  have le (s r : ∀ i, W t i) (hs : ∀ j, j ≠ i → s j = r j) :
      A.payoff t s i ≤ A.payoff t r i := by
    have he : Function.update (A.profile t r) i (A.profile t s i) = A.profile t s :=
      Function.update_eq_iff.mpr ⟨rfl, fun j hj => congrArg (A.strategy j t) (hs j hj).symm⟩
    have hd := ha t r i (A.profile t s i)
    change G.payoff (Function.update (A.profile t r) i (A.profile t s i)) i ≤ _ at hd
    rw [he] at hd
    exact hd
  exact le_antisymm (le u w h) (le w u fun j hj => (h j hj).symm)

end Plan

end

end GameTheoryLib.PrivateGame
