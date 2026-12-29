module

public import GameTheoryLib.Repeated.StochasticFolk.Pure
public import GameTheoryLib.Repeated.StochasticFolk.Verification

import Mathlib.Tactic.Linarith

/-!
# Statewise self-generation without public randomization

Each action profile promises one continuation for each possible next
physical state. The automaton remembers the entire vector of promises
until the state is observed.
-/

namespace GameTheoryLib.StochasticGame

public section

open MathlibExtras Convexity

universe u v w

variable {N : Type u} {S : Type v} {A : N → Type w} (G : StochasticGame N S A)

/-- A pure public automaton uses no randomization beyond the physical transition. -/
@[expose] def Plan.Deterministic {W : Type*} (P : Plan S A W) : Prop :=
  ∀ z s a y, ∃ t, P.next z s a y = .single t

variable [DecidableEq N]

/-- Equilibrium payoffs of deterministic automata at a given physical state. -/
@[expose] def pureSPEPayoffs (s : S) : Set (N → ℝ) :=
  {v | ∃ (W : Type (max u v w)) (P : Plan S A W) (z : W),
    P.Deterministic ∧ P.IsSPE G ∧ P.value G z s = v}

/-- Enforce one pure move at the current state by promises contingent on
both the realized actions and the next state.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), p. 194. -/
@[expose] def Decomposable (V : S → Set (N → ℝ)) (s : S) (v : N → ℝ) : Prop :=
  ∃ (a : ∀ i, A i) (γ : (∀ i, A i) → ∀ y, V y),
    (∀ i, G.backup i (fun y => (γ a y).val i) s a = v i) ∧
    ∀ i (x : A i), let b := Function.update a i x
      G.backup i (fun y => (γ b y).val i) s b ≤ v i

variable [Finite N] [Finite S] [Finite (∀ i, A i)]

/-- A deterministic equilibrium decomposes its values on any family
containing all its continuation payoffs, state by state. -/
theorem Plan.decomposes {G : StochasticGame N S A} {W : Type*} (P : Plan S A W)
    (hp : P.Deterministic) (hs : P.IsSPE G) (z : W) (s : S) {V : S → Set (N → ℝ)}
    (hV : ∀ t y, P.value G t y ∈ V y) : G.Decomposable V s (P.value G z s) := by
  choose t ht using hp z s
  refine ⟨P.play z s, fun b y => ⟨_, hV (t b y) y⟩, fun i => ?_, fun i x => ?_⟩
  · have he := (P.value_eq G z s i).symm
    simpa only [Plan.eval, ht, iConvexComb_single, backup] using he
  · have he := (P.isSPE_iff G).mp hs z s i x
    simpa only [Plan.eval, ht, iConvexComb_single, backup] using he

/-- A deterministic equilibrium supplies a decomposition even after
action profiles and state transitions with probability zero. -/
theorem decomposable_of_mem_pureSPEPayoffs {s : S} {v : N → ℝ}
    (hv : v ∈ G.pureSPEPayoffs s) : G.Decomposable G.pureSPEPayoffs s v := by
  obtain ⟨W, P, z, hp, hs, rfl⟩ := hv
  exact P.decomposes hp hs z s fun t _ => ⟨W, P, t, hp, hs, rfl⟩

/-- Bounded, state-indexed self-generating promises yield pure subgame-perfect
payoffs. The bound rules out spurious unbounded solutions to the recursion.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Proposition 5.7.4. -/
theorem selfGeneration {V : S → Set (N → ℝ)} (hb : ∀ i, ∃ B, ∀ s, ∀ v ∈ V s, |v i| ≤ B)
    (h : ∀ s, ∀ v ∈ V s, G.Decomposable V s v) : V ≤ G.pureSPEPayoffs := by
  classical
  choose a γ hr hi using fun s (v : V s) => h s v v.property
  let W := ULift.{w} (∀ s, V s)
  let P : Plan S A W :=
    { play := fun z s => a s (z.down s)
      next := fun z s b _ => .single ⟨γ s (z.down s) b⟩ }
  let f (z : W) (s : S) (i : N) := (z.down s).val i
  have he (z : W) (s : S) (i : N) : P.value G z s i = f z s i := by
    obtain ⟨M, _, hm⟩ := G.exists_payoff_bound
    obtain ⟨B, hB⟩ := hb i
    have hu (z : W) (s) := abs_le.mp (P.abs_value_le G hm z s i)
    have hv (z : W) (s) : -B ≤ f z s i ∧ f z s i ≤ B :=
      abs_le.mp (hB s _ (z.down s).property)
    have hf (z : W) (s) : P.eval G (fun t y => f t y i) z s (P.play z s) i = f z s i := by
      simpa only [Plan.eval, P, f, iConvexComb_single, backup] using hr s (z.down s) i
    let F (p : W × S) := f p.1 p.2 i
    let H (p : W × S) := P.value G p.1 p.2 i
    apply le_antisymm
    · refine le_of_discounted_gap (f := H) (g := F) G.discount_lt_one ⟨M + B, ?_⟩ ?_ (z, s)
      · rintro ⟨t, y⟩; exact (hu t y).2.trans (by dsimp [F]; linarith [(hv t y).1])
      · rintro K hk ⟨t, y⟩
        dsimp only [F, H]
        rw [P.value_eq, ← hf]
        exact P.eval_le_add (fun w u => hk (w, u)) _ _ _ _
    · refine le_of_discounted_gap (f := F) (g := H) G.discount_lt_one ⟨M + B, ?_⟩ ?_ (z, s)
      · rintro ⟨t, y⟩; exact (hv t y).2.trans (by dsimp [H]; linarith [(hu t y).1])
      · rintro K hk ⟨t, y⟩
        dsimp only [F, H]
        rw [P.value_eq, ← hf]
        exact P.eval_le_add (fun w u => hk (w, u)) _ _ _ _
  have hs : P.IsSPE G := by
    apply Plan.NoOneShotGain.isSPE
    intro z s i x
    simp only [he]
    simpa only [Plan.eval, P, f, iConvexComb_single, backup] using hi s (z.down s) i x
  intro s v hv
  let u : V s := ⟨v, hv⟩
  let z : W := ⟨Function.update (γ s u (a s u)) s u⟩
  refine ⟨W, P, z, fun _ _ _ _ => ⟨_, rfl⟩, hs, funext fun i => ?_⟩
  simp [he, f, z, u]

/-- A deterministic equilibrium contributes its payoffs regardless of
the universe of its memory type. -/
theorem Plan.mem_pureSPEPayoffs {G : StochasticGame N S A} {W : Type*} (P : Plan S A W)
    (hp : P.Deterministic) (hs : P.IsSPE G) (z : W) (s : S) :
    P.value G z s ∈ G.pureSPEPayoffs s := by
  let V (y : S) := Set.range fun t => P.value G t y
  refine G.selfGeneration (V := V) ?_ ?_ s (Set.mem_range_self z)
  · obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
    intro i
    refine ⟨M, ?_⟩
    rintro y _ ⟨t, rfl⟩
    exact P.abs_value_le G hb t y i
  · rintro y _ ⟨t, rfl⟩
    exact P.decomposes hp hs t y fun u _ => Set.mem_range_self u

/-- Pure SPE payoffs are the greatest bounded self-generating family,
ordered by inclusion at each physical state.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), Corollary 5.7.1. -/
theorem isGreatest_pureSPEPayoffs :
    IsGreatest {V : S → Set (N → ℝ) | (∀ i, ∃ B, ∀ s, ∀ v ∈ V s, |v i| ≤ B) ∧
      ∀ s, ∀ v ∈ V s, G.Decomposable V s v} G.pureSPEPayoffs := by
  obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
  refine ⟨⟨fun i => ⟨M, ?_⟩, fun _ _ hv => G.decomposable_of_mem_pureSPEPayoffs hv⟩,
    fun _ h => G.selfGeneration h.1 h.2⟩
  rintro s _ ⟨_, P, z, _, _, rfl⟩
  exact P.abs_value_le G hb z s i

end

end GameTheoryLib.StochasticGame
