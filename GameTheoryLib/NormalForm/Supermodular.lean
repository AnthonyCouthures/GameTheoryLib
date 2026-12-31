module

public import GameTheoryLib.NormalForm.TwoPlayer
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Order.FixedPoints
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Supermodular games

In a supermodular game each action set is a lattice, and a higher profile of the opponents makes
a higher own action more attractive. Best responses then move up with the opponents' actions, and
Tarski's fixed-point theorem gives a greatest and a least pure Nash equilibrium. Payoffs need not
be concave, and actions need not form a convex set.

If raising the opponents' actions makes a higher own action less attractive, the game is
submodular. A two-player submodular game becomes supermodular when one player's order is
reversed, so it has a pure Nash equilibrium. This fails for three players, as
`GameTheoryLib.Examples.CyclicSubmodular` shows.
-/

namespace GameTheoryLib

public section

namespace StrategicGame

variable {N : Type*} [DecidableEq N] {G : StrategicGame N ℝ}

/-- A game is supermodular if each payoff is supermodular in the player's own action and has
increasing differences in the own action and the profile.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Definition 57. -/
structure IsSupermodular (G : StrategicGame N ℝ) [∀ i, Lattice (G.strategy i)] : Prop where
  /-- Own payoffs are supermodular in the own action. -/
  supermodular : ∀ (σ : G.Profile) (i : N) (a b : G.strategy i),
    G.payoff (deviate σ i a) i + G.payoff (deviate σ i b) i ≤
      G.payoff (deviate σ i (a ⊔ b)) i + G.payoff (deviate σ i (a ⊓ b)) i
  /-- The gain from a higher own action grows with the profile of the others. -/
  increasing_differences : ∀ ⦃σ τ : G.Profile⦄, σ ≤ τ → ∀ (i : N) ⦃a b : G.strategy i⦄, a ≤ b →
    G.payoff (deviate σ i b) i - G.payoff (deviate σ i a) i ≤
      G.payoff (deviate τ i b) i - G.payoff (deviate τ i a) i

/-- When every action set is a chain, increasing differences are enough. -/
theorem IsSupermodular.of_total [∀ i, Lattice (G.strategy i)]
    (ht : ∀ (i : N) (a b : G.strategy i), a ≤ b ∨ b ≤ a)
    (h : ∀ ⦃σ τ : G.Profile⦄, σ ≤ τ → ∀ (i : N) ⦃a b : G.strategy i⦄, a ≤ b →
      G.payoff (deviate σ i b) i - G.payoff (deviate σ i a) i ≤
        G.payoff (deviate τ i b) i - G.payoff (deviate τ i a) i) : G.IsSupermodular where
  supermodular σ i a b := by
    rcases ht i a b with hab | hab
    · rw [sup_eq_right.mpr hab, inf_eq_left.mpr hab, add_comm]
    · rw [sup_eq_left.mpr hab, inf_eq_right.mpr hab]
  increasing_differences := h

section Lattice

variable [∀ i, Lattice (G.strategy i)]

/-- **Best responses move up with the opponents' actions.** Suppose that `a` is a best response
at `σ` for the payoffs of `G`, that `b` is a best response at a higher profile `τ` for payoffs `v`,
and that own increments are larger under `v`. Then the join of `a` and `b` is a best response at
`τ`, and their meet is one at `σ`. -/
theorem IsSupermodular.sup_inf_isBestResponse (hG : G.IsSupermodular)
    {v : G.Profile → N → ℝ}
    (hv : ∀ (σ : G.Profile) (i : N) ⦃a b : G.strategy i⦄, a ≤ b →
      G.payoff (deviate σ i b) i - G.payoff (deviate σ i a) i ≤
        v (deviate σ i b) i - v (deviate σ i a) i)
    {σ τ : G.Profile} (hστ : σ ≤ τ) {i : N} {a b : G.strategy i}
    (ha : G.IsBestResponse σ i a) (hb : ∀ c, v (deviate τ i c) i ≤ v (deviate τ i b) i) :
    (∀ c, v (deviate τ i c) i ≤ v (deviate τ i (a ⊔ b)) i) ∧ G.IsBestResponse σ i (a ⊓ b) := by
  have h₁ := hG.supermodular σ i a b
  have h₂ := hG.increasing_differences hστ i (le_sup_right : b ≤ a ⊔ b)
  have h₃ := hv τ i (le_sup_right : b ≤ a ⊔ b)
  have h₄ := ha (a ⊓ b)
  have h₅ := hb (a ⊔ b)
  exact ⟨fun c => (hb c).trans (by linarith), fun c => (ha c).trans (by linarith)⟩

variable [∀ i, TopologicalSpace (G.strategy i)] [∀ i, CompactSpace (G.strategy i)]

omit [∀ i, Lattice (G.strategy i)] in
/-- Best responses exist and form a compact set. -/
private theorem isBestResponse_nonempty_isClosed [∀ i, Nonempty (G.strategy i)]
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i)
    (σ : G.Profile) (i : N) :
    {a | G.IsBestResponse σ i a}.Nonempty ∧ IsClosed {a | G.IsBestResponse σ i a} := by
  obtain ⟨a, _, ha⟩ := ((hc σ i).upperSemicontinuousOn Set.univ).exists_isMaxOn
    Set.univ_nonempty isCompact_univ
  have ha' : G.IsBestResponse σ i a := fun b => ha (Set.mem_univ b)
  refine ⟨⟨a, ha'⟩, ?_⟩
  convert (upperSemicontinuous_iff_isClosed_preimage.mp (hc σ i)) (G.payoff (deviate σ i a) i)
    using 1
  exact Set.ext fun b => ⟨fun h => h a, fun h c => (ha' c).trans h⟩

/-- A nonempty closed set in a compact space that is closed under joins has a greatest element. -/
private theorem exists_isGreatest {L : Type*} [Lattice L] [TopologicalSpace L] [CompactSpace L]
    [ClosedIciTopology L] {s : Set L} (hs : s.Nonempty) (hcl : IsClosed s)
    (hsup : ∀ a ∈ s, ∀ b ∈ s, a ⊔ b ∈ s) : ∃ a, IsGreatest s a := by
  have := hs.to_subtype
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun b : s => s ∩ Set.Ici b.val)
    (fun b c => ⟨⟨_, hsup b b.2 c c.2⟩,
      Set.inter_subset_inter_right _ (Set.Ici_subset_Ici.mpr le_sup_left),
      Set.inter_subset_inter_right _ (Set.Ici_subset_Ici.mpr le_sup_right)⟩)
    (fun b => ⟨b, b.2, le_rfl⟩) (fun b => (hcl.inter isClosed_Ici).isCompact)
    fun b => hcl.inter isClosed_Ici
  rw [Set.mem_iInter] at ha
  exact ⟨a, (ha ⟨_, hs.some_mem⟩).1, fun b hb => (ha ⟨b, hb⟩).2⟩

/-- Every player has a greatest best response to each profile. -/
theorem IsSupermodular.exists_isGreatest_isBestResponse [∀ i, Nonempty (G.strategy i)]
    [∀ i, ClosedIciTopology (G.strategy i)] (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i)
    (σ : G.Profile) (i : N) : ∃ a, IsGreatest {a | G.IsBestResponse σ i a} a :=
  have h := isBestResponse_nonempty_isClosed hc σ i
  exists_isGreatest h.1 h.2 fun _ ha _ hb =>
    (hG.sup_inf_isBestResponse (fun _ _ _ _ _ => le_rfl) le_rfl ha hb).1

/-- Every player has a least best response to each profile. -/
theorem IsSupermodular.exists_isLeast_isBestResponse [∀ i, Nonempty (G.strategy i)]
    [∀ i, ClosedIicTopology (G.strategy i)] (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i)
    (σ : G.Profile) (i : N) : ∃ a, IsLeast {a | G.IsBestResponse σ i a} a :=
  have h := isBestResponse_nonempty_isClosed hc σ i
  have : CompactSpace (G.strategy i)ᵒᵈ := inferInstanceAs (CompactSpace (G.strategy i))
  exists_isGreatest (L := (G.strategy i)ᵒᵈ) h.1 h.2 fun _ ha _ hb =>
    (hG.sup_inf_isBestResponse (fun _ _ _ _ _ => le_rfl) le_rfl ha hb).2

end Lattice

section CompleteLattice

variable [∀ i, CompleteLattice (G.strategy i)] [∀ i, TopologicalSpace (G.strategy i)]
  [∀ i, CompactSpace (G.strategy i)]

/-- **A supermodular game has a greatest pure Nash equilibrium.** It is also the greatest profile
at which every player has a best response at least as high as the current action.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 59, which states existence and refers to Topkis for the proof. -/
theorem IsSupermodular.exists_isGreatest_isNashEquilibrium
    [∀ i, ClosedIciTopology (G.strategy i)] (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i) :
    ∃ σ, G.IsNashEquilibrium σ ∧
      IsGreatest {τ | ∀ i, ∃ a, G.IsBestResponse τ i a ∧ τ i ≤ a} σ := by
  choose F hF using hG.exists_isGreatest_isBestResponse hc
  let f : G.Profile →o G.Profile := ⟨F, fun σ τ h i => le_sup_left.trans
    ((hF τ i).2 (hG.sup_inf_isBestResponse (fun _ _ _ _ _ => le_rfl) h (hF σ i).1 (hF τ i).1).1)⟩
  have hfix : F f.gfp = f.gfp := f.map_gfp
  have hbr (i : N) : G.IsBestResponse f.gfp i (f.gfp i) := by
    have h := (hF f.gfp i).1
    rwa [congrFun hfix i] at h
  refine ⟨f.gfp, isNashEquilibrium_iff_isBestResponse.mpr hbr,
    fun i => ⟨_, hbr i, le_rfl⟩, fun τ hτ => f.le_gfp fun i => ?_⟩
  obtain ⟨a, ha, hle⟩ := hτ i
  exact hle.trans ((hF τ i).2 ha)

/-- **A supermodular game has a least pure Nash equilibrium.** It is also the least profile at
which every player has a best response at most as high as the current action. -/
theorem IsSupermodular.exists_isLeast_isNashEquilibrium
    [∀ i, ClosedIicTopology (G.strategy i)] (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i) :
    ∃ σ, G.IsNashEquilibrium σ ∧
      IsLeast {τ | ∀ i, ∃ a, G.IsBestResponse τ i a ∧ a ≤ τ i} σ := by
  choose F hF using hG.exists_isLeast_isBestResponse hc
  let f : G.Profile →o G.Profile := ⟨F, fun σ τ h i => ((hF σ i).2
    (hG.sup_inf_isBestResponse (fun _ _ _ _ _ => le_rfl) h (hF σ i).1 (hF τ i).1).2).trans
      inf_le_right⟩
  have hfix : F f.lfp = f.lfp := f.map_lfp
  have hbr (i : N) : G.IsBestResponse f.lfp i (f.lfp i) := by
    have h := (hF f.lfp i).1
    rwa [congrFun hfix i] at h
  refine ⟨f.lfp, isNashEquilibrium_iff_isBestResponse.mpr hbr,
    fun i => ⟨_, hbr i, le_rfl⟩, fun τ hτ => f.lfp_le fun i => ?_⟩
  obtain ⟨a, ha, hle⟩ := hτ i
  exact ((hF τ i).2 ha).trans hle

/-- Every pure Nash equilibrium of a supermodular game lies between two pure Nash equilibria. -/
theorem IsSupermodular.exists_isNashEquilibrium_bounds
    [∀ i, ClosedIciTopology (G.strategy i)] [∀ i, ClosedIicTopology (G.strategy i)]
    (hG : G.IsSupermodular)
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => G.payoff (deviate σ i a) i) :
    ∃ σ τ, G.IsNashEquilibrium σ ∧ G.IsNashEquilibrium τ ∧
      ∀ υ, G.IsNashEquilibrium υ → σ ≤ υ ∧ υ ≤ τ := by
  obtain ⟨σ, hσ, hl⟩ := hG.exists_isLeast_isNashEquilibrium hc
  obtain ⟨τ, hτ, hg⟩ := hG.exists_isGreatest_isNashEquilibrium hc
  exact ⟨σ, τ, hσ, hτ, fun υ hυ =>
    ⟨hl.2 fun i => ⟨_, isNashEquilibrium_iff_isBestResponse.mp hυ i, le_rfl⟩,
      hg.2 fun i => ⟨_, isNashEquilibrium_iff_isBestResponse.mp hυ i, le_rfl⟩⟩⟩

/-- **The greatest equilibrium rises with the incentives.** Suppose that payoffs `v` reward every
increase of the own action at least as much as those of `G`. Then the greatest equilibrium under
`v` is above every equilibrium of `G`. Only the game with payoffs `v` has to be continuous. -/
theorem IsSupermodular.exists_isNashEquilibrium_ge
    [∀ i, ClosedIciTopology (G.strategy i)] (hG : G.IsSupermodular)
    {v : G.Profile → N → ℝ} (hV : IsSupermodular (⟨G.strategy, v⟩ : StrategicGame N ℝ))
    (hc : ∀ (σ : G.Profile) (i : N),
      UpperSemicontinuous fun a : G.strategy i => v (deviate σ i a) i)
    (hv : ∀ (σ : G.Profile) (i : N) ⦃a b : G.strategy i⦄, a ≤ b →
      G.payoff (deviate σ i b) i - G.payoff (deviate σ i a) i ≤
        v (deviate σ i b) i - v (deviate σ i a) i) :
    ∃ τ : G.Profile, IsNashEquilibrium (⟨G.strategy, v⟩ : StrategicGame N ℝ) τ ∧
      ∀ σ, G.IsNashEquilibrium σ → σ ≤ τ := by
  obtain ⟨τ, hτ, hg⟩ := hV.exists_isGreatest_isNashEquilibrium hc
  refine ⟨τ, hτ, fun σ hσ => hg.2 fun i => ?_⟩
  obtain ⟨b, hb, -⟩ := hV.exists_isGreatest_isBestResponse hc σ i
  exact ⟨σ i ⊔ b, (hG.sup_inf_isBestResponse hv le_rfl
    (isNashEquilibrium_iff_isBestResponse.mp hσ i) hb).1, le_sup_left⟩

end CompleteLattice

end StrategicGame

namespace TwoPlayerGame

universe u

variable {A B : Type u} [CompleteLattice A] [CompleteLattice B] [TopologicalSpace A]
  [TopologicalSpace B] [CompactSpace A] [CompactSpace B] {G : TwoPlayerGame A B ℝ}

/-- **A two-player submodular game has a pure Nash equilibrium.** Each payoff is supermodular in
the own action, and a higher action of the opponent makes a higher own action less attractive.
One equilibrium gives the row player the highest equilibrium action and the column player the
lowest one.

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 59, which claims existence for any number of players. -/
theorem exists_isNashEquilibrium_of_submodular [ClosedIciTopology A] [ClosedIicTopology B]
    (h₁ : ∀ a a' b, G.payoff₁ a b + G.payoff₁ a' b ≤ G.payoff₁ (a ⊔ a') b + G.payoff₁ (a ⊓ a') b)
    (h₂ : ∀ a b b', G.payoff₂ a b + G.payoff₂ a b' ≤ G.payoff₂ a (b ⊔ b') + G.payoff₂ a (b ⊓ b'))
    (hd₁ : ∀ ⦃a a'⦄, a ≤ a' → Antitone fun b => G.payoff₁ a' b - G.payoff₁ a b)
    (hd₂ : ∀ ⦃b b'⦄, b ≤ b' → Antitone fun a => G.payoff₂ a b' - G.payoff₂ a b)
    (hc₁ : ∀ b, UpperSemicontinuous fun a => G.payoff₁ a b)
    (hc₂ : ∀ a, UpperSemicontinuous fun b => G.payoff₂ a b) :
    ∃ a b, G.toStrategicGame.IsNashEquilibrium (G.profile a b) ∧
      ∀ a' b', G.toStrategicGame.IsNashEquilibrium (G.profile a' b') → a' ≤ a ∧ b ≤ b' := by
  -- Reversing the order of the column player makes the game supermodular.
  let H : StrategicGame TwoPlayer ℝ :=
    TwoPlayerGame.toStrategicGame (A := A) (B := Bᵒᵈ) ⟨G.payoff₁, G.payoff₂⟩
  let _ : ∀ i, CompleteLattice (H.strategy i)
    | .row => (inferInstance : CompleteLattice A)
    | .col => (inferInstance : CompleteLattice Bᵒᵈ)
  let _ : ∀ i, TopologicalSpace (H.strategy i)
    | .row => (inferInstance : TopologicalSpace A)
    | .col => (inferInstance : TopologicalSpace Bᵒᵈ)
  have _ : ∀ i, CompactSpace (H.strategy i)
    | .row => (inferInstance : CompactSpace A)
    | .col => (inferInstance : CompactSpace B)
  have _ : ∀ i, ClosedIciTopology (H.strategy i)
    | .row => (inferInstance : ClosedIciTopology A)
    | .col => (inferInstance : ClosedIciTopology Bᵒᵈ)
  have hH : H.IsSupermodular := by
    refine ⟨fun σ i => ?_, fun σ τ hστ i => ?_⟩
    · cases i with
      | row => exact fun a a' => h₁ a a' (σ .col)
      | col => exact fun b b' => (h₂ (σ .row) b b').trans_eq (add_comm _ _)
    · cases i with
      | row => exact fun a a' h => hd₁ h (hστ .col)
      | col =>
        intro b b' h
        have := @hd₂ b' b h _ _ (hστ .row)
        change G.payoff₂ (σ .row) b' - G.payoff₂ (σ .row) b ≤
          G.payoff₂ (τ .row) b' - G.payoff₂ (τ .row) b
        dsimp only at this
        linarith
  obtain ⟨σ, hσ, hg⟩ := hH.exists_isGreatest_isNashEquilibrium fun σ i => by
    cases i with
    | row => exact hc₁ (σ .col)
    | col => exact hc₂ (σ .row)
  refine ⟨σ .row, σ .col, ?_, fun a' b' h => ?_⟩
  · have : G.profile (σ .row) (σ .col) = σ := by
      funext i
      cases i <;> rfl
    rw [this]
    exact hσ
  · have hle := hg.2
    have := @hle (G.profile a' b') fun i =>
      ⟨_, StrategicGame.isNashEquilibrium_iff_isBestResponse.mp h i, le_rfl⟩
    exact ⟨this .row, this .col⟩

end TwoPlayerGame

end

end GameTheoryLib
