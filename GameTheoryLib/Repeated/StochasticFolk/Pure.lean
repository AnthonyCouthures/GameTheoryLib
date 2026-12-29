module

public import GameTheoryLib.Repeated.StochasticFolk.Plan
public import GameTheoryLib.Repeated.Discounted.PureMinmax

/-!
# Pure strategies and statewise security levels

At each public history the current state is known before players act.
Pure strategies may use all previous states and realized action profiles.
The pure minmax therefore ranges over complete contingent strategies.
-/

namespace GameTheoryLib.StochasticGame

@[expose] public section

open MathlibExtras Convexity

variable {N S : Type*} {A : N → Type*}

/-- A pure strategy for each player, with past moves in chronological order. -/
abbrev Pure (S : Type*) (A : N → Type*) :=
  ∀ i, List (S × (∀ j, A j)) → S → A i

/-- Play a pure stationary policy at all histories. -/
def purePolicy (a : S → ∀ i, A i) : Pure S A := fun i _ s => a s i

/-- Current prescription of a pure profile. -/
def prescribe (σ : Pure S A) (s : S) : ∀ i, A i := fun i => σ i [] s

/-- Continue with the residual profile after the realized actions. -/
def residual (σ : Pure S A) (s : S) (a : ∀ i, A i) : Pure S A :=
  fun i h => σ i ((s, a) :: h)

/-- The pure continuation profile itself is a public memory. -/
noncomputable def purePlan (S : Type*) (A : N → Type*) : Plan S A (Pure S A) where
  play := prescribe
  next σ s a _ := .single (residual σ s a)

variable (G : StochasticGame N S A)

/-- Normalized value from the given initial state. -/
noncomputable abbrev pureValue (σ : Pure S A) (s : S) (i : N) : ℝ :=
  (purePlan S A).value G σ s i

/-- Strategic form with all pure history-dependent strategies. -/
noncomputable def pureGame (s : S) : StrategicGame N ℝ where
  strategy i := List (S × (∀ j, A j)) → S → A i
  payoff σ := G.pureValue σ s

/-- Pure minmax over the entire dynamic game starting in state `s`.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (5.7.2). -/
noncomputable def pureMinmax [DecidableEq N] (i : N) (s : S) : ℝ :=
  (G.pureGame s).pureMinmax i

/-- One step with a scalar continuation indexed by the next physical state. -/
noncomputable def backup (i : N) (v : S → ℝ) (s : S) (a : ∀ i, A i) : ℝ :=
  (1 - G.discount) * G.payoff s a i + G.discount * (G.transition s a).iConvexComb v

/-- Discounting shrinks additive errors in physical-state continuations. -/
theorem backup_le_add {v u : S → ℝ} {K : ℝ} (h : ∀ y, v y ≤ u y + K)
    (i : N) (s : S) (a : ∀ i, A i) :
    G.backup i v s a ≤ G.backup i u s a + G.discount * K := by
  unfold backup
  rw [add_assoc, ← mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (iConvexComb_le_add _ fun y _ => h y)
    G.discount_nonneg)

variable [Finite S]

/-- Subsolutions are below supersolutions for a given stationary policy. -/
theorem le_of_backup (f g : S → ℝ) (i : N) (a : S → ∀ j, A j)
    (hf : ∀ s, f s ≤ G.backup i f s (a s)) (hg : ∀ s, G.backup i g s (a s) ≤ g s) : f ≤ g := by
  obtain ⟨B, hB⟩ := (Set.finite_range fun s => f s - g s).bddAbove
  refine le_of_discounted_gap G.discount_lt_one ⟨B, fun s => ?_⟩ ?_
  · exact sub_le_iff_le_add'.mp (hB ⟨s, rfl⟩)
  · intro K hK s
    exact (hf s).trans ((G.backup_le_add hK i s (a s)).trans (add_le_add (hg s) le_rfl))

variable [Finite N] [Finite (∀ i, A i)]

/-- Recursion for a pure strategy profile at any history. -/
theorem pureValue_eq (σ : Pure S A) (s : S) (i : N) :
    G.pureValue σ s i = G.backup i
      (fun y => G.pureValue (residual σ s (prescribe σ s)) y i) s (prescribe σ s) := by
  rw [pureValue, Plan.value_eq]
  simp only [Plan.eval, purePlan, iConvexComb_single]
  rfl

/-- A stationary policy satisfies the scalar Bellman identity without history. -/
theorem purePolicy_eq (a : S → ∀ i, A i) (s : S) (i : N) :
    G.pureValue (purePolicy a) s i =
      G.backup i (fun y => G.pureValue (purePolicy a) y i) s (a s) := G.pureValue_eq _ _ _

/-- Verify a stationary policy's value by its one-step equations. -/
theorem pureValue_eq_of_backup (a : S → ∀ i, A i) (i : N) (g : S → ℝ)
    (he : ∀ y, g y = G.backup i g y (a y)) (s : S) :
    G.pureValue (purePolicy a) s i = g s := by
  let f y := G.pureValue (purePolicy a) y i
  exact le_antisymm
    (G.le_of_backup f g i a (fun y => (G.purePolicy_eq a y i).le) (fun y => (he y).ge) s)
    (G.le_of_backup g f i a (fun y => (he y).le) (fun y => (G.purePolicy_eq a y i).ge) s)

/-- A pure stationary policy is the memoryless case of a public plan. -/
theorem pureValue_policy (a : S → ∀ i, A i) (s : S) (i : N) :
    G.pureValue (purePolicy a) s i = (Plan.ofPolicy a).value G () s i := by
  refine G.pureValue_eq_of_backup a i (fun y => (Plan.ofPolicy a).value G () y i) ?_ s
  intro y
  rw [Plan.value_eq]
  simp only [Plan.eval, Plan.ofPolicy, iConvexComb_single]
  rfl

end

end GameTheoryLib.StochasticGame
