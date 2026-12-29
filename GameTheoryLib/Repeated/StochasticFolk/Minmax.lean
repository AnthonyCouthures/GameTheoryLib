module

public import GameTheoryLib.Repeated.StochasticFolk.Pure

import GameTheoryLib.MathlibExtras.EmpiricalLaw
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Order.FixedPoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stationary pure minmax policies

Opponents minimize the best pure reply to their prescription. Solving this
ordered optimization at every state gives the pure minmax even when the
opponents can use complete histories. The order of play in the optimization
does not require observing simultaneous actions before choosing a response.
-/

namespace GameTheoryLib.StochasticGame

public section

open MathlibExtras Convexity

variable {N S : Type*} {A : N → Type*} [DecidableEq N]
  (G : StochasticGame N S A) (i : N)

/-- Pure minmax certificate with a best reply included in the prescription. -/
@[expose] def IsSecurityPolicy (v : S → ℝ) (a : S → ∀ j, A j) : Prop :=
  ∀ s, G.backup i v s (a s) = v s ∧
    (∀ x, G.backup i v s (Function.update (a s) i x) ≤ v s) ∧
    ∀ b, ∃ x, v s ≤ G.backup i v s (Function.update b i x)

variable [Finite N] [Finite S] [∀ j, Finite (A j)] [∀ j, Nonempty (A j)]

private theorem exists_security : ∃ v a, G.IsSecurityPolicy i v a := by
  obtain ⟨M, hM, hb⟩ := G.exists_payoff_bound
  let B := S → Set.Icc (-M) M
  let q (V : B) (s : S) (a : ∀ j, A j) (x : A i) :=
    G.backup i (fun y => (V y).val) s (Function.update a i x)
  have bound (V : B) (s : S) (a : ∀ j, A j) (x : A i) : |q V s a x| ≤ M := by
    let p := G.transition s (Function.update a i x)
    have h : |p.iConvexComb fun y => (V y).val| ≤ M :=
      (abs_iConvexComb_le _ _).trans ((iConvexComb_mono (g := fun _ => M)
        (fun y _ => abs_le.mpr (V y).property)).trans_eq (iConvexComb_const _ _))
    unfold q backup
    refine (abs_add_le ..).trans ?_
    have h₀ := G.discount_nonneg
    have h₁ := sub_nonneg.mpr G.discount_lt_one.le
    rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_nonneg h₁]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hb _ _ _) h₁)
      (mul_le_mul_of_nonneg_left h h₀)).trans_eq (by ring)
  choose r hr using fun V s a => Finite.exists_max (q V s a)
  choose p hp using fun V s => Finite.exists_min (fun a => q V s a (r V s a))
  let T : B →o B :=
    { toFun := fun V s => ⟨_, abs_le.mp (bound V s (p V s) (r V s (p V s)))⟩
      monotone' := by
        intro U V h s
        refine (hp U s (p V s)).trans (le_trans ?_ (hr V s (p V s) (r U s (p V s))))
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (iConvexComb_mono fun y _ => h y) G.discount_nonneg) }
  have : Fact (-M ≤ M) := ⟨neg_le_self hM⟩
  let V := T.lfp
  refine ⟨fun s => (V s).val, fun s => Function.update (p V s) i (r V s (p V s)), fun s => ?_⟩
  have he : q V s (p V s) (r V s (p V s)) = (V s).val :=
    congrArg Subtype.val (congrFun T.map_lfp s)
  refine ⟨he, fun x => ?_, fun b => ⟨r V s b, he.ge.trans (hp V s b)⟩⟩
  rw [Function.update_idem]
  exact (hr V s (p V s) x).trans_eq he

variable {G i} {a : S → ∀ j, A j} {v : S → ℝ}

omit [∀ j, Nonempty (A j)] in
/-- The statewise minmax inequalities certify the value against arbitrary
pure strategies of both the coalition and the responding player. -/
theorem IsSecurityPolicy.pureMinmax_eq (ha : G.IsSecurityPolicy i v a) :
    G.pureMinmax i = v := by
  obtain ⟨M, _, hb⟩ := G.exists_payoff_bound
  obtain ⟨B, hB⟩ := (Set.finite_range fun s => |v s|).bddAbove
  have hv (s) : |v s| ≤ B := hB ⟨s, rfl⟩
  have hu (σ : Pure S A) (s) : |G.pureValue σ s i| ≤ M := Plan.abs_value_le G _ hb _ _ _
  funext s
  have hs : (G.pureGame s).BoundedPayoff i := ⟨M, fun σ => hu σ s⟩
  apply le_antisymm
  · apply StrategicGame.pureMinmax_le hs (purePolicy a)
    intro x
    let D := List (S × (∀ j, A j)) → S → A i
    let f (z : D × S) := G.pureValue (Function.update (purePolicy a) i z.1) z.2 i
    refine le_of_discounted_gap (f := f) (g := fun z => v z.2) G.discount_lt_one
      ⟨M + B, ?_⟩ ?_ (x, s)
    · rintro ⟨r, y⟩
      exact (abs_le.mp (hu _ y)).2.trans (by linarith [(abs_le.mp (hv y)).1])
    · rintro K hk ⟨r, y⟩
      let σ := Function.update (purePolicy a) i r
      let b := Function.update (a y) i (r [] y)
      have he : prescribe σ y = b := by
        funext j
        by_cases h : j = i
        · subst j; simp [prescribe, σ, b]
        · simp [prescribe, σ, b, h, purePolicy]
      have ht : residual σ y b =
          Function.update (purePolicy a) i (fun h => r ((y, b) :: h)) := by
        funext j h t
        by_cases hj : j = i
        · subst j; simp [residual, σ]
        · simp [residual, σ, hj, purePolicy]
      change G.pureValue σ y i ≤ v y + _
      rw [pureValue_eq, he, ht]
      exact (G.backup_le_add (u := v) (K := K) (fun t => hk (_, t)) i y b).trans
        (add_le_add ((ha y).2.1 _) le_rfl)
  · have : Nonempty (G.pureGame s).Profile := ⟨purePolicy a⟩
    apply StrategicGame.le_pureMinmax hs
    intro σ
    choose r hr using fun t b => (ha t).2.2 b
    let fix (p : Pure S A) := Function.update p i (fun h t => r t fun j => p j h t)
    refine ⟨_, show v s ≤ G.pureValue (fix σ) s i from ?_⟩
    let f (z : Pure S A × S) := G.pureValue (fix z.1) z.2 i
    refine le_of_discounted_gap (f := fun z => v z.2) (g := f) G.discount_lt_one
      ⟨M + B, ?_⟩ ?_ (σ, s)
    · rintro ⟨p, y⟩
      dsimp only [f]
      linarith [(abs_le.mp (hv y)).2, (abs_le.mp (hu (fix p) y)).1]
    · rintro K hk ⟨p, y⟩
      let b := Function.update (prescribe p y) i (r y (prescribe p y))
      have he : prescribe (fix p) y = b := by
        funext j
        by_cases h : j = i
        · subst j; simp only [prescribe, fix, b, Function.update_self]; rfl
        · simp [prescribe, fix, b, h]
      have ht : residual (fix p) y b = fix (residual p y b) := by
        funext j h t
        by_cases hj : j = i
        · subst j; simp [residual, fix]
        · simp [residual, fix, hj]
      change v y ≤ G.pureValue (fix p) y i + _
      rw [pureValue_eq, he, ht]
      exact (hr y (prescribe p y)).trans (G.backup_le_add (v := v)
        (fun t => hk (residual p y b, t)) i y b)

/-- A single stationary policy minmaxes the player from all initial states and
prescribes a best response there, including the effect on future states.

Reference: Mailath & Samuelson, *Repeated Games and Reputations* (2006), (5.7.2). -/
theorem exists_securityPolicy (G : StochasticGame N S A) (i : N) :
    ∃ a, G.IsSecurityPolicy i (G.pureMinmax i) a := by
  obtain ⟨v, a, ha⟩ := G.exists_security i
  exact ⟨a, ha.pureMinmax_eq.symm ▸ ha⟩

end

end GameTheoryLib.StochasticGame
