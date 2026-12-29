module

public import GameTheoryLib.Examples.Repeated.NoisyPrisonersDilemma
public import GameTheoryLib.Repeated.StochasticFolk.Communication

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A stochastic prisoners' dilemma

A boom adds one to both payoffs. Cooperation raises the chance of a boom
next period from one quarter to three quarters. Defection still pays if
there is no response to it. Player-specific rewards use the state itself
to decide who cooperates.
-/

namespace GameTheoryLib.Examples.StochasticPrisonersDilemma

@[expose] public section

open StochasticGame NoisyPrisonersDilemma Convexity Filter
open scoped Topology

/-- Probability of a boom. The action `true` means defection. -/
noncomputable def boom (a : Bool → Bool) : Set.Icc (0 : ℝ) 1 :=
  if a true || a false then ⟨1/4, by constructor <;> norm_num⟩
  else ⟨3/4, by constructor <;> norm_num⟩

/-- The state bonus is enjoyed before the next random transition. Use
`withDiscount` to vary the baseline discount of zero. -/
noncomputable def game : StochasticGame Bool Bool (fun _ => Bool) where
  payoff s a i := stage.payoff a i + if s then 1 else 0
  transition _ a := coin (boom a)
  discount := 0
  discount_nonneg := le_rfl
  discount_lt_one := zero_lt_one

/-- Both players cooperate in either state. -/
def cooperate : Bool → Bool → Bool := fun _ _ => false

/-- Both players defect in either state. -/
def defect : Bool → Bool → Bool := fun _ _ => true

/-- After player `j` completes a punishment both cooperate in a boom.
In a slump only `j` cooperates. -/
def reward (j s i : Bool) : Bool := !s && i != j

/-- Every joint action can take the economy to either state. -/
theorem full_support (s t : Bool) (a : Bool → Bool) :
    t ∈ (game.transition s a).weights.support := by
  cases h : a true <;> cases k : a false <;> cases t <;>
    norm_num [game, boom, coin, h, k, Finsupp.mem_support_iff, StdSimplex.weights_duple,
      Finsupp.single_apply]

/-- Every stationary pure action profile gives an irreducible chain. -/
theorem irreducible : game.Irreducible :=
  fun a s t => .single (full_support s t (a s))

/-- Every pair of states is connected in one step. -/
theorem communicating : game.Communicating :=
  fun s t => .single ⟨_, full_support s t (cooperate s)⟩

variable (d : Discount)

/-- Conditional normalized cooperative value. -/
noncomputable def cooperationValue (s : Bool) : ℝ :=
  2 + (1 - d.val) * (if s then 1 else 0) + d.val * (3/4)

/-- Pure minmax candidate under mutual defection. -/
noncomputable def securityValue (s : Bool) : ℝ :=
  (1 - d.val) * (if s then 1 else 0) + d.val * (1/4)

private theorem step (s : Bool) (a : Bool → Bool) (i : Bool) (f : Bool → ℝ) :
    (game.withDiscount d).backup i f s a =
      (1 - d.val) * (stage.payoff a i + if s then 1 else 0) + d.val *
        ((boom a).val * f true + (1 - (boom a).val) * f false) := by
  simp only [backup, withDiscount, atDiscount, game, coin_eq]

/-- Exact cooperative payoff from either state. -/
theorem cooperation_value (s i : Bool) :
    (game.withDiscount d).pureValue (purePolicy cooperate) s i = cooperationValue d s := by
  refine (game.withDiscount d).pureValue_eq_of_backup cooperate i (cooperationValue d) ?_ s
  intro y
  rw [step]
  cases i <;> cases y <;> simp [cooperationValue, PotentialPrisonersDilemma.game,
    PotentialPrisonersDilemma.pairPayoff, cooperate, boom] <;> ring

/-- Even accounting for the worse transition, defecting once raises
the payoff against unconditional cooperation at every discount. -/
theorem deviation_gain (s i : Bool) :
    cooperationValue d s < (game.withDiscount d).backup i (cooperationValue d) s
      (Function.update (cooperate s) i true) := by
  rw [step]
  have h : 0 < (1 - d.val) * (1 - d.val / 2) :=
    mul_pos (sub_pos.mpr d.2.2) (by linarith [d.2.2])
  cases i <;> cases s <;> simp [cooperationValue, PotentialPrisonersDilemma.game,
    PotentialPrisonersDilemma.pairPayoff, cooperate, boom, Function.update] <;> linarith

/-- Defection certifies the security level, including the controlled transition. -/
theorem security (i : Bool) :
    (game.withDiscount d).IsSecurityPolicy i (securityValue d) defect := by
  intro s
  refine ⟨?_, fun x => ?_, fun b => ⟨true, ?_⟩⟩
  · rw [step]
    cases i <;> simp [securityValue, PotentialPrisonersDilemma.game,
      PotentialPrisonersDilemma.pairPayoff, defect, boom] <;> ring_nf <;> simp
  · rw [step]
    cases i <;> cases x <;> cases s <;>
      simp [securityValue, PotentialPrisonersDilemma.game, PotentialPrisonersDilemma.pairPayoff,
        defect, boom, Function.update] <;> linarith [d.2.2]
  · rw [step]
    cases i <;> cases h : b true <;> cases k : b false <;> cases s <;>
      simp [securityValue, PotentialPrisonersDilemma.game, PotentialPrisonersDilemma.pairPayoff,
        boom, Function.update, h, k] <;> linarith [d.2.2]

/-- Normalized continuation values after release. -/
noncomputable def rewardValue (j s i : Bool) : ℝ :=
  if i = j then 1 + (if s then 4 else -4) * (1 - d.val) / (2 - d.val) else 3

/-- The prescribed player receives minus one in a slump and three
in a boom. The other player gets three in either state. -/
theorem reward_value (j s i : Bool) :
    (game.withDiscount d).pureValue (purePolicy (reward j)) s i = rewardValue d j s i := by
  refine (game.withDiscount d).pureValue_eq_of_backup (reward j) i
    (fun y => rewardValue d j y i) ?_ s
  intro y
  rw [step]
  have hn : 0 < 2 - d.val := by linarith [d.2.2]
  cases j <;> cases i <;> cases y <;> simp [rewardValue, PotentialPrisonersDilemma.game,
    PotentialPrisonersDilemma.pairPayoff, reward, boom] <;> field_simp <;> ring

/-- The limiting pure minmax equals one quarter, regardless of the initial state. -/
theorem limiting_minmax (i s : Bool) : game.limitingMinmax i s = 1/4 := by
  have ht := game.tendsto_pureMinmax i s
  simp_rw [(security _ i).pureMinmax_eq] at ht
  refine tendsto_nhds_unique ht ?_
  have hv := ((tendsto_discount.const_sub 1).mul_const (if s then (1 : ℝ) else 0)).add
    (tendsto_discount.mul_const (1/4))
  norm_num [securityValue] at hv ⊢
  exact hv

/-- Limiting payoff from always cooperating. -/
theorem cooperation_limit (s i : Bool) :
    Tendsto (fun d => (game.withDiscount d).pureValue (purePolicy cooperate) s i)
      atTop (𝓝 (11/4)) := by
  simp_rw [cooperation_value]
  have ht := (((tendsto_discount.const_sub 1).mul_const
    (if s then (1 : ℝ) else 0)).const_add 2).add (tendsto_discount.mul_const (3/4))
  norm_num [cooperationValue] at ht ⊢
  exact ht

/-- Pure reward strategies yield one to the punished player and three to the other. -/
theorem reward_limit (j s i : Bool) :
    Tendsto (fun d => (game.withDiscount d).pureValue (purePolicy (reward j)) s i)
      atTop (𝓝 (if i = j then 1 else 3)) := by
  simp_rw [reward_value, rewardValue]
  split
  · simpa using (((tendsto_discount.const_sub 1).const_mul
      (if s then (4 : ℝ) else -4)).div (tendsto_discount.const_sub 2) (by norm_num)).const_add 1
  · exact tendsto_const_nhds

/-- The player-specific inequalities hold uniformly across initial states. -/
theorem player_specific :
    game.PlayerSpecific (fun _ _ => 11/4) (fun j _ i => if i = j then 1 else 3) := by
  refine ⟨fun j s => game.feasible_of_pure (fun _ => purePolicy (reward j)) (reward_limit j s),
    fun i s _ => ?_, fun i _ _ => ?_, fun i j h _ _ => ?_⟩ <;> norm_num [limiting_minmax, *]

/-- Sufficiently patient players can sustain the exact cooperative payoff vector
from both initial states, despite the strict one-period temptation. -/
theorem eventually_cooperation :
    ∀ᶠ d : Discount in atTop,
      (fun s _ => cooperationValue d s) ∈ (game.withDiscount d).spePayoffs := by
  filter_upwards [player_specific.eventually_stationary (fun _ => cooperate) cooperation_limit]
    with d hd
  convert hd using 1
  exact funext fun s => funext fun i => (cooperation_value d s i).symm

/-- A subgame-perfect payoff arbitrarily close to eleven quarters for each
player, simultaneously from both a boom and a slump. -/
theorem folk : game.PatientPayoff (fun _ _ => 11/4) :=
  communicating.folk player_specific fun s =>
    game.feasible_of_pure (fun _ => purePolicy cooperate) (cooperation_limit s)

end

end GameTheoryLib.Examples.StochasticPrisonersDilemma
