module

public import GameTheoryLib.Examples.NormalForm.TwoRoute
public import GameTheoryLib.NormalForm.Decomposition.Hodge

import Mathlib.Tactic.NormNum

/-!
# Hodge decompositions of 2×2 benchmark games

Three concrete two-player binary-action games in `PayoffSpace (fun _ : Bool => Bool) ℝ`
illustrating the orthogonal Hodge decomposition `u = u_pot + u_harm + u_nonstrat`:

1. Payoff-form Matching Pennies is purely harmonic (plus a constant non-strategic
   shift `1 / 2`), so `u_pot = 0` and uniform mixing is a mixed Nash equilibrium.
2. Two-route congestion (from `Examples/NormalForm/TwoRoute`) is an exact potential game via
   Rosenthal's potential, so `u_harm = 0`, with explicit potential and non-strategic
   components.
3. A composite 2×2 game with payoffs `(4, 2)` on matching actions and `(-2, 0)` on
   mismatched actions splits as `2 u_coord + u_mp + 1`, with all three orthogonal
   components nonzero.
-/

namespace GameTheoryLib.Examples.HodgeDecomposition

@[expose] public section

open GameTheoryLib.PayoffSpace Convexity

/-- Both players (`false` and `true`) choose from binary actions `Bool`. -/
abbrev Actions : Bool → Type := fun _ => Bool

/-- Constant payoff game assigning `c` to every player at every profile. -/
def constPayoff (c : ℝ) : PayoffSpace Actions ℝ :=
  PayoffSpace.ofFun fun _ _ => c

private theorem constPayoff_mem_nonStrategic (c : ℝ) :
    constPayoff c ∈ nonStrategicSubspace Actions := by
  rw [mem_nonStrategicSubspace_iff]
  intro _ _ _
  rfl

private theorem profile_eq_ite (a : Bool → Bool) :
    a = fun b => if b then a true else a false := by
  funext b
  cases b <;> rfl

private theorem mem_orthogonal_iff_bool (u : PayoffSpace Actions ℝ) :
    u ∈ (nonStrategicSubspace Actions)ᗮ ↔
      ∀ (a : Bool → Bool) (i : Bool),
        u (Function.update a i false) i + u (Function.update a i true) i = 0 := by
  rw [mem_orthogonal_nonStrategicSubspace_iff]
  simp [add_comm]

private theorem mem_normalizedHarmonic_iff_bool (u : PayoffSpace Actions ℝ) :
    u ∈ normalizedHarmonicSubspace Actions ↔
      u ∈ (nonStrategicSubspace Actions)ᗮ ∧ ∀ a : Bool → Bool, u a false + u a true = 0 := by
  rw [mem_normalizedHarmonicSubspace_iff_sum_eq_zero]
  simp [Actions, ← mul_add, add_comm]

/-! ### 1. Payoff-form Matching Pennies (purely harmonic + constant shift) -/

/-- Payoff-form Matching Pennies: player `false` earns `1` on matching actions
and `0` on mismatched actions; player `true` earns the opposite. -/
def matchingPennies : PayoffSpace Actions ℝ :=
  PayoffSpace.ofFun fun a i =>
    if i then (if a false ≠ a true then 1 else 0)
    else (if a false = a true then 1 else 0)

/-- Centered harmonic component `matchingPennies - 1 / 2`. -/
noncomputable def matchingPenniesHarmonic : PayoffSpace Actions ℝ :=
  matchingPennies - constPayoff (1 / 2)

private theorem matchingPenniesHarmonic_mem :
    matchingPenniesHarmonic ∈ normalizedHarmonicSubspace Actions := by
  rw [mem_normalizedHarmonic_iff_bool, mem_orthogonal_iff_bool]
  constructor
  · intro a i
    rw [profile_eq_ite a]
    cases a false <;> cases a true <;> cases i <;>
      simp [matchingPenniesHarmonic, matchingPennies, constPayoff] <;> norm_num
  · intro a
    rw [profile_eq_ite a]
    cases a false <;> cases a true <;>
      simp [matchingPenniesHarmonic, matchingPennies, constPayoff] <;> norm_num

/-- Matching Pennies has a nonzero harmonic component. -/
theorem matchingPenniesHarmonic_ne_zero : matchingPenniesHarmonic ≠ 0 := by
  intro h
  have hval := congrArg (fun u : PayoffSpace Actions ℝ => u (fun _ => false) false) h
  simp [matchingPenniesHarmonic, matchingPennies, constPayoff] at hval
  norm_num at hval

/-- Payoff-form Matching Pennies has zero potential component. -/
theorem matchingPennies_potentialComponent :
    potentialComponent Actions matchingPennies = 0 :=
  potentialComponent_eq_of_hodge Actions (Submodule.zero_mem _) matchingPenniesHarmonic_mem
    (constPayoff_mem_nonStrategic (1 / 2)) (by simp [matchingPenniesHarmonic])

/-- The harmonic component of payoff-form Matching Pennies is `u - (1/2, 1/2)`. -/
theorem matchingPennies_harmonicComponent :
    harmonicComponent Actions matchingPennies = matchingPenniesHarmonic :=
  harmonicComponent_eq_of_hodge Actions (Submodule.zero_mem _) matchingPenniesHarmonic_mem
    (constPayoff_mem_nonStrategic (1 / 2)) (by simp [matchingPenniesHarmonic])

/-- The non-strategic component of payoff-form Matching Pennies is the constant `1 / 2`. -/
theorem matchingPennies_nonStrategicComponent :
    nonStrategicComponent Actions matchingPennies = constPayoff (1 / 2) :=
  nonStrategicComponent_eq_of_hodge Actions (Submodule.zero_mem _) matchingPenniesHarmonic_mem
    (constPayoff_mem_nonStrategic (1 / 2)) (by simp [matchingPenniesHarmonic])

/-- Payoff-form Matching Pennies is a harmonic game (`u_pot = 0`). -/
theorem matchingPennies_mem_harmonic : matchingPennies ∈ harmonicSubspace Actions :=
  (potentialComponent_eq_zero_iff Actions matchingPennies).mp matchingPennies_potentialComponent

/-- Uniform mixing is a mixed Nash equilibrium of payoff-form Matching Pennies,
as an immediate consequence of harmonicity. -/
theorem matchingPennies_uniform_nash :
    (StrategicGame.ofPayoff Actions matchingPennies).mixedExtension.IsNashEquilibrium
      (fun _ => (StdSimplex.barycenter : MixedStrategy Bool)) :=
  isNashEquilibrium_mixedExtension_uniform_of_mem_harmonic Actions matchingPennies_mem_harmonic

/-! ### 2. Two-route congestion (exact potential game, zero harmonic component) -/

/-- Two-route congestion payoffs from `Examples/NormalForm/TwoRoute`, cast to `ℝ`. -/
def twoRoute : PayoffSpace Actions ℝ :=
  PayoffSpace.ofFun fun a i => (TwoRoute.game.payoff a i : ℝ)

/-- Normalized potential component of the two-route congestion game:
`-1/2` on shared roads and `+1/2` on split roads. -/
noncomputable def twoRoutePotential : PayoffSpace Actions ℝ :=
  PayoffSpace.ofFun fun a _ => if a false = a true then -(1 / 2) else 1 / 2

/-- Two-route congestion is an exact potential game in `PayoffSpace Actions ℝ`,
inheriting Rosenthal's potential from `Examples/NormalForm/TwoRoute`. -/
theorem twoRoute_mem_potential : twoRoute ∈ potentialSubspace Actions := by
  rw [mem_potentialSubspace_iff_isExactPotentialGame]
  refine ⟨fun σ => (TwoRoute.network.rosenthalPotential σ : ℝ), fun σ i b => ?_⟩
  have h := TwoRoute.isExactPotential σ i b
  change (TwoRoute.network.rosenthalPotential (Function.update σ i b) : ℝ) -
      (TwoRoute.network.rosenthalPotential σ : ℝ) =
    (TwoRoute.game.payoff (Function.update σ i b) i : ℝ) - (TwoRoute.game.payoff σ i : ℝ)
  exact_mod_cast h

/-- Two-route congestion has zero harmonic component (`u_harm = 0`). -/
theorem twoRoute_harmonicComponent :
    harmonicComponent Actions twoRoute = 0 :=
  (harmonicComponent_eq_zero_iff Actions twoRoute).mpr twoRoute_mem_potential

private theorem twoRoutePotential_mem :
    twoRoutePotential ∈ normalizedPotentialSubspace Actions := by
  refine ⟨(mem_orthogonal_iff_bool twoRoutePotential).mpr ?_, ?_⟩
  · intro a i
    rw [profile_eq_ite a]
    cases a false <;> cases a true <;> cases i <;>
      simp [twoRoutePotential]
  · refine ⟨WithLp.toLp 2 fun a => if a false = a true then -(1 / 2) else 1 / 2, ?_⟩
    ext a i b
    rfl

private theorem twoRoute_payoff_eq (a : Bool → Bool) (i : Bool) :
    TwoRoute.game.payoff a i = if a false = a true then -2 else -1 := by
  rw [profile_eq_ite a]
  cases a false <;> cases a true <;> cases i <;> decide

private theorem twoRoute_eq_sum :
    twoRoutePotential + 0 + constPayoff (-(3 / 2)) = twoRoute := by
  ext a i
  change twoRoutePotential a i + 0 + constPayoff (-(3 / 2)) a i =
    (TwoRoute.game.payoff a i : ℝ)
  rw [twoRoute_payoff_eq, profile_eq_ite a]
  cases a false <;> cases a true <;> cases i <;>
    simp [twoRoutePotential, constPayoff] <;> norm_num

/-- Explicit potential component of the two-route congestion game. -/
theorem twoRoute_potentialComponent :
    potentialComponent Actions twoRoute = twoRoutePotential :=
  potentialComponent_eq_of_hodge Actions twoRoutePotential_mem (Submodule.zero_mem _)
    (constPayoff_mem_nonStrategic (-(3 / 2))) twoRoute_eq_sum

/-- Explicit non-strategic component of the two-route congestion game (`-3 / 2`). -/
theorem twoRoute_nonStrategicComponent :
    nonStrategicComponent Actions twoRoute = constPayoff (-(3 / 2)) :=
  nonStrategicComponent_eq_of_hodge Actions twoRoutePotential_mem (Submodule.zero_mem _)
    (constPayoff_mem_nonStrategic (-(3 / 2))) twoRoute_eq_sum

/-! ### 3. Composite 2×2 game with all three Hodge components nonzero -/

/-- Normalized pure coordination game: both players earn `+1` on matching actions
and `-1` on mismatched actions. -/
def coord : PayoffSpace Actions ℝ :=
  PayoffSpace.ofFun fun a _ => if a false = a true then 1 else -1

/-- Normalized zero-sum matching pennies game: player `false` earns `±1` and
player `true` earns `∓1`. -/
def mp : PayoffSpace Actions ℝ :=
  PayoffSpace.ofFun fun a i =>
    if i then (if a false = a true then -1 else 1)
    else (if a false = a true then 1 else -1)

/-- Composite 2×2 benchmark game with payoffs `(4, 2)` on `(0, 0)` and `(1, 1)`
and `(-2, 0)` on `(0, 1)` and `(1, 0)`. -/
def composite : PayoffSpace Actions ℝ :=
  PayoffSpace.ofFun fun a i =>
    if a false = a true then (if i then 2 else 4)
    else (if i then 0 else -2)

private theorem coord_mem : coord ∈ normalizedPotentialSubspace Actions := by
  refine ⟨(mem_orthogonal_iff_bool coord).mpr ?_, ?_⟩
  · intro a i
    rw [profile_eq_ite a]
    cases a false <;> cases a true <;> cases i <;> simp [coord]
  · refine ⟨WithLp.toLp 2 fun a => if a false = a true then 1 else -1, ?_⟩
    ext a i b
    rfl

private theorem mp_mem : mp ∈ normalizedHarmonicSubspace Actions := by
  rw [mem_normalizedHarmonic_iff_bool, mem_orthogonal_iff_bool]
  constructor
  · intro a i
    rw [profile_eq_ite a]
    cases a false <;> cases a true <;> cases i <;> simp [mp]
  · intro a
    rw [profile_eq_ite a]
    cases a false <;> cases a true <;> simp [mp]

private theorem composite_eq : (2 : ℝ) • coord + mp + constPayoff 1 = composite := by
  ext a i
  rw [profile_eq_ite a]
  cases a false <;> cases a true <;> cases i <;>
    simp [coord, mp, constPayoff, composite] <;> norm_num

/-- The potential component of `composite` is `2 • coord`. -/
theorem composite_potentialComponent :
    potentialComponent Actions composite = (2 : ℝ) • coord :=
  potentialComponent_eq_of_hodge Actions
    (Submodule.smul_mem _ 2 coord_mem) mp_mem (constPayoff_mem_nonStrategic 1) composite_eq

/-- The harmonic component of `composite` is `mp`. -/
theorem composite_harmonicComponent :
    harmonicComponent Actions composite = mp :=
  harmonicComponent_eq_of_hodge Actions
    (Submodule.smul_mem _ 2 coord_mem) mp_mem (constPayoff_mem_nonStrategic 1) composite_eq

/-- The non-strategic component of `composite` is the constant game `1`. -/
theorem composite_nonStrategicComponent :
    nonStrategicComponent Actions composite = constPayoff 1 :=
  nonStrategicComponent_eq_of_hodge Actions
    (Submodule.smul_mem _ 2 coord_mem) mp_mem (constPayoff_mem_nonStrategic 1) composite_eq

/-- The potential component of `composite` is nonzero. -/
theorem composite_potentialComponent_ne_zero :
    potentialComponent Actions composite ≠ 0 := by
  rw [composite_potentialComponent]
  intro h
  have hval := congrArg (fun u : PayoffSpace Actions ℝ => u (fun _ => false) false) h
  simp [coord] at hval

/-- The harmonic component of `composite` is nonzero. -/
theorem composite_harmonicComponent_ne_zero :
    harmonicComponent Actions composite ≠ 0 := by
  rw [composite_harmonicComponent]
  intro h
  have hval := congrArg (fun u : PayoffSpace Actions ℝ => u (fun _ => false) false) h
  simp [mp] at hval

/-- The non-strategic component of `composite` is nonzero. -/
theorem composite_nonStrategicComponent_ne_zero :
    nonStrategicComponent Actions composite ≠ 0 := by
  rw [composite_nonStrategicComponent]
  intro h
  have hval := congrArg (fun u : PayoffSpace Actions ℝ => u (fun _ => false) false) h
  simp [constPayoff] at hval

end

end GameTheoryLib.Examples.HodgeDecomposition
