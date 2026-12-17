module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fixed-action payoff space

For a fixed family of action types `A : N → Type*`, payoff profiles live in the
real vector space `PayoffSpace A ℝ`, modeled via Mathlib's `PiLp 2` and
`EuclideanSpace` so that finite games automatically inherit the standard
Euclidean inner product, completeness, and finite dimensionality.
-/

namespace GameTheoryLib

@[expose] public section

open scoped RealInnerProductSpace

/-- The fixed-action payoff space `(∀ i, A i) → N → 𝕜` equipped with the
Euclidean `L²` inner product over profiles and players.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §2. -/
abbrev PayoffSpace {N : Type*} (A : N → Type*) (𝕜 : Type*) :=
  PiLp 2 fun _ : (∀ i, A i) => EuclideanSpace 𝕜 N

/-- View a payoff vector `u : PayoffSpace A 𝕜` as a strategic game with fixed
action family `A`. -/
abbrev StrategicGame.ofPayoff {N 𝕜 : Type*} (A : N → Type*)
    (u : PayoffSpace A 𝕜) : StrategicGame N 𝕜 where
  strategy := A
  payoff a i := u a i

namespace PayoffSpace

variable {N 𝕜 : Type*} {A : N → Type*}

/-- Construct an element of `PayoffSpace A 𝕜` from a raw payoff function. -/
def ofFun (f : (∀ i, A i) → N → 𝕜) : PayoffSpace A 𝕜 :=
  WithLp.toLp 2 fun a => WithLp.toLp 2 (f a)

@[simp]
theorem ofFun_apply (f : (∀ i, A i) → N → 𝕜) (a : ∀ i, A i) (i : N) :
    ofFun f a i = f a i := rfl

/-- Two payoff vectors agree if they assign the same payoff to every player at
every profile. -/
@[ext (iff := false)]
theorem ext {u v : PayoffSpace A 𝕜} (h : ∀ a i, u a i = v a i) : u = v := by
  ext a i
  exact h a i

/-- The Euclidean inner product on `PayoffSpace A ℝ` sums `u a i * v a i` over
all profiles `a` and players `i`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §4. -/
theorem inner_eq_sum [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]
    (u v : PayoffSpace A ℝ) :
    ⟪u, v⟫ = ∑ a : ∀ i, A i, ∑ i : N, u a i * v a i := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Involution on `(profile, action)` pairs swapping player `i`'s current action
with `b`. -/
def swapAction [DecidableEq N] (i : N) :
    ((∀ j, A j) × A i) ≃ ((∀ j, A j) × A i) where
  toFun p := (Function.update p.1 i p.2, p.1 i)
  invFun p := (Function.update p.1 i p.2, p.1 i)
  left_inv p := Prod.ext (by simp) (by simp)
  right_inv p := Prod.ext (by simp) (by simp)

/-- Swapping player `i`'s current action with an alternative action preserves
double sums over profiles and actions of player `i`. -/
theorem sum_update_swap [Fintype N] [DecidableEq N] [∀ j, Fintype (A j)]
    {M : Type*} [AddCommMonoid M] (i : N) (f : (∀ j, A j) → A i → M) :
    ∑ a : ∀ j, A j, ∑ b : A i, f (Function.update a i b) (a i) =
      ∑ a : ∀ j, A j, ∑ b : A i, f a b := by
  simpa only [Fintype.sum_prod_type] using
    Fintype.sum_equiv (swapAction (A := A) i)
      (fun p => f (Function.update p.1 i p.2) (p.1 i))
      (fun p => f p.1 p.2) (fun _ => rfl)

end PayoffSpace

end

end GameTheoryLib
