module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Fixed-action payoff space

The pointwise vector space of games has a distinguished real inner product.
Each player block has weight equal to the number of that player's actions.
This makes unilateral differences isometric on normalized games.
-/

namespace GameTheoryLib

@[expose] public section

open scoped RealInnerProductSpace

/-- Payoffs indexed by profile and player, with a separate type for the
action-count weighted geometry of finite real games.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §6, eq. (44). -/
structure PayoffSpace {N : Type*} (A : N → Type*) (𝕜 : Type*) where
  /-- Payoff to each player at each profile. -/
  toFun : (∀ i, A i) → N → 𝕜

instance {N 𝕜 : Type*} {A : N → Type*} :
    CoeFun (PayoffSpace A 𝕜) (fun _ => (∀ i, A i) → N → 𝕜) := ⟨PayoffSpace.toFun⟩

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
  ⟨f⟩

@[simp]
theorem ofFun_apply (f : (∀ i, A i) → N → 𝕜) (a : ∀ i, A i) (i : N) :
    ofFun f a i = f a i := rfl

/-- Two payoff vectors agree if they assign the same payoff to every player at
every profile. -/
@[ext (iff := false)]
theorem ext {u v : PayoffSpace A 𝕜} (h : ∀ a i, u a i = v a i) : u = v := by
  exact congrArg ofFun (funext fun a => funext (h a))

/-- Forget the payoff wrapper. -/
def equivFun : PayoffSpace A 𝕜 ≃ ((∀ j, A j) → N → 𝕜) where
  toFun := toFun
  invFun := ofFun
  left_inv _ := rfl
  right_inv _ := rfl

instance [AddCommGroup 𝕜] : AddCommGroup (PayoffSpace A 𝕜) :=
  equivFun.addCommGroup

/-- Additive coordinates of a game. -/
def addEquivFun [AddCommGroup 𝕜] : PayoffSpace A 𝕜 ≃+ ((∀ j, A j) → N → 𝕜) where
  __ := equivFun
  map_add' _ _ := rfl

instance [Ring 𝕜] : Module 𝕜 (PayoffSpace A 𝕜) :=
  addEquivFun.module 𝕜

@[simp] theorem zero_apply [AddCommGroup 𝕜] (a : ∀ j, A j) (i : N) :
    (0 : PayoffSpace A 𝕜) a i = 0 := rfl

@[simp] theorem add_apply [AddCommGroup 𝕜] (u v : PayoffSpace A 𝕜) (a : ∀ j, A j) (i : N) :
    (u + v) a i = u a i + v a i := rfl

@[simp] theorem neg_apply [AddCommGroup 𝕜] (u : PayoffSpace A 𝕜) (a : ∀ j, A j) (i : N) :
    (-u) a i = -u a i := rfl

@[simp] theorem sub_apply [AddCommGroup 𝕜] (u v : PayoffSpace A 𝕜) (a : ∀ j, A j) (i : N) :
    (u - v) a i = u a i - v a i := rfl

@[simp] theorem smul_apply [Ring 𝕜] (r : 𝕜) (u : PayoffSpace A 𝕜) (a : ∀ j, A j) (i : N) :
    (r • u) a i = r * u a i := rfl

/-- Linear coordinates for computations such as dimension counts. -/
def linearEquivFun [Ring 𝕜] : PayoffSpace A 𝕜 ≃ₗ[𝕜] ((∀ j, A j) → N → 𝕜) where
  __ := addEquivFun
  map_smul' _ _ := rfl

instance [DivisionRing 𝕜] [Finite N] [∀ i, Finite (A i)] :
    FiniteDimensional 𝕜 (PayoffSpace A 𝕜) :=
  linearEquivFun.symm.finiteDimensional

section InnerProduct

variable [Fintype N] [DecidableEq N] [∀ i, Fintype (A i)]

noncomputable instance instInnerProductSpaceCore : InnerProductSpace.Core ℝ (PayoffSpace A ℝ) where
  inner u v := ∑ i, (Fintype.card (A i) : ℝ) * ∑ a, u a i * v a i
  conj_inner_symm u v := by
    simp only [conj_trivial]
    refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  re_inner_nonneg u := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  definite u hu := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)] at hu
    ext a i
    have : Nonempty (A i) := ⟨a i⟩
    have hi := (mul_eq_zero.mp (hu i (Finset.mem_univ _))).resolve_left
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _] at hi
    exact mul_self_eq_zero.mp (hi a (Finset.mem_univ _))
  add_left u v w := by simp only [add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  smul_left u v r := by
    simp only [conj_trivial, smul_apply, mul_assoc, ← Finset.mul_sum]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

noncomputable instance : NormedAddCommGroup (PayoffSpace A ℝ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (PayoffSpace A ℝ) :=
  InnerProductSpace.ofCore _

instance : CompleteSpace (PayoffSpace A ℝ) :=
  FiniteDimensional.completeSpace ℝ _

/-- Player `i`'s Euclidean payoff block has weight `|A i|`.

Reference: Candogan, Menache, Ozdaglar & Parrilo, *Flows and Decompositions of
Games: Harmonic and Potential Games* (2011), §6, eq. (44). -/
theorem inner_eq_sum (u v : PayoffSpace A ℝ) :
    ⟪u, v⟫ = ∑ i, (Fintype.card (A i) : ℝ) * ∑ a, u a i * v a i := rfl

end InnerProduct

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
