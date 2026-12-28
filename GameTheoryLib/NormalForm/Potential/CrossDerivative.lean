module

public import GameTheoryLib.NormalForm.Constrained
public import GameTheoryLib.NormalForm.Potential.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Pi

import GameTheoryLib.NormalForm.Potential.Exact
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Tactic.Linarith

/-!
# The cross-derivative test for exact potentials

Let finitely many players choose from convex sets in real normed spaces. If the
players' marginal payoffs are differentiable, equal cross-derivatives make the marginal
payoffs a closed one-form. The Poincaré lemma then gives an exact potential, also when
constraints bind. On open convex action sets and for twice continuously differentiable
payoffs, the condition is necessary as well.
-/

namespace GameTheoryLib.ConstrainedGame

public section

open ContinuousLinearMap

variable {N : Type*} [DecidableEq N] {E : N → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] {G : ConstrainedGame N E ℝ}

/-- Changing one coordinate differentiates in the direction of that coordinate. -/
private theorem hasFDerivAt_slice [Finite N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : (∀ j, E j) → F} {L : (∀ j, E j) →L[ℝ] F} {x : ∀ j, E j} (h : HasFDerivAt g L x)
    (i : N) : HasFDerivAt (fun c => g (Function.update x i c)) (L.comp (.single ℝ E i)) (x i) := by
  have h' : HasFDerivAt g L (Function.update x i (x i)) := by rwa [Function.update_eq_self]
  cases nonempty_fintype N
  refine (h'.comp (x i) (hasFDerivAt_update x (x i))).congr_fderiv ?_
  ext v
  refine congrArg L (funext fun k => ?_)
  rcases eq_or_ne k i with rfl | hk
  · simp
  · simp [hk]

/-- Equal cross-derivatives of the marginal payoffs give an exact potential. `D i x` is
the derivative of player `i`'s payoff in their own action, and `D' i x` is its derivative
in the whole profile. Derivatives are taken within the convex feasible sets.

Reference: Monderer & Shapley, *Potential Games* (1996), Theorem 4.5, which treats
intervals of real numbers. -/
theorem isExactPotentialGame_of_hasFDerivWithinAt [Finite N] (hc : ∀ i, Convex ℝ (G.actions i))
    {D : ∀ i, (∀ j, E j) → E i →L[ℝ] ℝ} {D' : ∀ i, (∀ j, E j) → (∀ j, E j) →L[ℝ] E i →L[ℝ] ℝ}
    (hD : ∀ x ∈ Set.univ.pi G.actions, ∀ i,
      HasFDerivWithinAt (G.ownPayoff x i) (D i x) (G.actions i) (x i))
    (hD' : ∀ x ∈ Set.univ.pi G.actions, ∀ i,
      HasFDerivWithinAt (D i) (D' i x) (Set.univ.pi G.actions) x)
    (hsymm : ∀ x ∈ Set.univ.pi G.actions, ∀ i j (a : E i) (b : E j),
      D' i x (Pi.single j b) a = D' j x (Pi.single i a) b) :
    G.toStrategicGame.IsExactPotentialGame := by
  cases nonempty_fintype N
  let s := Set.univ.pi G.actions
  let ω (x : ∀ j, E j) : (∀ j, E j) →L[ℝ] ℝ := ∑ i, (D i x).comp (proj i)
  let dω (x : ∀ j, E j) : (∀ j, E j) →L[ℝ] (∀ j, E j) →L[ℝ] ℝ :=
    ∑ i, ((compL ℝ (∀ j, E j) (E i) ℝ).flip (proj i)).comp (D' i x)
  have hω : ∀ x ∈ s, HasFDerivWithinAt ω (dω x) s x := fun x hx =>
    HasFDerivWithinAt.fun_sum fun i _ =>
      ((compL ℝ (∀ j, E j) (E i) ℝ).flip (proj i)).hasFDerivAt.comp_hasFDerivWithinAt x
        (hD' x hx i)
  have hdω (x y z : ∀ j, E j) : dω x y z = ∑ i, ∑ j, D' i x (Pi.single j (y j)) (z i) := by
    simp only [dω, sum_apply, comp_apply, flip_apply, compL_apply, proj_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hy : D' i x y = ∑ j, D' i x (Pi.single j (y j)) := by
      rw [← map_sum, Finset.univ_sum_single]
    rw [hy, sum_apply]
  obtain ⟨f, hf⟩ := (convex_pi fun i _ => hc i)
    |>.exists_forall_hasFDerivWithinAt_of_hasFDerivWithinAt_symmetric hω fun x hx y _ z _ => by
      rw [hdω, hdω, Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
        hsymm x hx i j (z i) (y j)
  refine ⟨fun σ => f fun i => (σ i).val, fun σ i a => ?_⟩
  let x : ∀ j, E j := fun j => (σ j).val
  have hx : x ∈ s := fun j _ => (σ j).property
  have hmem (b : E i) (hb : b ∈ G.actions i) : Function.update x i b ∈ s :=
    (Set.update_mem_pi_iff_of_mem hx).mpr fun _ => hb
  -- In player `i`'s own action, the primitive and the payoff have the same derivative.
  have hslice : ∀ b ∈ G.actions i, HasFDerivWithinAt
      (fun b => f (Function.update x i b) - G.ownPayoff x i b)
      (0 : E i →L[ℝ] ℝ) (G.actions i) b := by
    intro b hb
    have h₁ := (hf _ (hmem b hb)).comp b (hasFDerivAt_update x b).hasFDerivWithinAt
      (fun c hc => hmem c hc)
    have h₂ := hD _ (hmem b hb) i
    have hown : G.ownPayoff (Function.update x i b) i = G.ownPayoff x i := by
      funext c
      simp only [ownPayoff, Function.update_idem]
    rw [hown, Function.update_self] at h₂
    refine (h₁.sub h₂).congr_fderiv ?_
    ext v
    simp only [ω, zero_apply, sub_apply, comp_apply, sum_apply, proj_apply, pi_apply]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
  have hconst := (hc i).norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hslice
    (fun _ _ => by simp) (σ i).property a.property
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, sub_eq_sub_iff_sub_eq_sub] at hconst
  have hu : (fun j => (StrategicGame.deviate σ i a j).val) = Function.update x i a.val :=
    funext (Function.apply_update (fun j (c : G.actions j) => c.val) σ i a)
  have hself : Function.update x i (σ i).val = x := Function.update_eq_self i x
  change f (fun j => (StrategicGame.deviate σ i a j).val) - f x =
    G.payoff (fun j => (StrategicGame.deviate σ i a j).val) i - G.payoff x i
  rw [hu]
  simpa only [ownPayoff, hself] using hconst

/-- On open convex action sets, a game with twice continuously differentiable payoffs has
an exact potential if and only if the cross-derivatives of any two players' payoffs agree.
If the sets are not open, `isExactPotentialGame_of_hasFDerivWithinAt` gives one direction.

Reference: Monderer & Shapley, *Potential Games* (1996), Theorem 4.5, which treats arbitrary
intervals of real numbers and also gives the potential as an integral along a path. -/
theorem isExactPotentialGame_iff_cross_derivatives [Fintype N] (hc : ∀ i, Convex ℝ (G.actions i))
    (ho : ∀ i, IsOpen (G.actions i))
    (hu : ∀ i, ContDiffOn ℝ 2 (fun x => G.payoff x i) (Set.univ.pi G.actions)) :
    G.toStrategicGame.IsExactPotentialGame ↔
      ∀ x ∈ Set.univ.pi G.actions, ∀ i j (a : E i) (b : E j),
        fderiv ℝ (fderiv ℝ fun y => G.payoff y i) x (Pi.single j b) (Pi.single i a) =
          fderiv ℝ (fderiv ℝ fun y => G.payoff y j) x (Pi.single i a) (Pi.single j b) := by
  have hopen : IsOpen (Set.univ.pi G.actions) := isOpen_set_pi Set.finite_univ fun i _ => ho i
  have hcd (i : N) {x : ∀ j, E j} (hx : x ∈ Set.univ.pi G.actions) :
      ContDiffAt ℝ 2 (fun y => G.payoff y i) x := (hu i).contDiffAt (hopen.mem_nhds hx)
  have hd₁ (i : N) {x : ∀ j, E j} (hx : x ∈ Set.univ.pi G.actions) :
      DifferentiableAt ℝ (fun y => G.payoff y i) x := (hcd i hx).differentiableAt (by norm_num)
  have hd₂ (i : N) {x : ∀ j, E j} (hx : x ∈ Set.univ.pi G.actions) :
      DifferentiableAt ℝ (fderiv ℝ fun y => G.payoff y i) x :=
    ((hcd i hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  constructor
  · intro h x hx i j a b
    have hsnd := (hcd j hx).isSymmSndFDerivAt (by simp)
    rcases eq_or_ne i j with rfl | hij
    · exact hsnd _ _
    let v (y : ∀ k, E k) : ℝ := G.payoff y i - G.payoff y j
    let Dv (y : ∀ k, E k) : (∀ k, E k) →L[ℝ] ℝ :=
      fderiv ℝ (fun y => G.payoff y i) y - fderiv ℝ (fun y => G.payoff y j) y
    have hv {y : ∀ k, E k} (hy : y ∈ Set.univ.pi G.actions) : HasFDerivAt v (Dv y) y :=
      (hd₁ i hy).hasFDerivAt.sub (hd₁ j hy).hasFDerivAt
    -- The four-cycle test separates the moves of `i` and `j` in `v`.
    have hsplit (c : E i) (hci : c ∈ G.actions i) (d : E j) (hdj : d ∈ G.actions j) :
        v (Function.update (Function.update x j d) i c) =
          v (Function.update x i c) + (v (Function.update x j d) - v x) := by
      let σ : G.toStrategicGame.Profile := fun k => ⟨x k, hx k trivial⟩
      let c' : G.toStrategicGame.strategy i := ⟨c, hci⟩
      let d' : G.toStrategicGame.strategy j := ⟨d, hdj⟩
      have hval (τ : G.toStrategicGame.Profile) (k : N) (e : G.toStrategicGame.strategy k) :
          (fun l => (StrategicGame.deviate τ k e l).val) =
            Function.update (fun l => (τ l).val) k e.val :=
        funext (Function.apply_update (fun l (e : G.actions l) => e.val) τ k e)
      have hi (m : N) : G.toStrategicGame.payoff (StrategicGame.deviate σ i c') m =
          G.payoff (Function.update x i c) m := congrArg (G.payoff · m) (hval σ i c')
      have hj (m : N) : G.toStrategicGame.payoff (StrategicGame.deviate σ j d') m =
          G.payoff (Function.update x j d) m := congrArg (G.payoff · m) (hval σ j d')
      have hi_j (m : N) :
          G.toStrategicGame.payoff (StrategicGame.deviate (StrategicGame.deviate σ i c') j d') m =
            G.payoff (Function.update (Function.update x i c) j d) m :=
        congrArg (G.payoff · m) ((hval _ j d').trans
          (congrArg (Function.update · j d) (hval σ i c')))
      have hσ (m : N) : G.toStrategicGame.payoff σ m = G.payoff x m := rfl
      have h4 := StrategicGame.isExactPotentialGame_iff_four_cycle.mp h σ i j hij c' d'
      rw [hi, hi, hj, hj, hi_j, hi_j, hσ, hσ] at h4
      rw [Function.update_comm hij.symm]
      simp only [v]
      linarith
    -- Hence the derivative of `v` in direction `i` does not change when `j` moves.
    have hconst (d : E j) (hdj : d ∈ G.actions j) :
        (Dv (Function.update x j d)).comp (.single ℝ E i) = (Dv x).comp (.single ℝ E i) := by
      have h₁ := hasFDerivAt_slice (hv ((Set.update_mem_pi_iff_of_mem hx).mpr fun _ => hdj)) i
      rw [Function.update_of_ne hij] at h₁
      refine h₁.unique (((hasFDerivAt_slice (hv hx) i).add_const
        (v (Function.update x j d) - v x)).congr_of_eventuallyEq ?_)
      filter_upwards [(ho i).mem_nhds (hx i trivial)] with c hci using hsplit c hci d hdj
    have hDv : HasFDerivAt (fun y => (Dv y).comp (.single ℝ E i))
        (((compL ℝ (E i) (∀ k, E k) ℝ).flip (.single ℝ E i)).comp
          (fderiv ℝ (fderiv ℝ fun y => G.payoff y i) x -
            fderiv ℝ (fderiv ℝ fun y => G.payoff y j) x)) x :=
      ((compL ℝ (E i) (∀ k, E k) ℝ).flip (.single ℝ E i)).hasFDerivAt.comp x
        ((hd₂ i hx).hasFDerivAt.sub (hd₂ j hx).hasFDerivAt)
    have hzero := (hasFDerivAt_slice hDv j).unique
      ((hasFDerivAt_const ((Dv x).comp (.single ℝ E i)) (x j)).congr_of_eventuallyEq (by
        filter_upwards [(ho j).mem_nhds (hx j trivial)] with d hdj using hconst d hdj))
    have hab := congrArg (fun L => L b a) hzero
    simp only [comp_apply, flip_apply, compL_apply, sub_apply, zero_apply, sub_eq_zero] at hab
    exact hab.trans (hsnd _ _)
  · intro h
    refine isExactPotentialGame_of_hasFDerivWithinAt hc
      (D := fun i x => (fderiv ℝ (fun y => G.payoff y i) x).comp (.single ℝ E i))
      (D' := fun i x => ((compL ℝ (E i) (∀ j, E j) ℝ).flip (.single ℝ E i)).comp
        (fderiv ℝ (fderiv ℝ fun y => G.payoff y i) x)) ?_ ?_ ?_
    · intro x hx i
      exact (hasFDerivAt_slice (hd₁ i hx).hasFDerivAt i).hasFDerivWithinAt
    · intro x hx i
      exact (((compL ℝ (E i) (∀ j, E j) ℝ).flip (.single ℝ E i)).hasFDerivAt.comp x
        (hd₂ i hx).hasFDerivAt).hasFDerivWithinAt
    · intro x hx i j a b
      simpa using h x hx i j a b

end

end GameTheoryLib.ConstrainedGame
