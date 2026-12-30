module

public import GameTheoryLib.MathlibExtras.StandardFunction
public import GameTheoryLib.NormalForm.Basic

/-!
# Games with standard best responses

Actions are nonnegative numbers, and each player has one best response to every profile. If the
best-response map is standard, that is, monotone and scalable, then the game has at most one pure
Nash equilibrium. An equilibrium exists if and only if some profile is at least as large as the
best response to it, and best-response play then converges to it from every start.

Upper bounds on the actions always give an equilibrium.
-/

namespace GameTheoryLib.StrategicGame

public section

open Filter Function MathlibExtras Topology
open scoped NNReal

variable {N U : Type*} [DecidableEq N] [LE U] {g : (N → ℝ≥0) → N → ℝ≥0}

section Unbounded

variable {u : (N → ℝ≥0) → N → U}

/-- With unique best responses, the pure Nash equilibria are the fixed points of the
best-response map. -/
theorem isNashEquilibrium_iff_isFixedPt
    (hbr : ∀ σ i a, IsBestResponse (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) σ i a ↔ a = g σ i)
    (σ : N → ℝ≥0) :
    IsNashEquilibrium (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) σ ↔ IsFixedPt g σ := by
  rw [isNashEquilibrium_iff_isBestResponse, IsFixedPt, funext_iff]
  exact forall_congr' fun i => (hbr σ i _).trans eq_comm

variable [Finite N]

/-- **Standard best responses allow at most one pure Nash equilibrium.**

Reference: Lasaulce & Tembine, *Game Theory and Learning for Wireless Networks* (2011),
Theorem 74. The theorem also claims that an equilibrium exists. That part needs the extra
condition in `exists_isNashEquilibrium_iff_of_isStandard`. -/
theorem isNashEquilibrium_eq_of_isStandard (hg : IsStandard g)
    (hbr : ∀ σ i a, IsBestResponse (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) σ i a ↔ a = g σ i)
    {σ τ : N → ℝ≥0} (hσ : IsNashEquilibrium (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) σ)
    (hτ : IsNashEquilibrium (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) τ) : σ = τ :=
  hg.eq_of_isFixedPt ((isNashEquilibrium_iff_isFixedPt hbr σ).mp hσ)
    ((isNashEquilibrium_iff_isFixedPt hbr τ).mp hτ)

/-- A game with standard best responses has a pure Nash equilibrium if and only if some profile is
at least as large as the best response to it. -/
theorem exists_isNashEquilibrium_iff_of_isStandard (hg : IsStandard g)
    (hbr : ∀ σ i a, IsBestResponse (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) σ i a ↔ a = g σ i) :
    (∃ σ, IsNashEquilibrium (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) σ) ↔ ∃ τ, g τ ≤ τ :=
  (exists_congr fun σ => isNashEquilibrium_iff_isFixedPt hbr σ).trans hg.exists_isFixedPt_iff

/-- **Simultaneous best-response play converges to the equilibrium from every start.** -/
theorem tendsto_iterate_of_isStandard (hg : IsStandard g)
    (hbr : ∀ σ i a, IsBestResponse (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) σ i a ↔ a = g σ i)
    {σ : N → ℝ≥0} (hσ : IsNashEquilibrium (⟨fun _ => ℝ≥0, u⟩ : StrategicGame N U) σ)
    (τ : N → ℝ≥0) : Tendsto (fun n => g^[n] τ) atTop (𝓝 σ) :=
  hg.tendsto_iterate ((isNashEquilibrium_iff_isFixedPt hbr σ).mp hσ) τ

end Unbounded

section Bounded

variable [Finite N] {P : N → ℝ≥0} {u : (∀ i, Set.Iic (P i)) → N → U}

/-- **With bounded actions, standard best responses give exactly one pure Nash equilibrium.** Each
player `i` chooses an action in `[0, P i]` and responds with the smaller of `g` and `P i`.
Simultaneous best-response play converges to the equilibrium from every start. -/
theorem existsUnique_isNashEquilibrium_of_isStandard (hg : IsStandard g) (hP : ∀ i, 0 < P i)
    (hbr : ∀ (σ : ∀ i, Set.Iic (P i)) i (a : Set.Iic (P i)),
      IsBestResponse (⟨fun i => Set.Iic (P i), u⟩ : StrategicGame N U) σ i a ↔
        (a : ℝ≥0) = min (g (fun j => σ j) i) (P i)) :
    ∃ σ : ∀ i, Set.Iic (P i),
      (∀ τ, IsNashEquilibrium (⟨fun i => Set.Iic (P i), u⟩ : StrategicGame N U) τ ↔ τ = σ) ∧
      ∀ τ : N → ℝ≥0, Tendsto (fun n => (fun x i => min (g x i) (P i))^[n] τ) atTop
        (𝓝 fun i => (σ i : ℝ≥0)) := by
  obtain ⟨x, hx, huniq⟩ := hg.existsUnique_isFixedPt_min hP
  have hiff (τ : ∀ i, Set.Iic (P i)) :
      IsNashEquilibrium (⟨fun i => Set.Iic (P i), u⟩ : StrategicGame N U) τ ↔
        IsFixedPt (fun x i => min (g x i) (P i)) fun i => (τ i : ℝ≥0) := by
    rw [isNashEquilibrium_iff_isBestResponse, IsFixedPt, funext_iff]
    exact forall_congr' fun i => (hbr τ i _).trans eq_comm
  refine ⟨fun i => ⟨x i, (congrFun hx i).ge.trans (min_le_right _ _)⟩, fun τ => ?_,
    (hg.min_const hP).tendsto_iterate hx⟩
  rw [hiff τ]
  refine ⟨fun h => funext fun i => Subtype.ext (congrFun (huniq _ h) i), ?_⟩
  rintro rfl
  exact hx

end Bounded

end

end GameTheoryLib.StrategicGame
