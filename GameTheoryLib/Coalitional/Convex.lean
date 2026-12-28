module

public import GameTheoryLib.Coalitional.Domination
public import GameTheoryLib.Coalitional.MarginalVector

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex games

In a convex game, a player adds more to a larger coalition. Every order of the players then gives
a marginal vector in the core, so the core is not empty, and it contains the Shapley value.
Conversely, a game is convex if all its marginal vectors are in the core. The core of a convex game
is also its only stable set.

A convex game is a supermodular function of the coalition. This is unrelated to the convexity
of the core, which holds for every game.
-/

namespace GameTheoryLib.CoalitionalGame

public section

variable {N U : Type*} [DecidableEq N]

/-- A game is convex if two coalitions are together worth at most as much as their union and
their intersection.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), equation (3);
Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Definition 18.51. -/
@[expose]
def IsConvex [Zero U] [Add U] [LE U] (G : CoalitionalGame N U) : Prop :=
  ∀ S T, G.worth S + G.worth T ≤ G.worth (S ∪ T) + G.worth (S ∩ T)

variable [AddCommGroup U] [PartialOrder U] [IsOrderedAddMonoid U] {G : CoalitionalGame N U}

omit [IsOrderedAddMonoid U] in
/-- Convex games are superadditive: disjoint coalitions gain by joining.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), §2. -/
theorem IsConvex.worth_add_worth_le_of_disjoint (h : G.IsConvex) {S T : Finset N}
    (hST : Disjoint S T) : G.worth S + G.worth T ≤ G.worth (S ∪ T) := by
  simpa [Finset.disjoint_iff_inter_eq_empty.mp hST] using h S T

/-- A game is convex if and only if the marginal contribution of every player grows with the
coalition that they join. Players can form an infinite type.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.54, conditions 1 and 3;
Shapley, *Cores of Convex Games* (RAND P-4620, 1971), equation (6). -/
theorem isConvex_iff_marginal_le :
    G.IsConvex ↔ ∀ ⦃S T : Finset N⦄, S ⊆ T → ∀ i ∉ T,
      G.worth (insert i S) - G.worth S ≤ G.worth (insert i T) - G.worth T := by
  constructor
  · intro h S T hST i hi
    have h' := h (insert i S) T
    rw [Finset.insert_union, Finset.union_eq_right.mpr hST,
      Finset.insert_inter_of_notMem hi, Finset.inter_eq_left.mpr hST] at h'
    rw [sub_le_sub_iff]
    exact h'
  · intro h S T
    -- Add the players of `S` outside `T` one after the other, to `S ∩ T` and to `T`.
    have key (C : Finset N) (hC : Disjoint C T) :
        G.worth (S ∩ T ∪ C) - G.worth (S ∩ T) ≤ G.worth (T ∪ C) - G.worth T := by
      induction C using Finset.induction_on with
      | empty => simp
      | insert i C hi ih =>
        rw [Finset.disjoint_insert_left] at hC
        have hsub : S ∩ T ∪ C ⊆ T ∪ C :=
          Finset.union_subset_union Finset.inter_subset_right Finset.Subset.rfl
        have h' := h hsub i (by simp [hC.1, hi])
        rw [Finset.union_insert, Finset.union_insert]
        calc _ = (G.worth (insert i (S ∩ T ∪ C)) - G.worth (S ∩ T ∪ C)) +
              (G.worth (S ∩ T ∪ C) - G.worth (S ∩ T)) := by abel
          _ ≤ _ := add_le_add h' (ih hC.2)
          _ = _ := by abel
    have h' := key (S \ T) Finset.sdiff_disjoint
    rw [Finset.union_comm (S ∩ T), Finset.sdiff_union_inter, Finset.union_sdiff_self_eq_union,
      Finset.union_comm T, sub_le_sub_iff] at h'
    exact h'

section Finite

variable [Fintype N]

/-- In a convex game, the marginal vectors are in the core, for every order of the players.

Reference: Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 18.55 and Remark 18.56;
Shapley, *Cores of Convex Games* (RAND P-4620, 1971), proof of Theorem 4. -/
theorem IsConvex.marginalVector_mem_core {ι : Type*} [LinearOrder ι] (h : G.IsConvex) {e : N → ι}
    (he : Function.Injective e) : G.marginalVector e ∈ G.core := by
  refine ⟨G.sum_marginalVector he, fun S => ?_⟩
  induction S using Finset.induction_on_max_value e with
  | empty => simp
  | insert i S hi hmax ih =>
    have hS : S ⊆ ({j | e j < e i} : Finset N) := fun j hj => by
      simpa using (hmax j hj).lt_of_ne fun h' => hi (he h' ▸ hj)
    rw [Finset.sum_insert hi, marginalVector, filter_le_eq_insert he, ← sub_add_cancel
      (G.worth (insert i S)) (G.worth S)]
    exact add_le_add (isConvex_iff_marginal_le.mp h hS i (by simp)) ih

/-- The core of a convex game is not empty.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), Theorem 4. -/
theorem IsConvex.core_nonempty (h : G.IsConvex) : G.core.Nonempty :=
  ⟨_, h.marginalVector_mem_core (Fintype.equivFin N).injective⟩

omit [DecidableEq N] [Fintype N] in
/-- For nested coalitions `S ⊆ T`, there is an order in which the players in `S` come first,
followed by the other players in `T`. -/
private theorem exists_order [Finite N] {S T : Finset N} (hST : S ⊆ T) :
    ∃ e : N → ℕ, Function.Injective e ∧ (∀ i ∈ S, ∀ j, e j ≤ e i → j ∈ S) ∧
      ∀ i ∈ T, ∀ j, e j ≤ e i → j ∈ T := by
  classical
  cases nonempty_fintype N
  let n := Fintype.card N
  let f (i : N) : ℕ := Fintype.equivFin N i
  have hf (i : N) : f i < n := (Fintype.equivFin N i).isLt
  have hinj {i j : N} (h : f i = f j) : i = j := (Fintype.equivFin N).injective (Fin.ext h)
  refine ⟨fun i => f i + if i ∈ S then 0 else if i ∈ T then n else 2 * n, fun i j h => ?_,
    fun i hi j h => ?_, fun i hi j h => ?_⟩
  · have hi := hf i
    have hj := hf j
    refine hinj ?_
    dsimp only at h
    split_ifs at h <;> omega
  · have hi' := hf i
    by_contra hj
    simp only [hi, hj, ite_true, ite_false] at h
    split_ifs at h <;> omega
  · have hi' := hf i
    by_contra hj
    have hjS : j ∉ S := fun h' => hj (hST h')
    simp only [hi, hj, hjS, ite_true, ite_false] at h
    split_ifs at h <;> omega

/-- If a vector in the core gives the union and the intersection of two coalitions exactly their
worths, the inequality of convexity holds for these coalitions. -/
private theorem worth_add_worth_le_of_mem_core {x : N → U} (hx : x ∈ G.core) {S T : Finset N}
    (hi : ∑ i ∈ S ∩ T, x i = G.worth (S ∩ T)) (hu : ∑ i ∈ S ∪ T, x i = G.worth (S ∪ T)) :
    G.worth S + G.worth T ≤ G.worth (S ∪ T) + G.worth (S ∩ T) := by
  rw [← hi, ← hu, Finset.sum_union_inter]
  exact add_le_add (hx.2 S) (hx.2 T)

/-- A game with finitely many players is convex if and only if, for every order of the players,
the marginal vector is in the core.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), proofs of Theorems 4 and 5. The
statement there is about the faces of the core. -/
theorem isConvex_iff_forall_marginalVector_mem_core :
    G.IsConvex ↔ ∀ e : N → ℕ, Function.Injective e → G.marginalVector e ∈ G.core := by
  refine ⟨fun h e he => h.marginalVector_mem_core he, fun h S T => ?_⟩
  obtain ⟨e, he, hS, hT⟩ := exists_order
    ((Finset.inter_subset_left (s₂ := T)).trans (Finset.subset_union_left (s₁ := S)))
  exact worth_add_worth_le_of_mem_core (h e he) (G.sum_marginalVector_of_forall_le he hS)
    (G.sum_marginalVector_of_forall_le he hT)

/-- A game with finitely many players is convex if and only if, for any two nested coalitions,
some vector in the core gives both exactly their worths. In particular, in a convex game every
coalition receives exactly its worth from some vector in the core.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), Theorem 2 for two coalitions;
compare Theorem 5, which is `isConvex_iff_core_regular`; Maschler, Solan & Zamir, *Game Theory* (2nd
ed.), Theorem 18.60, for one coalition. -/
theorem isConvex_iff_forall_exists_mem_core :
    G.IsConvex ↔ ∀ ⦃S T : Finset N⦄, S ⊆ T →
      ∃ x ∈ G.core, ∑ i ∈ S, x i = G.worth S ∧ ∑ i ∈ T, x i = G.worth T := by
  refine ⟨fun h S T hST => ?_, fun h S T => ?_⟩
  · obtain ⟨e, he, hS, hT⟩ := exists_order hST
    exact ⟨_, h.marginalVector_mem_core he, G.sum_marginalVector_of_forall_le he hS,
      G.sum_marginalVector_of_forall_le he hT⟩
  · obtain ⟨x, hx, hi, hu⟩ := h
      ((Finset.inter_subset_left (s₂ := T)).trans (Finset.subset_union_left (s₁ := S)))
    exact worth_add_worth_le_of_mem_core hx hi hu

section Regular

variable {V : Type*} [AddCommGroup V] [LinearOrder V] [IsOrderedAddMonoid V]
  {G : CoalitionalGame N V}

omit [DecidableEq N] in
/-- Move as much as possible from `j` to `k` within the core. Then some coalition with `j` and
without `k` receives exactly its worth. -/
private theorem exists_transfer {a : N → V} (ha : a ∈ G.core) {j k : N} (hjk : j ≠ k) :
    ∃ b ∈ G.core, ∃ R : Finset N, j ∈ R ∧ k ∉ R ∧ ∑ i ∈ R, b i = G.worth R ∧
      (∀ i, i ≠ j → i ≠ k → b i = a i) ∧ b j + b k = a j + a k := by
  classical
  obtain ⟨R, hR, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun R : Finset N => j ∈ R ∧ k ∉ R) (fun R => ∑ i ∈ R, a i - G.worth R)
    ⟨{j}, by simp [hjk.symm]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR hmin
  let r := ∑ i ∈ R, a i - G.worth R
  have hr : 0 ≤ r := sub_nonneg.mpr (ha.2 R)
  let b : N → V := fun i => a i + ((if i = k then r else 0) - if i = j then r else 0)
  have hsum (S : Finset N) : ∑ i ∈ S, b i =
      ∑ i ∈ S, a i + ((if k ∈ S then r else 0) - if j ∈ S then r else 0) := by
    simp only [b, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq']
  refine ⟨b, ⟨by simpa [hsum] using ha.1, fun S => ?_⟩, R, hR.1, hR.2, ?_, fun i hj hk => ?_, ?_⟩
  · rw [hsum]
    by_cases hj : j ∈ S <;> by_cases hk : k ∈ S
    · simpa [hj, hk] using ha.2 S
    · simp only [hj, hk, ite_true, ite_false, zero_sub, ← sub_eq_add_neg]
      exact le_sub_comm.mp (hmin S ⟨hj, hk⟩)
    · simpa [hj, hk] using (ha.2 S).trans (le_add_of_nonneg_right hr)
    · simpa [hj, hk] using ha.2 S
  · simp [hsum, hR.1, hR.2, r]
  · simp [b, hj, hk]
  · simp only [b, hjk, hjk.symm, ite_true, ite_false]
    abel

variable (hreg : ∀ x ∈ G.core, ∀ S T, ∑ i ∈ S, x i = G.worth S → ∑ i ∈ T, x i = G.worth T →
  ∑ i ∈ S ∪ T, x i = G.worth (S ∪ T) ∧ ∑ i ∈ S ∩ T, x i = G.worth (S ∩ T))

include hreg

/-- Shapley's Lemma 2, with a larger coalition `T` that already receives its worth. -/
private theorem exists_insert {S : Finset N} {j : N} (hj : j ∉ S) (T : Finset N)
    (hT : insert j S ⊆ T) {a : N → V} (ha : a ∈ G.core) (haS : ∑ i ∈ S, a i = G.worth S)
    (haT : ∑ i ∈ T, a i = G.worth T) :
    ∃ b ∈ G.core, (∀ i ∈ S, b i = a i) ∧ ∑ i ∈ insert j S, b i = G.worth (insert j S) := by
  induction T using Finset.strongInduction generalizing a with
  | H T ih =>
    rcases hT.eq_or_ssubset with rfl | hlt
    · exact ⟨a, ha, fun _ _ => rfl, haT⟩
    obtain ⟨k, hkT, hk⟩ := Finset.exists_of_ssubset hlt
    have hkj : j ≠ k := fun h => hk (h ▸ Finset.mem_insert_self j S)
    have hkS : k ∉ S := fun h => hk (Finset.mem_insert_of_mem h)
    have hjT := hT (Finset.mem_insert_self j S)
    obtain ⟨b, hb, R, hjR, hkR, hbR, hba, hbjk⟩ := exists_transfer ha hkj
    have hbS (i : N) (hi : i ∈ S) : b i = a i :=
      hba i (fun h => hj (h ▸ hi)) fun h => hkS (h ▸ hi)
    have hbT : ∑ i ∈ T, b i = G.worth T := by
      have hkT' : k ∈ T.erase j := Finset.mem_erase.mpr ⟨hkj.symm, hkT⟩
      rw [← haT, ← Finset.add_sum_erase T b hjT, ← Finset.add_sum_erase T a hjT,
        ← Finset.add_sum_erase _ b hkT', ← Finset.add_sum_erase _ a hkT', ← add_assoc, hbjk,
        add_assoc]
      congr 2
      exact Finset.sum_congr rfl fun i hi => by
        simp only [Finset.mem_erase] at hi
        exact hba i hi.2.1 hi.1
    have hQ := (hreg b hb _ T (hreg b hb S R ((Finset.sum_congr rfl hbS).trans haS) hbR).1 hbT).2
    have hsub : insert j S ⊆ (S ∪ R) ∩ T := Finset.subset_inter
      (Finset.insert_subset (Finset.mem_union_right S hjR) Finset.subset_union_left) hT
    have hlt' : (S ∪ R) ∩ T ⊂ T := Finset.inter_subset_right.ssubset_of_mem_notMem hkT
      fun h => (Finset.mem_union.mp (Finset.mem_inter.mp h).1).elim hkS hkR
    obtain ⟨c, hc, hcb, hcS⟩ := ih _ hlt' hsub hb ((Finset.sum_congr rfl hbS).trans haS) hQ
    exact ⟨c, hc, fun i hi => (hcb i hi).trans (hbS i hi), hcS⟩

/-- A core vector that gives `S` its worth can be changed outside `S` so that `S ∪ D` also
receives its worth. -/
private theorem exists_union {S : Finset N} (D : Finset N) {a : N → V} (ha : a ∈ G.core)
    (haS : ∑ i ∈ S, a i = G.worth S) :
    ∃ b ∈ G.core, (∀ i ∈ S, b i = a i) ∧ ∑ i ∈ S ∪ D, b i = G.worth (S ∪ D) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨a, ha, fun _ _ => rfl, by simpa using haS⟩
  | insert j D _ ih =>
    obtain ⟨b, hb, hba, hbD⟩ := ih
    rw [Finset.union_insert]
    by_cases hj : j ∈ S ∪ D
    · exact ⟨b, hb, hba, by rwa [Finset.insert_eq_self.mpr hj]⟩
    obtain ⟨c, hc, hcb, hcD⟩ := exists_insert hreg hj Finset.univ (Finset.subset_univ _) hb hbD hb.1
    exact ⟨c, hc, fun i hi => (hcb i (Finset.mem_union_left D hi)).trans (hba i hi), hcD⟩

end Regular

/-- **Shapley's theorem on regular cores.** A game with finitely many players is convex if and only
if its core is not empty and has the following property. If a vector in the core gives two
coalitions exactly their worths, it also gives their union and their intersection exactly their
worths.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), Theorem 5, with the definition of
regularity in equation (13). The proof follows Lemmas 1 and 2 and Theorem 2 there. -/
theorem isConvex_iff_core_regular {V : Type*} [AddCommGroup V] [LinearOrder V]
    [IsOrderedAddMonoid V] {G : CoalitionalGame N V} :
    G.IsConvex ↔ G.core.Nonempty ∧ ∀ x ∈ G.core, ∀ S T,
      ∑ i ∈ S, x i = G.worth S → ∑ i ∈ T, x i = G.worth T →
        ∑ i ∈ S ∪ T, x i = G.worth (S ∪ T) ∧ ∑ i ∈ S ∩ T, x i = G.worth (S ∩ T) := by
  refine ⟨fun h => ⟨h.core_nonempty, fun x hx S T hS hT => ?_⟩, fun ⟨⟨a, ha⟩, hreg⟩ => ?_⟩
  · have hle := h S T
    rw [← hS, ← hT, ← Finset.sum_union_inter] at hle
    have hu := hx.2 (S ∪ T)
    have hi := hx.2 (S ∩ T)
    exact ⟨le_antisymm (le_of_add_le_add_right (hle.trans (add_le_add_right hi _))) hu,
      le_antisymm (le_of_add_le_add_left (hle.trans (add_le_add_left hu _))) hi⟩
  · refine isConvex_iff_forall_exists_mem_core.mpr fun S T hST => ?_
    obtain ⟨b, hb, -, hbS⟩ := exists_union hreg (S := ∅) S ha (by simp)
    rw [Finset.empty_union] at hbS
    obtain ⟨c, hc, hcb, hcT⟩ := exists_union hreg T hb hbS
    rw [Finset.union_eq_right.mpr hST] at hcT
    exact ⟨c, hc, (Finset.sum_congr rfl hcb).trans hbS, hcT⟩

/-- The Shapley value of a convex game is in the core.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), Theorem 7;
Maschler, Solan & Zamir, *Game Theory* (2nd ed.), Theorem 19.32. -/
theorem IsConvex.shapleyValue_mem_core {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {G : CoalitionalGame N K} (h : G.IsConvex) :
    G.shapleyValue ∈ G.core := by
  have hcard : Fintype.card (N ≃ Fin (Fintype.card N)) = (Fintype.card N).factorial :=
    Fintype.card_equiv (Fintype.equivFin N)
  have hpos : (0 : K) < (Fintype.card N).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hx := (G.convex_core (K := K)).sum_mem (t := Finset.univ)
    (w := fun _ : N ≃ Fin (Fintype.card N) => ((Fintype.card N).factorial : K)⁻¹)
    (z := fun e => G.marginalVector e) (fun _ _ => (inv_pos.mpr hpos).le)
    (by rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'])
    fun e _ => h.marginalVector_mem_core e.injective
  convert hx using 1
  funext i
  rw [shapleyValue_eq_sum_marginalVector, div_eq_inv_mul, Finset.mul_sum, Finset.sum_apply]
  rfl

section Stable

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {G : CoalitionalGame N K}

/-- In a convex game, a feasible payoff vector outside the core is dominated by a vector in the
core.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), proof of Theorem 8. -/
theorem IsConvex.exists_mem_core_dominates (h : G.IsConvex) {x : N → K}
    (hx : ∑ i, x i ≤ G.worth Finset.univ) (hxc : x ∉ G.core) :
    ∃ y ∈ G.core, G.Dominates y x := by
  obtain ⟨S₀, hS₀⟩ : ∃ S, ∑ i ∈ S, x i < G.worth S := by
    by_contra! hle
    exact hxc ⟨hx.antisymm (hle Finset.univ), hle⟩
  have hne₀ : S₀.Nonempty := by
    by_contra! he
    simp [he] at hS₀
  -- Take the coalition `S` with the largest gain `g` per member.
  let gain (S : Finset N) : K := (G.worth S - ∑ i ∈ S, x i) / S.card
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image ({S | S.Nonempty} : Finset (Finset N)) gain
    ⟨S₀, by simpa using hne₀⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hmax
  have hcard {T : Finset N} (hT : T.Nonempty) : (0 : K) < T.card := Nat.cast_pos.mpr hT.card_pos
  have hg : 0 < gain S := (div_pos (sub_pos.mpr hS₀) (hcard hne₀)).trans_le (hmax S₀ hne₀)
  have hgS : S.card * gain S = G.worth S - ∑ i ∈ S, x i := mul_div_cancel₀ _ (hcard hS).ne'
  have hgT (T : Finset N) : G.worth T - ∑ i ∈ T, x i ≤ T.card * gain S := by
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    · rw [← div_le_iff₀' (hcard hT)]
      exact hmax T hT
  obtain ⟨c, hc, hcS, -⟩ := isConvex_iff_forall_exists_mem_core.mp h (Finset.Subset.refl S)
  -- The members of `S` share their gain equally, and the others receive a vector of the core.
  let y (i : N) : K := if i ∈ S then x i + gain S else c i
  have hy (T : Finset N) : ∑ i ∈ T, y i =
      ∑ i ∈ T ∩ S, x i + (T ∩ S).card * gain S + (∑ i ∈ T ∪ S, c i - ∑ i ∈ S, c i) := by
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.sdiff_eq_filter, ← Finset.sdiff_union_self_eq_union,
      Finset.sum_union Finset.sdiff_disjoint, add_sub_cancel_right]
  refine ⟨y, ⟨?_, fun T => ?_⟩, S, hS, ?_, fun i hi => ?_⟩
  · rw [hy, Finset.univ_inter, Finset.union_eq_left.mpr (Finset.subset_univ S), hgS, hc.1, hcS]
    ring
  · rw [hy, hcS]
    linarith only [hgT (T ∩ S), hc.2 (T ∪ S), h T S]
  · rw [hy, Finset.inter_self, Finset.union_self, hgS]
    exact le_of_eq (by ring)
  · simp only [y, ite_eq_left hi]
    exact lt_add_of_pos_right _ hg

/-- The core of a convex game is its only stable set.

Reference: Shapley, *Cores of Convex Games* (RAND P-4620, 1971), Theorem 8. -/
theorem IsConvex.isStableSet_iff (h : G.IsConvex) {V : Set (N → K)} :
    G.IsStableSet V ↔ V = G.core := by
  constructor
  · refine fun hV => Set.Subset.antisymm (fun x hx => ?_) hV.core_subset
    by_contra hxc
    obtain ⟨y, hy, hyx⟩ := h.exists_mem_core_dominates ((hV x).mp hx).1 hxc
    exact ((hV x).mp hx).2 y (hV.core_subset hy) hyx
  · rintro rfl x
    refine ⟨fun hx => ⟨hx.1.le, fun y _ => not_dominates_of_mem_core hx y⟩, fun ⟨hx, hd⟩ => ?_⟩
    by_contra hxc
    obtain ⟨y, hy, hyx⟩ := h.exists_mem_core_dominates hx hxc
    exact hd y hy hyx

end Stable

end Finite

end

end GameTheoryLib.CoalitionalGame
