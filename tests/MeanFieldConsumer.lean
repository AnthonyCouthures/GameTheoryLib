import GameTheoryLib.MeanField

open GameTheoryLib MeanFieldGame Convexity

variable {T : ℕ} {X A : Type*}

-- With constant payoffs every policy is an equilibrium, even on infinite types.
example (μ : MixedStrategy ℕ) (P : Fin T → ℕ → ℕ → MixedStrategy (ℕ × ℕ) → MixedStrategy ℕ)
    (c : ℝ) (π : Policy T ℕ ℕ) : (MeanFieldGame.mk μ P fun _ _ _ _ => c).IsEquilibrium π := by
  intro π'
  simp only [value, iConvexComb_const, le_refl]

-- With one decision time there are no transitions, and a player's flow is one joint law.
example (G : MeanFieldGame 0 X A) (π : Policy 0 X A) (ν : Flow 0 X A) :
    G.occupation π ν = fun _ => joint G.initial (π 0) := by
  funext t
  obtain rfl : t = 0 := Fin.fin_one_eq_zero t
  exact occupation_zero

-- The state law of a flow follows the transitions, whatever the policy does.
example (G : MeanFieldGame T X A) (π : Policy T X A) (t : Fin T) :
    stateLaw (G.flow π t.succ) = G.nextState t (G.flow π t.castSucc) (G.flow π t.castSucc) := by
  rw [flow_succ, stateLaw_joint]

-- A larger tolerance keeps an approximate equilibrium.
example (G : MeanFieldGame T X A) {π : Policy T X A} (h : G.IsEquilibrium π) {ε : ℝ}
    (hε : 0 ≤ ε) : G.IsApproxEquilibrium ε π :=
  fun π' => (h π').trans (le_add_of_nonneg_right hε)
