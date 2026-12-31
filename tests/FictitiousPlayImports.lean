import GameTheoryLib.Repeated.Learning.FictitiousPlayTwoPlayer

open GameTheoryLib

-- The original two-player import also exposes the general Cesàro criterion.
example {N : Type*} [Fintype N] [DecidableEq N] {G : StrategicGame N ℝ}
    [∀ i, Finite (G.strategy i)] {s : ℕ → G.Profile} :
    G.ConvergesInBeliefs s ↔ G.ConvergesInBeliefsCesaro s :=
  G.convergesInBeliefs_iff_cesaro

example (G : TwoPlayerGame (Fin 2) (Fin 2) ℝ) (h : G.IsNondegenerate) :
    G.toStrategicGame.HasFictitiousPlayProperty :=
  h.hasFictitiousPlayProperty
