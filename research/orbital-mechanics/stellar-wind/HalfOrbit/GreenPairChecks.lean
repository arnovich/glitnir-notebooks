import HalfOrbit.GreenPair

open Set HalfOrbit

example {T : ℝ} {A C v H D U W : ℝ → ℝ} (b : Bounds T A C v)
    (h : Adjoint T A C 0 H D) (u : Adjoint T A C 1 U W)
    (hT : H T = 0) (dT : D T = -1) (uT : U T = 0) (wT : W T = 0)
    (s : ℝ) (hs : s ∈ Ico 0 T) : 0 < U s ∧ 0 < D s * U s - H s * W s :=
  green_pair b h u hT dT uT wT s hs

#print axioms HalfOrbit.green_pair
