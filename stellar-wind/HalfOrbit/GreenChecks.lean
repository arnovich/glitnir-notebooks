import HalfOrbit.Green

open Real Set

example {a b : ℝ} {H P A C v : ℝ → ℝ} (hab : a < b) (hlen : b - a ≤ Real.pi)
    (hH : ContinuousOn H (Icc a b)) (hP : ContinuousOn P (Icc a b))
    (hA : ContinuousOn A (Icc a b)) (hC : ContinuousOn C (Icc a b))
    (hv : ContinuousOn v (Icc a b))
    (dH : ∀ t ∈ Ioo a b, HasDerivAt H (P t) t)
    (dP : ∀ t ∈ Ioo a b, HasDerivAt P (-(A t * H t)) t)
    (h0 : H a = 0) (hp : 0 < P a)
    (lo : ∀ t ∈ Icc a b, -(1:ℝ)/16 ≤ A t)
    (hi : ∀ t ∈ Icc a b, A t ≤ 3 * C t / 2)
    (cpos : ∀ t ∈ Icc a b, 0 < C t)
    (cle : ∀ t ∈ Icc a b, C t ≤ 2)
    (Amax : ∀ t ∈ Icc a b, A t ≤ 1 + v t)
    (v0 : ∀ t ∈ Icc a b, 0 ≤ v t)
    (v2 : ∀ t ∈ Icc a b, v t ≤ 2)
    (vint : (∫ t in a..b, v t) ≤ 2 / Real.sqrt 3) : 0 < ∫ t in a..b, C t * H t :=
  HalfOrbit.green_pos hab hlen hH hP hA hC hv dH dP h0 hp lo hi cpos cle Amax v0 v2 vint

#print axioms HalfOrbit.green_pos
