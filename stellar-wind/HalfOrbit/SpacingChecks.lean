import HalfOrbit.Spacing

/-! The Green function proof needs a strict bound on any subinterval. -/
open Real Set

example {H p A v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (cH : ContinuousOn H (Icc a b)) (cp : ContinuousOn p (Icc a b))
    (cv : ContinuousOn v (Icc a b))
    (dH : ∀ t ∈ Ioo a b, HasDerivAt H (p t) t)
    (dp : ∀ t ∈ Ioo a b, HasDerivAt p (-(A t) * H t) t)
    (ma : ∀ t ∈ Ioo a b, A t ≤ 1 + v t)
    (mv : ∀ t ∈ Ioo a b, v t ∈ Icc 0 2)
    (iv : (∫ t in a..b, v t) ≤ 2 / √3)
    (za : H a = 0) (zb : H b = 0)
    (pa : 0 < p a) (pb : p b < 0) (pos : ∀ t ∈ Ioo a b, 0 < H t) :
    (11 : ℝ) / 5 < b - a :=
  HalfOrbit.zero_spacing hab cH cp cv dH dp ma mv iv za zb pa pb pos

#print axioms HalfOrbit.zero_spacing
