import HalfOrbit.Linear

/-! Terminal data for the comparison equations. -/
open Set

example {T : ℝ} {A C : ℝ → ℝ} (ht : 0 ≤ T)
    (ca : ContinuousOn A (Icc 0 T)) (cc : ContinuousOn C (Icc 0 T))
    (ba : ∀ t ∈ Icc 0 T, |A t| ≤ 3) (bc : ∀ t ∈ Icc 0 T, |C t| ≤ 2)
    (x p : ℝ) (hx : |x| ≤ 1) (hp : |p| ≤ 1) :
    ∃ w v : ℝ → ℝ, w T = x ∧ v T = p ∧ ContinuousOn w (Icc 0 T) ∧ ContinuousOn v (Icc 0 T) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt w (v t) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt v (C t - A t*w t) t) :=
  HalfOrbit.linear_exists ht ca cc ba bc x p hx hp

#print axioms HalfOrbit.linear_exists
