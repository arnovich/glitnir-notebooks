import HalfOrbit.Sign

open HalfOrbit Set

example {T : ℝ} {A C v : ℝ → ℝ} (k : Bounds T A C v) :
    ∃ w p : ℝ → ℝ, Adjoint T A C 1 w p ∧ w T = 0 ∧ p T = 0 ∧
      ∀ t ∈ Ico 0 T, 0 < w t :=
  no_switch k

example {T s : ℝ} {A C v : ℝ → ℝ} (k : Bounds T A C v) (hs : s ∈ Ico 0 T) :
    ∃ w p : ℝ → ℝ, ∃ d : ℝ, Adjoint T A C d w p ∧ w T = 0 ∧ p T = -1 ∧
      (∀ t ∈ Ico 0 s, w t < 0) ∧ (∀ t ∈ Ioo s T, 0 < w t) :=
  one_sign k hs

example {T s b : ℝ} {A C v : ℝ → ℝ} (k : Bounds T A C v)
    (hs : 0 ≤ s) (hb : b < T) (hsb : s < b) :
    ∃ w p : ℝ → ℝ, ∃ d : ℝ, Adjoint T A C d w p ∧ w T = 1 ∧
      (∀ t ∈ Ico 0 s, 0 < w t) ∧ (∀ t ∈ Ioo s b, w t < 0) ∧
      (∀ t ∈ Ioo b T, 0 < w t) :=
  two_signs k hs hb hsb

#print axioms HalfOrbit.no_switch
#print axioms HalfOrbit.one_sign
#print axioms HalfOrbit.two_signs
