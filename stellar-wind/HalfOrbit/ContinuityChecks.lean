import HalfOrbit.Continuity

/-! Continuity over a common physical-time observation window. -/
open OrbitLoss Set Real

example {T F δ : ℝ} {θ φ q f r R p P : ℝ → ℝ}
    (n : Newton T θ q r p) (m : Newton T φ f R P)
    (d : Capped T F id q) (e : Capped T F id f)
    (ht : 0 ≤ T) (hf : 0 < F) (hq : q T ≤ 1) (hu : f T ≤ 1)
    (hδ : 0 ≤ δ) (hl : ∀ t ∈ Icc 0 T, |q t - f t| ≤ δ) :
    max |θ T - φ T| (max |r T - R T| |p T - P T|) ≤ (1+2*T)*exp (10*T)*δ :=
  HalfOrbit.stability n m d e ht hf hq hu hδ hl

#print axioms HalfOrbit.stability
