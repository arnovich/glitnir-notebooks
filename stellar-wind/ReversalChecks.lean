import Reversal

/-! Check the exact physical schedules and signs independently of the proof. -/

open Real Set OrbitLoss Reversal

example (a : ℝ) (ha : a ∈ Icc (0:ℝ) (3/5)) :
    Capped π 1 id (wind a) ∧ wind a π = 3/5 ∧
    (∀ t ∈ Icc 0 a, wind a t = t) ∧
    (∀ t ∈ Icc a (π - (3/5-a)), wind a t = a) ∧
    (∀ t ∈ Icc (π - (3/5-a)) π, wind a t = t - (π - 3/5)) :=
  schedule ha

example :
    (∃ θ r p, Newton π θ (wind (3/20)) r p ∧ energy₂ (3/5) (r π) (p π) < 0) ∧
    (∃ θ r p, Newton π θ (wind (9/20)) r p ∧ 0 < energy₂ (3/5) (r π) (p π)) :=
  reversal

example {θ r p : ℝ → ℝ} (n : Newton π θ (wind (3/20)) r p) :
    energy₂ (3/5) (r π) (p π) < 0 := short_first n

example {θ r p : ℝ → ℝ} (n : Newton π θ (wind (9/20)) r p) :
    0 < energy₂ (3/5) (r π) (p π) := long_first n

#print axioms Reversal.schedule
#print axioms Reversal.short_first
#print axioms Reversal.long_first
#print axioms Reversal.reversal

open Filter

example {a : ℝ} (ha : a ∈ Icc (0:ℝ) (3/5)) :
    ∃ θ r p, ∀ T : ℝ, 0 ≤ T → Newton T θ (stopped a) r p :=
  forever ha

example {θ r p : ℝ → ℝ} (n : ∀ T : ℝ, 0 ≤ T → Newton T θ (stopped (3/20)) r p) :
    ∃ R : ℝ, ∀ t : ℝ, 0 ≤ t → r t ≤ R := remains_bounded n

example {θ r p : ℝ → ℝ} (n : ∀ T : ℝ, 0 ≤ T → Newton T θ (stopped (9/20)) r p) :
    Tendsto r atTop atTop := escapes n

#print axioms Reversal.forever
#print axioms Reversal.remains_bounded
#print axioms Reversal.escapes
