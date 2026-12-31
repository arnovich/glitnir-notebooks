import Band.Calibration

/-! # The angular support test

At proportional controls the progress speed is the squared length of
the control pair. Its two angular coordinates are p²−s² and 2ps.
The first moment of the latter comes from the derivative of ab. -/
namespace Chain.Band
open Set
noncomputable section

def weight (c d e t : ℝ) : ℝ := Real.sqrt (c^2+(d+e*t)^2)

theorem weight_cont (c d e : ℝ) : Continuous (weight c d e) := by
  unfold weight
  fun_prop

theorem primitive (h c d e t : ℝ) :
    HasDerivAt (fun t => ∫ u in (-h/2)..t, weight c d e u) (weight c d e t) t := by
  have H := weight_cont c d e
  exact intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable _ _)
    H.aestronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt

theorem angular (c d e t a b : ℝ) :
    c*(a^2-b^2)+(d+e*t)*(2*a*b) - weight c d e t*(a^2+b^2) ≤ 0 := by
  apply sub_nonpos.mpr
  unfold weight
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linear_combination sq_nonneg (2*c*a*b-(d+e*t)*(a^2-b^2))

namespace Scale
variable {g K P S l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes} (q : Scale g K P S)

def progress (x y : ℝ) : ℝ := q.M*(1-x)+q.N*y-(P+S)/2

def difference (x y : ℝ) : ℝ := q.M*(1-x)-q.N*y

def overlap (b y : ℝ) : ℝ := q.M*q.N/K*(b^2+y^2)+2*g*q.M/K*y

def moment (x a b y : ℝ) : ℝ := 2*q.N*K*(1-x)-2*q.M*K*y-2*q.M*q.N*(a*b)

def support (c d e x a b y : ℝ) : ℝ :=
  c*q.difference x y + (d-e*(S-P)/2)*q.overlap b y + e*q.moment x a b y -
    ∫ u in (-(P+S)/2)..q.progress x y, weight c d e u

theorem continuous (c d e : ℝ) :
    Continuous (fun v : Rigidity.Vector => q.support c d e (v 0) (v 1) (v 2) (v 3)) := by
  have h : Continuous (fun t => ∫ u in (-(P+S)/2)..t, weight c d e u) :=
    continuous_iff_continuousAt.mpr fun t => (primitive _ _ _ _ t).continuousAt
  have u : Continuous (fun v : Rigidity.Vector => q.progress (v 0) (v 3)) := by
    unfold progress
    fun_prop
  have hv : Continuous (fun v : Rigidity.Vector =>
      c*q.difference (v 0) (v 3) + (d-e*(S-P)/2)*q.overlap (v 2) (v 3) +
      e*q.moment (v 0) (v 1) (v 2) (v 3)) := by
    unfold difference overlap moment
    fun_prop
  exact hv.sub (h.comp u)

/-- Derivatives collected by observable, before subtracting out the
components due to the two control errors. -/
def derived (c d e x a b y p s : ℝ) : ℝ :=
  c*(q.M*(p*a)-q.N*(s*b)) +
  (d-e*(S-P)/2)*(q.M*q.N/K*(2*K*a*b-2*g*b^2)+2*g*q.M/K*(s*b)) +
  e*(2*q.N*K*(p*a)-2*q.M*K*(s*b)-
    2*q.M*q.N*((p*x-g*a-K*b)*b+a*(K*a-g*b-s*y))) -
  weight c d e (q.progress x y)*(q.M*(p*a)+q.N*(s*b))

theorem derivative (c d e : ℝ) (hz : Motion g K p s l r z) (t : ℝ) (ht : t ∈ Icc l r) :
    HasDerivWithinAt (fun u => q.support c d e (z.x u) (z.a u) (z.b u) (z.y u))
      (q.derived c d e (z.x t) (z.a t) (z.b t) (z.y t) (p t) (s t)) (Icc l r) t := by
  have X := (hz.input t ht).const_sub 1
  have A := hz.first t ht
  have B := hz.second t ht
  have Y := hz.output t ht
  have T := (((X.const_mul q.M).add (Y.const_mul q.N)).sub_const ((P+S)/2))
  have D := (X.const_mul q.M).sub (Y.const_mul q.N)
  have U := (((B.pow 2).add (Y.pow 2)).const_mul (q.M*q.N/K)).add
    (Y.const_mul (2*g*q.M/K))
  have W := ((X.const_mul (2*q.N*K)).sub (Y.const_mul (2*q.M*K))).sub
    ((A.mul B).const_mul (2*q.M*q.N))
  have Z := (primitive (P+S) c d e (q.progress (z.x t) (z.y t))).comp_hasDerivWithinAt t T
  refine ((((D.const_mul c).add (U.const_mul (d-e*(S-P)/2))).add
    (W.const_mul e)).sub Z).congr_deriv ?_
  unfold derived
  ring

end Scale
end
end Chain.Band
