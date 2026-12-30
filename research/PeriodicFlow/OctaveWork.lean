import PeriodicFlow.OctaveBalance

/-! Test the signed evolution of a single octave against its excess above
the floor. The square of the excess is differentiable at every crossing,
so the balance needs no assumption on the number of activation times. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory
open scoped Topology

def octaveActive (N : ℝ) (u : ℝ → Spectrum) (R t : ℝ) :=
  max 0 (criticalBand N R (2*R) u t - octaveFloor)

def octaveWork (N : ℝ) (u : ℝ → Spectrum) (R s t : ℝ) :=
  ∫ x in s..t, octaveActive N u R x * octaveFlow N u R x

def octaveCost (N : ℝ) (u : ℝ → Spectrum) (R s t : ℝ) :=
  (octaveActive N u R s ^ 2 - octaveActive N u R t ^ 2 + 4*octaveWork N u R s t) / (4*R^2)

/-- Squaring the positive part removes the derivative discontinuity at zero. -/
private theorem active_sq_deriv (x : ℝ) :
    HasDerivAt (fun y : ℝ => (max 0 y)^2) (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with neg | rfl | pos
  · rw [max_eq_left neg.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds neg] with y hy
    simp [max_eq_left (le_of_lt hy)]
  · rw [hasDerivAt_iff_tendsto_slope, max_self, mul_zero]
    have cont : Continuous (fun y : ℝ => max 0 y) := continuous_const.sup continuous_id
    have tend : Tendsto (fun y : ℝ => max 0 y) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (cont.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
    refine tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y _
    rw [slope_def_field]
    rcases le_or_gt y 0 with hn | hp
    · simp [max_eq_left hn]
    · simp [max_eq_right hp.le, sq, hp.ne']
  · rw [max_eq_right pos.le]
    have sqderiv : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
      simpa [sq, two_mul] using (hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)
    apply sqderiv.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds pos] with y hy
    simp [max_eq_right (le_of_lt hy)]

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T s t : ℝ}
    (cut : LogCut (2^n) T Z u f)
include cut

theorem octave_active_cont (R : ℝ) : ContinuousOn (octaveActive (2^n) u R) (Icc 0 T) :=
  continuousOn_const.sup ((critical_band_cont cut R (2*R)).sub continuousOn_const)

theorem octave_active_deriv (ht : t ∈ Ioo (0:ℝ) T) (R : ℝ) :
    HasDerivAt (fun x => octaveActive (2^n) u R x ^ 2)
      (4 * (octaveActive (2^n) u R t * octaveFlow (2^n) u R t -
        octaveActive (2^n) u R t * octaveDiss (2^n) u R t)) t := by
  have h := (octave_deriv cut ht R).sub_const octaveFloor
  convert (active_sq_deriv _).comp t h using 1
  · rfl
  · unfold octaveActive
    ring

/-- All signed input during activation is accounted for by viscous loss
and the change in the squared excess above the floor. -/
theorem octave_active_balance (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (R : ℝ) :
    octaveActive (2^n) u R s ^ 2 - octaveActive (2^n) u R t ^ 2 + 4*octaveWork (2^n) u R s t =
    4 * (∫ x in s..t, octaveActive (2^n) u R x * octaveDiss (2^n) u R x) := by
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have a := (octave_active_cont cut R).mono sub
  have i := (a.fun_mul ((octave_flow_cont cut R).mono sub)).intervalIntegrable_of_Icc
    (μ := volume) st
  have j := (a.fun_mul ((octave_diss_cont cut R).mono sub)).intervalIntegrable_of_Icc
    (μ := volume) st
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le st (a.fun_pow 2)
    (fun _ hx => octave_active_deriv cut ⟨hs.trans_lt hx.1, hx.2.trans_le ht⟩ R)
    ((i.sub j).const_mul 4)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i j] at eq
  unfold octaveWork
  linarith only [eq]

/-- Every active excess is charged to signed input and the endpoint
correction, with a factor from the lower frequency of the octave. -/
theorem octave_exposure (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) {R : ℝ} (hr : 0 < R) :
    (∫ x in s..t, octaveActive (2^n) u R x * criticalBand (2^n) R (2*R) u x) ≤
      octaveCost (2^n) u R s t := by
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have a := (octave_active_cont cut R).mono sub
  have i := (a.fun_mul ((critical_band_cont cut R (2*R)).mono sub)).intervalIntegrable_of_Icc
    (μ := volume) st
  have j := (a.fun_mul ((octave_diss_cont cut R).mono sub)).intervalIntegrable_of_Icc
    (μ := volume) st
  have bound := intervalIntegral.integral_mono_on st (i.const_mul (R^2)) j (by
    intro x _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (octave_diss_lower _ _ _ hr) (le_max_left _ _))
  rw [intervalIntegral.integral_const_mul] at bound
  rw [octaveCost, octave_active_balance cut hs st ht R, le_div_iff₀ (by positivity)]
  linarith only [bound]

end PeriodicFlow
