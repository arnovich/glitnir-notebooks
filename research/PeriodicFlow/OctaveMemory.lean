import PeriodicFlow.OctaveWork

/-! Earlier signed input is discounted at the squared-excess decay rate.
The exact identity keeps the starting and final stocks and a nonnegative
remainder for the part of viscosity above that rate. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def octaveMemory (N : ℝ) (u : ℝ → Spectrum) (R v s t : ℝ) :=
  ((∫ x in v..s, Real.exp (4*R^2*(x-s)) * (octaveActive N u R x * octaveFlow N u R x)) +
    octaveWork N u R s t) / R^2

def octaveRemainder (N : ℝ) (u : ℝ → Spectrum) (R v s : ℝ) :=
  ∫ x in v..s, Real.exp (4*R^2*(x-s)) *
    (octaveActive N u R x * (octaveDiss N u R x - R^2*octaveActive N u R x))

theorem octave_remainder_nonneg (N : ℝ) (u : ℝ → Spectrum) {v s R : ℝ}
    (vs : v ≤ s) (hr : 0 < R) : 0 ≤ octaveRemainder N u R v s := by
  refine intervalIntegral.integral_nonneg vs fun x _ => mul_nonneg (Real.exp_pos _).le ?_
  by_cases quiet : criticalBand N R (2*R) u x ≤ octaveFloor
  · simp [octaveActive,max_eq_left (sub_nonpos.mpr quiet)]
  have live : octaveActive N u R x = criticalBand N R (2*R) u x - octaveFloor :=
    max_eq_right (sub_nonneg.mpr (le_of_not_ge quiet))
  have small : octaveActive N u R x ≤ criticalBand N R (2*R) u x :=
    live.trans_le (sub_le_self _ octave_floor_pos.le)
  exact mul_nonneg (le_max_left _ _) (sub_nonneg.mpr ((mul_le_mul_of_nonneg_left small
    (sq_nonneg R)).trans (octave_diss_lower N u x hr)))

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T v s t : ℝ}
    (cut : LogCut (2^n) T Z u f)
include cut

private theorem octave_memory_deriv {x : ℝ} (hx : x ∈ Ioo (0:ℝ) T) (s R : ℝ) :
    HasDerivAt (fun y => Real.exp (4*R^2*(y-s)) * octaveActive (2^n) u R y ^ 2)
      (4 * (Real.exp (4*R^2*(x-s)) * (octaveActive (2^n) u R x * octaveFlow (2^n) u R x) -
        Real.exp (4*R^2*(x-s)) * (octaveActive (2^n) u R x *
          (octaveDiss (2^n) u R x - R^2*octaveActive (2^n) u R x)))) x := by
  have e := (((hasDerivAt_id' x).sub_const s).const_mul (4*R^2)).exp
  convert e.fun_mul (octave_active_deriv cut hx R) using 1
  ring

/-- Discounted signed contributions before s and full contributions after s
give an exact representation of the cost on [s,t]. -/
theorem octave_memory_eq (hv : 0 ≤ v) (vs : v ≤ s) (st : s ≤ t) (ht : t ≤ T)
    {R : ℝ} (hr : 0 < R) :
    octaveCost (2^n) u R s t = octaveMemory (2^n) u R v s t +
      (Real.exp (4*R^2*(v-s)) * octaveActive (2^n) u R v ^ 2 -
       octaveActive (2^n) u R t ^ 2 - 4*octaveRemainder (2^n) u R v s)/(4*R^2) := by
  have sub : Icc v s ⊆ Icc (0:ℝ) T := Icc_subset_Icc hv (st.trans ht)
  have a := (octave_active_cont cut R).mono sub
  have e : ContinuousOn (fun x => Real.exp (4*R^2*(x-s))) (Icc v s) :=
    ((continuousOn_id.fun_sub continuousOn_const).const_mul (4*R^2)).rexp
  have i := (e.fun_mul (a.fun_mul ((octave_flow_cont cut R).mono sub))).intervalIntegrable_of_Icc
    (μ := volume) vs
  have d := ((octave_diss_cont cut R).mono sub).fun_sub (a.const_mul (R^2))
  have j := (e.fun_mul (a.fun_mul d)).intervalIntegrable_of_Icc (μ := volume) vs
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le vs (e.fun_mul (a.fun_pow 2))
    (fun _ hx => octave_memory_deriv cut ⟨hv.trans_lt hx.1, hx.2.trans_le (st.trans ht)⟩ s R)
    ((i.sub j).const_mul 4)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub i j, sub_self,
    mul_zero, Real.exp_zero, one_mul] at eq
  unfold octaveCost octaveMemory octaveRemainder
  field_simp
  simp only [mul_assoc] at eq ⊢
  linarith only [eq]

theorem octave_memory_sharp (hv : 0 ≤ v) (vs : v ≤ s) (st : s ≤ t) (ht : t ≤ T)
    {R : ℝ} (hr : 0 < R) :
    octaveCost (2^n) u R s t ≤ octaveMemory (2^n) u R v s t +
      (Real.exp (4*R^2*(v-s)) * octaveActive (2^n) u R v ^ 2 -
       octaveActive (2^n) u R t ^ 2)/(4*R^2) := by
  rw [octave_memory_eq cut hv vs st ht hr]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (sub_le_self _ (mul_nonneg (by norm_num) (octave_remainder_nonneg _ _ vs hr)))
    (by positivity)) _

/-- A quiet initial reading removes the need to pay for any prior stock. -/
theorem octave_memory_bound (hv : 0 ≤ v) (vs : v ≤ s) (st : s ≤ t) (ht : t ≤ T)
    {R : ℝ} (hr : 0 < R) (quiet : criticalBand (2^n) R (2*R) u v ≤ octaveFloor) :
    octaveCost (2^n) u R s t ≤ octaveMemory (2^n) u R v s t := by
  refine (octave_memory_sharp cut hv vs st ht hr).trans (add_le_of_nonpos_right ?_)
  have zero : octaveActive (2^n) u R v = 0 := max_eq_left (sub_nonpos.mpr quiet)
  rw [zero,zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (sq_nonneg _)) (by positivity)

end PeriodicFlow
