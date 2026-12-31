import PeriodicFlow.BurstJoint
import PeriodicFlow.OctaveTangent
import PeriodicFlow.OctaveWork

/-! Upper bounds for the joint integral on any window. We integrate an
affine majorant and only then optimize its slope. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def octaveExposure (N : ℝ) (u : ℝ → Spectrum) (L H r : ℝ) :=
  ∑ j ∈ octaveGrid L H,
    octaveActive N u (2^j*L) r * criticalBand N (2^j*L) (2*(2^j*L)) u r

private theorem active_product_nonneg (N : ℝ) (u : ℝ → Spectrum) (R r : ℝ) :
    0 ≤ octaveActive N u R r * criticalBand N R (2*R) u r :=
  mul_nonneg (le_max_left _ _) (Finset.sum_nonneg fun _ _ => by
    split
    · exact mul_nonneg (frequency_nonneg _) (sq_nonneg _)
    · exact le_rfl)

theorem octave_peak_product {L H : ℝ} (hl : 0 < L) (N : ℝ) (u : ℝ → Spectrum) (r : ℝ) :
    let b := octavePeak N u L H r
    0 ≤ octaveExposure N u L H r ∧ b*(b-octaveFloor) ≤ octaveExposure N u L H r := by
  have pos (j : ℕ) (_ : j ∈ octaveGrid L H) := active_product_nonneg N u (2^j*L) r
  have nn : 0 ≤ octaveExposure N u L H r := Finset.sum_nonneg pos
  refine ⟨nn,?_⟩
  rcases octave_peak_attained (H := H) hl N u r with base|⟨j,hj,atPeak⟩
  · rw [base,sub_self,mul_zero]
    exact nn
  rw [atPeak,mul_comm]
  have term := Finset.single_le_sum pos hj
  apply le_trans _ term
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun _ _ => by
    split
    · exact mul_nonneg (frequency_nonneg _) (sq_nonneg _)
    · exact le_rfl)

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T A s t L H : ℝ}

theorem octave_joint_upper (rule : OctaveJointRule) (tangent : OctaveTangentRule)
    (cut : LogCut (2^n) T Z u f) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (hl : 0 < L) (ha : 0 ≤ A) :
    let S := 16384000000 * ∑ j ∈ octaveGrid L H, octaveCost (2^n) u (2^j*L) s t
    let J := jointExcess (2^n) u (octavePeak (2^n) u L H) A s t
    J * (t-s+S) ≤ 2000000*A^3*(t-s)*S ∧ J ≤ 2000000*A^3*S := by
  let W := octaveExposure (2^n) u L H
  let B := octavePeak (2^n) u L H
  let p := residenceViscosity (2^n) u
  let k := 2000000*A^3
  let S := 16384000000 * ∑ j ∈ octaveGrid L H, octaveCost (2^n) u (2^j*L) s t
  let F (r : ℝ) := max 0 (min ((8192000000*B r^2 - 1)*p r) (k-p r))
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc hs ht
  have c (j : ℕ) := ((octave_active_cont cut (2^j*L)).mul
    (critical_band_cont cut (2^j*L) (2*(2^j*L)))).mono sub
  have cw : ContinuousOn W (Icc s t) := continuousOn_finsetSum _ fun j _ => c j
  have iw := cw.intervalIntegrable_of_Icc (μ := volume) st
  have w (r : ℝ) := octave_peak_product (H := H) hl (2^n) u r
  have pay : 16384000000 * (∫ r in s..t, W r) ≤ S := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    unfold W octaveExposure
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_le_sum fun j _ => octave_exposure cut hs st ht (by positivity)
    · exact fun j _ => (c j).intervalIntegrable_of_Icc st
  have ns : 0 ≤ S := le_trans (mul_nonneg (by norm_num)
    (intervalIntegral.integral_nonneg st (fun r _ => (w r).1))) pay
  have hk : 0 ≤ k := by unfold k; positivity
  have pc := (twice_visc_cont cut).mono sub
  have bc : ContinuousOn B (Icc s t) := (octave_peak_spec cut hl hs ht).1.1
  have fc : ContinuousOn F (Icc s t) := continuousOn_const.sup
    ((((continuousOn_const.mul (bc.pow 2)).sub continuousOn_const).mul pc).inf
      (continuousOn_const.sub pc))
  have test (a : ℝ) : (∫ r in s..t, F r) ≤ k*((1-a)^2*(t-s)+a^2*S) := by
    have major (r : ℝ) (_ : r ∈ Icc s t) :
        F r ≤ k*((1-a)^2+a^2*(16384000000*W r)) :=
      tangent _ _ _ a (mul_nonneg (by norm_num) (w r).1) hk
        (rule (B r) octaveFloor (p r) k (W r) (rise_viscosity_nonneg _ _ _) hk
          (w r).1 octave_floor_sq (w r).2)
    have ci : IntervalIntegrable (fun _ => (1-a)^2) volume s t := intervalIntegrable_const
    have ii := (iw.const_mul 16384000000).const_mul (a^2)
    have b := intervalIntegral.integral_mono_on st (fc.intervalIntegrable_of_Icc st)
      ((ci.add ii).const_mul k) major
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ci ii,
      intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at b
    rw [mul_comm (t-s)] at b
    exact b.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left pay (sq_nonneg a))) hk)
  refine ⟨octave_optimized ns (sub_nonneg.mpr st) test,?_⟩
  have simple := test 1
  simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul, one_pow, one_mul,
    zero_add] at simple
  exact simple

end PeriodicFlow
