import FullOrbit.LambdaSmall
import FullOrbit.ReflectMoment

/-! On short prefixes the response inherits the kernel estimate
because its ratio to the kernel is increasing. -/

noncomputable section
namespace FullOrbit.Reflect
open Real Set MeasureTheory

variable {L d s : ℝ} {X Y : Arc L}

private lemma ratio (X Y : Arc L) (hd : d ∈ Ioc 0 L) (hp : d < 2*π) (hs : s ∈ Icc 0 d) :
    ker d * response X Y s ≤ response X Y d * ker s := by
  rcases hs.1.eq_or_lt with he|ha
  · simp [← he,response,ker]
  have c := (cD X Y).mono (Icc_subset_Icc_right hd.2)
  obtain ⟨ia,ea⟩ := weighted_moment hp hs c
  obtain ⟨ib,eb⟩ := weighted_moment hp (right_mem_Icc.mpr hd.1.le) c
  have cmp (z : ℝ) (hz : z ∈ Icc 0 π) :
      ker d * weighted (D X Y) s z ≤ weighted (D X Y) d z * ker s := by
    have le (u : ℝ) (hu : 0 ≤ u) :
        ker d * (K (s-u)*D X Y u) ≤ K (d-u)*D X Y u*ker s := by
      rcases le_total u d with h|h
      · have val := mul_le_mul_of_nonneg_right (ordinary_order hp (show s ∈ Ioc 0 d from
          ⟨ha,hs.2⟩) hu) (Dpos X Y u ⟨hu,h.trans hd.2⟩).le
        linarith only [val]
      simp [k_zero (sub_nonpos.mpr (hs.2.trans h)),k_zero (sub_nonpos.mpr h)]
    unfold weighted
    rw [mul_add,add_mul,show s-π+z = s-(π-z) by ring,show d-π+z = d-(π-z) by ring,
      ← sub_add_eq_sub_sub,← sub_add_eq_sub_sub]
    exact add_le_add (le _ (sub_nonneg.mpr hz.2)) (le _ (add_nonneg pi_pos.le hz.1))
  have hh := intervalIntegral.integral_mono_on pi_pos.le (ia.const_mul _) (ib.mul_const _) cmp
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,ea,eb] at hh
  exact hh

theorem small (h : L < 2*π) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hd : d ∈ Ioc 0 L) (hs : d ≤ 7/5) :
    feedback X Y 0 d d (response X Y) < response X Y d := by
  have cmp := feedback_order hm le_rfl hd.1.le hd.2 d
    ((response_cont X Y).const_mul (ker d))
    ((Lambda.cker.continuousOn (s := Icc (0:ℝ) L)).const_mul (response X Y d))
    (fun s hu => ratio X Y hd (hd.2.trans_lt h) hu)
  rw [feedback_scale,feedback_scale] at cmp
  apply lt_of_mul_lt_mul_left _ (ker_nn d)
  exact cmp.trans_lt ((mul_lt_mul_of_pos_left (Lambda.short_strict h hm hd hs)
    (response_pos X Y h hd)).trans_eq (mul_comm _ _))

end FullOrbit.Reflect
