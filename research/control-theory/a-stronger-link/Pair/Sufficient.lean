import Pair.Single

/-! # The additional fluence of the one-drive pulse

The apparent singularity of the pump at the right tail can be eliminated.
The extra squared coupling above the Stokes drive is bounded by the
logistic progress times a constant. -/
namespace Chain
open Set MeasureTheory
noncomputable section

variable {g K S T ε : ℝ}

theorem ramp_integral (S T : ℝ) : (∫ t in -T..T, ramp S t) = T := by
  have H := intervalIntegral.integral_comp_neg (a := -T) (b := T) (ramp S)
  simp only [neg_neg,ramp_neg] at H
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((ramp_cont S).intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul] at H
  linarith only [H]

namespace Shape
variable (h : Shape g K S)

theorem slope_id (hg : 0 < g) (hs : 0 < S) :
    4*h.q^2*critical_slope g K S = S*(1-h.q^2) := by
  unfold critical_slope
  field_simp
  linear_combination -(S+2*g) * h.decay + 2*K*h.q * h.link

private theorem additional_identity (t : ℝ) :
    (2*h.q*h.source t)^2*((h.pumpPulse t)^2-(stokesPulse S t)^2) =
      S^2*(bell S t)^2*(1-h.q^2)^2 := by
  have hq := h.qpos
  have ht := h.source_pos t
  unfold pumpPulse stokesPulse
  rw [mul_sub,div_pow,mul_div_cancel₀ _ (by positivity),mul_pow (2*h.q),h.source_sq]
  ring

theorem extra_power (hg : 0 < g) (hs : 0 < S) (t : ℝ) :
    (h.pumpPulse t)^2 ≤ (stokesPulse S t)^2 + S*critical_slope g K S*ramp S t := by
  have hq := h.qpos
  have ht := h.source_pos t
  have hv := (ramp_lt_one S t).le
  have hu := ramp_pos S t
  rw [add_comm,← sub_le_iff_le_add]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0 < 2*h.q*h.source t by positivity))
  rw [h.additional_identity,mul_pow (2*h.q),h.source_sq,bell_sq]
  have he : (2*h.q)^2*((1-ramp S t)*(1-h.q^2*ramp S t))*
      (S*critical_slope g K S*ramp S t) =
      S^2*ramp S t*(1-ramp S t)*(1-h.q^2)*(1-h.q^2*ramp S t) := by
    linear_combination S*ramp S t*(1-ramp S t)*(1-h.q^2*ramp S t) * h.slope_id hg hs
  rw [he]
  have hc := sub_nonneg.mpr h.qsmall
  have hd := sub_nonneg.mpr hv
  linear_combination S^2*ramp S t*(1-ramp S t)^2*h.q^2 * hc

theorem extra_fluence (hg : 0 < g) (hs : 0 < S) (ht : 0 ≤ T) :
    fluence h.pumpPulse (-T) T ≤ S+S*critical_slope g K S*T := by
  have hc : Continuous (fun t => S*critical_slope g K S*ramp S t) :=
    continuous_const.mul (ramp_cont S)
  have ih := ((stokes_cont S).pow 2).intervalIntegrable (μ := volume) (-T) T
  have ik := hc.intervalIntegrable (μ := volume) (-T) T
  have hi := intervalIntegral.integral_mono_on (neg_le_self ht)
    ((h.pump_cont.pow 2).intervalIntegrable (μ := volume) _ _) (ih.add ik)
    (fun t _ => h.extra_power hg hs t)
  rw [intervalIntegral.integral_add ih ik,intervalIntegral.integral_const_mul,
    ramp_integral] at hi
  exact hi.trans (add_le_add_left (fits hs _ _) _)

end Shape

/-- A logarithmic pump budget suffices for population error ε. -/
theorem sufficient_budget (hg : 0 < g) (hk : 0 < K) (hs : 0 < S)
    (cap : S^2 ≤ 4*(g^2+K^2)) (hε : 0 < ε) :
    ∃ z ∈ joint g K (S+critical_slope g K S*Real.log (1+12/ε)) S, limit g K S-z ≤ ε := by
  obtain ⟨h⟩ := shape_exists hg hk hs cap
  let T := Real.log (1+12/ε)/S
  have ht : 0 ≤ T := div_nonneg
    (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) hs.le
  have he : S*T = Real.log (1+12/ε) := by unfold T; field_simp
  have hcost : fluence h.pumpPulse (-T) T ≤ S+critical_slope g K S*Real.log (1+12/ε) := by
    apply (h.extra_fluence hg hs ht).trans_eq
    rw [← he]
    ring
  have loss : 12*ramp S (-T) ≤ ε := by
    rw [ramp_neg,ramp,he,Real.exp_log (by positivity)]
    field_simp
    linarith only [sq_nonneg ε]
  obtain ⟨v, iv, hv⟩ := exists_motion (neg_le_self ht) g K h.pump_cont (Shape.stokes_cont S)
  refine ⟨(v.y T)^2,⟨-T,T,h.pumpPulse,Shape.stokesPulse S,v,neg_le_self ht,h.pump_cont,
    Shape.stokes_cont S,iv,hv,hcost,fits hs _ _,rfl⟩,?_⟩
  linarith only [h.finite_lower hg hk hs ht iv hv,loss]

end
end Chain
