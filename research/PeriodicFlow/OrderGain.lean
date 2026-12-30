import PeriodicFlow.OrderRatio
import PeriodicFlow.FullRadius

/-! Compare both minimum orders at the same nonzero discrepancy and
quantify the increase in admissible radii. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

theorem radius_log_gain : Tendsto
    (fun a => log (fullRadius a / coarseRadius a) / (exp (2*a)/(24*a^4)))
    atTop (𝓝 1) := by
  have t := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).mul
    tendsto_exp_neg_atTop_nhds_zero).const_mul 6
  norm_num only [zero_mul,mul_zero] at t
  have h := coarse_ceiling_limit.sub t
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  have step : log (fullRadius a / coarseRadius a) = orderCeiling a (1/a^2)-a^2/4 := by
    rw [fullRadius,coarseRadius,div_div_div_cancel_right₀ (by norm_num),
      log_div (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp]
    ring
  simp only [step,coarseScale,two_mul,exp_add,exp_neg]
  field_simp
  ring

theorem radius_gain_limit : Tendsto (fun a => fullRadius a / coarseRadius a) atTop atTop := by
  have hs : Tendsto (fun a : ℝ => exp (2*a)/(24*a^4)) atTop atTop := by
    have u : Tendsto (fun a : ℝ => 2*a) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    refine (u.atTop_mul_atTop₀ coarse_scale_limit).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with a ha
    unfold coarseScale
    field_simp
    norm_num
  have lt := radius_log_gain.pos_mul_atTop zero_lt_one hs
  refine (tendsto_exp_atTop.comp lt).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  simp only [Function.comp_apply,div_mul_cancel₀ _ (show exp (2*a)/(24*a^4) ≠ 0 by positivity)]
  exact exp_log (by unfold fullRadius coarseRadius; positivity)

theorem order_ratio_uniform (x : ℝ → ℝ)
    (hx : ∀ᶠ a : ℝ in atTop, 0 ≤ x a ∧ x a ≤ coarseRadius a) :
    Tendsto (fun a => (minimumOrder (CoarseAt a (x a)) : ℝ) /
      minimumOrder (FullAt a (x a)) / orderGain a) atTop (𝓝 1) := by
  apply ratio_from_laws (r := fun a => minimumOrder (CoarseAt a (x a)))
    (s := fun a => minimumOrder (FullAt a (x a))) (coarse_uniform_law x hx)
  apply full_uniform_law
  filter_upwards [hx,radius_gain_limit.eventually (eventually_ge_atTop 1)] with a h le
  have pos : 0 < coarseRadius a := by unfold coarseRadius; positivity
  exact ⟨h.1,h.2.trans ((one_le_div pos).mp le)⟩

theorem common_radius_ratio : Tendsto (fun a =>
    (minimumOrder (CoarseAt a (coarseRadius a)) : ℝ) / minimumOrder (FullAt a (coarseRadius a)) /
    orderGain a) atTop (𝓝 1) :=
  order_ratio_uniform coarseRadius (Eventually.of_forall fun _ =>
    ⟨by unfold coarseRadius; positivity,le_rfl⟩)

theorem common_radius_diverges : Tendsto (fun a =>
    (minimumOrder (CoarseAt a (coarseRadius a)) : ℝ) / minimumOrder (FullAt a (coarseRadius a)))
    atTop atTop :=
  ratio_diverges (r := fun a => minimumOrder (CoarseAt a (coarseRadius a)))
    (s := fun a => minimumOrder (FullAt a (coarseRadius a))) common_radius_ratio

end PeriodicFlow
