import PeriodicFlow.CoarseLaw
import PeriodicFlow.FullLaw

/-! Asymptotic gain measured in minimum order. Each comparison minimizes
over all finite subdivisions of a single global path. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

def orderGain (a : ℝ) : ℝ := exp (2*a)*log a / (12*a^7)

theorem order_gain_pos {a : ℝ} (ha : 1 < a) : 0 < orderGain a := by
  have pos := zero_lt_one.trans ha
  have hl := log_pos ha
  unfold orderGain
  positivity

theorem order_gain_limit : Tendsto orderGain atTop atTop := by
  have t := ((((tendsto_pow_mul_exp_neg_atTop_nhds_zero 7).mul
    tendsto_exp_neg_atTop_nhds_zero).const_mul 12).mul tendsto_log_atTop.inv_tendsto_atTop)
  norm_num only [zero_mul,mul_zero] at t
  have ht : Tendsto (fun a => (orderGain a)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨t.congr' ?_,?_⟩
    · filter_upwards [eventually_gt_atTop 1] with a ha
      have hl := log_pos ha
      have pa := zero_lt_one.trans ha
      simp only [orderGain,two_mul,exp_add,exp_neg,Pi.inv_apply,inv_div]
      field_simp
    filter_upwards [eventually_gt_atTop 1] with a ha
    exact inv_pos.mpr (order_gain_pos ha)
  simpa only [Function.comp_def,inv_inv] using tendsto_inv_nhdsGT_zero.comp ht

theorem ratio_from_laws {r s : ℝ → ℕ}
    (hr : Tendsto (fun a => (r a:ℝ) / coarseScale a) atTop (𝓝 1))
    (hs : Tendsto (fun a => (s a:ℝ) / fullScale a) atTop (𝓝 1)) :
    Tendsto (fun a => (r a:ℝ) / s a / orderGain a) atTop (𝓝 1) := by
  have t := hr.div hs one_ne_zero
  rw [div_one] at t
  refine t.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with a ha
  have hl := log_pos ha
  have pa := zero_lt_one.trans ha
  have e : coarseScale a / fullScale a = orderGain a := by
    unfold coarseScale fullScale orderGain
    field_simp
    ring
  simp only [Pi.div_apply]
  rw [div_div_div_comm, e]

theorem ratio_diverges {r s : ℝ → ℕ}
    (h : Tendsto (fun a => (r a:ℝ) / s a / orderGain a) atTop (𝓝 1)) :
    Tendsto (fun a => (r a:ℝ) / s a) atTop atTop := by
  refine (h.pos_mul_atTop zero_lt_one order_gain_limit).congr' ?_
  filter_upwards [eventually_gt_atTop 1] with a ha
  exact div_mul_cancel₀ _ (order_gain_pos ha).ne'

theorem order_ratio_law : Tendsto
    (fun a => (minimumOrder (CoarsePass a) : ℝ) / minimumOrder (FullPass a) / orderGain a)
    atTop (𝓝 1) :=
  ratio_from_laws (r := fun a => minimumOrder (CoarsePass a))
    (s := fun a => minimumOrder (FullPass a)) coarse_law full_law

theorem order_ratio_limit : Tendsto
    (fun a => (minimumOrder (CoarsePass a) : ℝ) / minimumOrder (FullPass a))
    atTop atTop :=
  ratio_diverges (r := fun a => minimumOrder (CoarsePass a))
    (s := fun a => minimumOrder (FullPass a)) order_ratio_law

end PeriodicFlow
