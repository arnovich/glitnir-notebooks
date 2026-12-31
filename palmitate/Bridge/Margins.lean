module

public import Bridge.Curve

/-! Margins at a possible first contact with either of the two precursor
bounds. The only variables in these checks are concentrations. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover

def smallBase (w : ℝ) := 102.6 + 0.19*w + 300 * factor w

theorem factor_pos {w : ℝ} (hw : 0 ≤ w) : 0 < factor w := by
  unfold factor
  positivity

theorem factorRate_pos {w : ℝ} (hw : 0 ≤ w) : 0 < factorRate w := by
  unfold factorRate
  positivity

theorem slope_bounds {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 890) :
    0 ≤ slopeAt w ∧ slopeAt w ≤ 0.19 := by
  constructor
  · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hu)) (by positivity)
  · linarith only [factor_split w hw, factor_pos hw]

set_option maxHeartbeats 1500000 in
theorem small_PA_margins {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 890) :
    (1 + slopeAt w) * smallBase w <
      (curve w - 20 * slopeAt w) * (1-factor w) ∧
    (1.4 + (1.4-0.47)*slopeAt w) * smallBase w <
      (curve w - 20 * slopeAt w) * (1.4*(1-factor w)-(0.19-1.47*factor w)) := by
  rw [curve, max_eq_right (by linarith only [hu] : w-890 ≤ 0)]
  refine over_interval (fun x =>
    (1 + slopeAt x) * smallBase x <
      (baseCurve x + 0^2 - 20 * slopeAt x) * (1-factor x) ∧
    (1.4 + (1.4-0.47)*slopeAt x) * smallBase x <
      (baseCurve x + 0^2 - 20 * slopeAt x) * (1.4*(1-factor x)-(0.19-1.47*factor x)))
    (by norm_num [slopeAt, factor, smallBase, baseCurve]) ?_ hw hu
  intro y hy
  unfold smallBase baseCurve factor slopeAt
  constructor <;> apply sub_pos.mp <;> field_simp <;> ring_nf <;> positivity

theorem high_PA_margin {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 890) :
    0 < curveRate w ∧ slopeAt w * (maxFeedback w * 0.45001) <
      curveRate w * (1.5999-growth*w) := by
  rw [curveRate, max_eq_right (by linarith only [hu] : w-890 ≤ 0)]
  have he : 0.53 * 890 / (2560+w) * (maxFeedback w * 0.45001) <
      (0.52-0.186*(w/890)) * (1.5999-growth*w) := by
    refine over_interval (fun x =>
      0.53 * 890 / (2560+x) * (maxFeedback x * 0.45001) <
        (0.52-0.186*(x/890)) * (1.5999-growth*x))
      (by norm_num [maxFeedback, growth]) ?_ hw hu
    intro y hy
    unfold maxFeedback growth
    apply sub_pos.mp
    field_simp
    ring_nf
    positivity
  have hn : 0 ≤ 1 - w/890 := by linarith only [hu]
  have hp : 0 < 1.5999-growth*w := by unfold growth; linarith only [hw,hu]
  have hpos : 0 < 0.52-0.186*(w/890) := by linarith only [hu]
  refine ⟨by linarith only [mul_nonneg hn hpos.le], ?_⟩
  have id : slopeAt w = (1-w/890) * (0.53*890/(2560+w)) := by unfold slopeAt; ring
  rw [id]
  linarith only [mul_le_mul_of_nonneg_left he.le hn, hp]

theorem supply_early {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 1000) :
    (0.19 + factorRate w * 655) * (growth * w) < factor w * 1.39 := by
  refine over_interval (fun x => (0.19 + factorRate x * 655) * (growth * x) <
    factor x * 1.39) (by norm_num [factorRate, factor, growth]) ?_ hw hu
  intro y hy
  unfold factorRate factor growth
  apply sub_pos.mp
  field_simp
  ring_nf
  positivity

theorem supply_late {w r : ℝ} (hw : 1000 ≤ w) (hu : w ≤ 1343)
    (hr : factor w * r ≤ 255 - 0.19*w) :
    (0.19 + factorRate w * r) * (growth * w) <
      factor w * (1.39-0.00046*(w-1000)) := by
  have h0 : 0 ≤ w := by linarith only [hw]
  have he : r ≤ (255-0.19*w)/factor w := (le_div_iff₀' (factor_pos h0)).mpr hr
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left he (factorRate_pos h0).le) 0.19)
    (mul_nonneg (show 0 ≤ growth by norm_num [growth]) h0))
  refine over_interval (fun x =>
    (0.19 + factorRate x * ((255-0.19*x)/factor x)) * (growth * x) <
    factor x * (1.39-0.00046*(x-1000))) (by norm_num [factorRate, factor, growth]) ?_ hw hu
  intro y hy
  unfold factorRate factor growth
  apply sub_pos.mp
  field_simp
  ring_nf
  positivity

end Bridge
