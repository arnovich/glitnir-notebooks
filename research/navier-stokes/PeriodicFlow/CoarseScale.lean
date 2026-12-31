import PeriodicFlow.CoarseBounds

/-! The scale, normalized exact cost ceiling and normalized factorial slope.
The leading constant is determined by the square of the large series. -/
noncomputable section
namespace PeriodicFlow
open Real Filter Topology

theorem coarse_scale_pos {a : ℝ} (ha : 0 < a) : 0 < coarseScale a := by
  unfold coarseScale
  positivity

theorem coarse_scale_limit : Tendsto coarseScale atTop atTop := by
  have inv : Tendsto (fun a => (coarseScale a)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).mul
        tendsto_exp_neg_atTop_nhds_zero).const_mul 48
      norm_num only [mul_zero,zero_mul] at h
      refine h.congr' (Eventually.of_forall fun a => ?_)
      dsimp only [coarseScale]
      rw [two_mul,exp_add,exp_neg, inv_div]
      ring
    filter_upwards [eventually_gt_atTop 0] with a ha
    exact inv_pos.mpr (coarse_scale_pos ha)
  simpa only [Function.comp_def, inv_inv] using tendsto_inv_nhdsGT_zero.comp inv

theorem coarse_scale_eq {a : ℝ} (ha : 0 < a) :
    2*a*coarseScale a = (exp a / a^2)^2 / 24 := by
  unfold coarseScale
  rw [two_mul a, exp_add]
  field_simp
  ring

/-- The ceiling is asymptotic to the cost contributed by the largest term. -/
theorem coarse_ceiling_limit : Tendsto
    (fun a => orderCeiling a (1/a^2) / (2*a*coarseScale a)) atTop (𝓝 1) := by
  have h := tendsto_exp_neg_atTop_nhds_zero
  have v := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).add h
  have u := h.const_sub 1
  have k := (((v.pow 2).const_mul 6).add ((v.mul u).const_mul 4)).add (u.pow 2)
  norm_num at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  rw [coarse_scale_eq ha, orderCeiling, abs_of_pos ha, abs_of_pos (by positivity), orderCost,
    exp_neg]
  field_simp
  ring

/-- The coefficient of r in the lower bound on log(r!/a^r), at r ≥ scale. -/
def coarseSlope (a : ℝ) : ℝ := (log (coarseScale a) - log a - 1) / (2*a)

theorem coarse_slope_limit : Tendsto coarseSlope atTop (𝓝 1) := by
  have hl : Tendsto (fun a : ℝ => log a / a) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hi : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have k := ((hl.const_mul 3).add (hi.const_mul ((log 48+1)/2))).const_sub 1
  norm_num only [mul_zero,add_zero,sub_zero] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with a ha
  dsimp only [coarseSlope,coarseScale]
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow,log_exp]
  norm_num only [Nat.cast_ofNat]
  field_simp
  ring

/-- An elementary logarithmic bound excludes the region r < 4a. -/
theorem coarse_small_limit :
    ∀ᶠ a : ℝ in atTop, 3*a + 5*a * log (5*a) < a^2/16 := by
  have hl : Tendsto (fun a : ℝ => log a / a) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hi : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have k := (hl.const_mul 5).add (hi.const_mul (3+5*log 5))
  norm_num only [mul_zero,add_zero] at k
  filter_upwards [eventually_gt_atTop 0, k.eventually_lt_const
    (show (0:ℝ) < 1/16 by norm_num)] with a ha h
  rw [log_mul (by norm_num) ha.ne']
  field_simp at h
  linarith only [mul_lt_mul_of_pos_right h ha]

/-- Lower cost factor at the comparison level, including the series tail. -/
def coarseFloor (a : ℝ) : ℝ := (1-2*exp (-a))^2*(1-1/a)^4

theorem coarse_floor_limit : Tendsto coarseFloor atTop (𝓝 1) := by
  have hi : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have k := (((tendsto_exp_neg_atTop_nhds_zero.const_mul 2).const_sub 1).pow 2).mul
    ((hi.const_sub 1).pow 4)
  unfold coarseFloor
  simpa [one_div] using k

end PeriodicFlow
