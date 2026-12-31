import FullOrbit.LambdaBridge

/-! Endpoint estimates for the final row. Scale by the exact deficit,
even though the filter parameter uses the rational upper bound. -/

noncomputable section
namespace FullOrbit.Table
open Set Real FilterGoals
open Lambda hiding upper lower

variable {d u l : ℝ}

lemma late_gap (hd : 5250/1000 ≤ d) : gap d ≤ 1034/1000 := by
  unfold gap; linarith

lemma late_sin (d : ℝ) : sin d = -sin (deficit d) := by
  simp [deficit,Real.sin_sub]

lemma late_ker (d : ℝ) : ker d = ker (deficit d) := by
  simp [ker,deficit,Real.cos_sub]

lemma late_wave (hd : 5250/1000 ≤ d) (ht : d < 2*π) :
    deficit d ≤ wave (gap d/2) d := by
  have h := deficit_le d
  have hp := deficit_pos ht
  have hg := late_gap hd
  have hv := ker_lower hp.le (show deficit d ≤ 7/5 by linarith)
  have he := mul_le_mul_of_nonneg_left hv (show 0 ≤ deficit d/2 by positivity)
  have hf := mul_le_mul_of_nonneg_right h (ker_nn (deficit d))
  rw [wave,late_sin,late_ker]
  linarith only [he,hf,sin_ge_sub_cube hp.le,pow_pos hp 3]

private lemma loss_le (x : ℝ) : loss (x/2) ≤ 1 - x/2 + x^2/8 := by
  have eq := sq_sqrt (show 0 ≤ 1+(x/2)^2 by positivity)
  unfold loss
  nlinarith [sqrt_nonneg (1+(x/2)^2),sq_nonneg (x^2)]

private lemma growth (hd : 5250/1000 ≤ d) (ht : d < 2*π) :
    (2+deficit d/2)*loss (gap d/2) ≤ 2-32*gap d/100 := by
  have hg := gap_pos ht
  have hp := deficit_pos ht
  have h₁ := mul_le_mul_of_nonneg_right
    (show 2+deficit d/2 ≤ 2+gap d/2 by linarith [deficit_le d]) (loss_nn (gap d/2))
  have h₂ := mul_le_mul_of_nonneg_left (loss_le (gap d)) (show 0 ≤ 2+gap d/2 by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le (late_gap hd) 2) hg.le
  linarith only [h₁,h₂,h₃,hg]

lemma coef_pos (hd : 5250/1000 ≤ d) (ht : d < 2*π) : 0 < lastCoef d := by
  unfold lastCoef
  linarith only [pow_le_pow_left₀ (gap_pos ht).le (late_gap hd) 3,late_gap hd]

lemma late_margin (hd : 5250/1000 ≤ d) (ht : d < 2*π) :
    deficit d*lastCoef d ≤ margin (gap d/2) (basic d) d := by
  have hp := deficit_pos ht
  have hg := gap_pos ht
  have ha : 0 ≤ area d := lag_nn (by linarith)
  have hb : 2*π-gap d^3/6 ≤ area d := by
    unfold area
    rw [late_sin]
    linarith only [sin_ge_sub_cube hp.le,pow_le_pow_left₀ hp.le (deficit_le d) 3,
      show deficit d = 2*π-d from rfl]
  have hk : ker d ≤ deficit d*gap d/2 := by
    rw [late_ker]
    linarith only [ker_upper (deficit d),mul_le_mul_of_nonneg_left (deficit_le d) hp.le]
  unfold margin lastCoef basic
  linarith only [mul_le_mul_of_nonneg_left hb hp.le,
    mul_le_mul_of_nonneg_right (deficit_le d) ha,hk,
    mul_le_mul_of_nonneg_right (growth hd ht) hp.le,
    mul_le_mul_of_nonneg_right pi_gt_d2.le hp.le]

lemma active_lag (hu : 0 < u) (hl : 0 < l) (ht : l < 2*π) (he : 0 < wave u l) :
    1-l^2/8 < u*(l/2) := by
  have hp := Chord.h_pos hl ht
  unfold Chord.h at hp
  rw [wave,ker_sq,show sin l = 2*sin (l/2)*cos (l/2) by
    rw [← sin_two_mul,show 2*(l/2)=l by ring]] at he
  have hh : cos (l/2) < u*sin (l/2) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [he]
  have h := ker_upper (l/2)
  unfold ker at h
  linarith only [h,hh,mul_le_mul_of_nonneg_left (Real.sin_le (half_pos hl).le) hu.le]

lemma active_middle (hu : 0 < u) (hv : u ≤ 23/10) (hl : 0 < l)
    (ht : l < 2*π) (he : 0 < wave u l) : 700/1000 ≤ l := by
  by_contra! h
  linarith only [active_lag hu hl ht he, mul_le_mul hv (show l ≤ 7/10 by linarith)
    hl.le (by norm_num),pow_le_pow_left₀ hl.le h.le 2]

lemma active_late (hd : 5250/1000 ≤ d) (ht : d < 2*π) (hl : 0 < l)
    (hh : l ≤ d) (he : 0 < wave (gap d/2) l) : 1800/1000 ≤ l := by
  by_contra! h
  have hg := gap_pos ht
  linarith only [active_lag (show 0 < gap d/2 by positivity) hl (hh.trans_lt ht) he,
    mul_le_mul (late_gap hd) h.le hl.le (by norm_num),pow_le_pow_left₀ hl.le h.le 2]

end FullOrbit.Table
