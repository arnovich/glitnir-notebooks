module

public import Bridge.Margins

/-! If the PA pool is small, the supply estimate already keeps the
trajectory below the curved barrier. If the pool is large, conversion
drives PL upwards fast enough for the barrier to increase. -/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover

variable {w q r u l : ℝ}

theorem small_PA (hw : 0 ≤ w) (hu : w ≤ 890) (hq : 95 ≤ q)
    (hl : l + 0.47*u ≤ q + 20) (hu₀ : 0 ≤ u) (hu₁ : 1.4*u ≤ q)
    (hc : (1-factor w)*q ≤ smallBase w + (0.19-1.47*factor w)*u) :
    q + slopeAt w*l < curve w := by
  obtain ⟨hb,hd⟩ := small_PA_margins hw hu
  obtain ⟨ha, he⟩ := slope_bounds hw hu
  have hK : 0 < smallBase w := by
    unfold smallBase
    have := factor_pos hw
    positivity
  have hH : 0 < curve w - 20 * slopeAt w := by
    linarith only [(curve_low hw hu).1, he]
  have h₀ := mul_le_mul_of_nonneg_right hb.le (sub_nonneg.mpr hu₁)
  have h₁ := mul_le_mul_of_nonneg_right hd.le hu₀
  have hstrict : 0 < ((curve w - 20*slopeAt w)*(1-factor w) -
      (1+slopeAt w)*smallBase w)*(q-1.4*u) +
      ((curve w - 20*slopeAt w)*(1.4*(1-factor w)-(0.19-1.47*factor w)) -
      (1.4+(1.4-0.47)*slopeAt w)*smallBase w)*u := by
    rcases hu₁.eq_or_lt with heq | hlt
    · have hpos : 0 < u := by linarith only [hq, heq]
      linarith only [h₀, mul_lt_mul_of_pos_right hd hpos]
    · linarith only [mul_lt_mul_of_pos_right hb (sub_pos.mpr hlt), h₁]
  apply lt_of_mul_lt_mul_left _ hK.le
  linarith only [hstrict, mul_le_mul_of_nonneg_left hc hH.le,
    mul_le_mul_of_nonneg_left hl (mul_nonneg hK.le ha)]

theorem mid_PA (hw : 890 ≤ w) (hu : w ≤ 892) (hu₀ : 0 ≤ u) (hu₁ : 1.4*u ≤ q)
    (hc : (1-factor w)*q ≤ smallBase w + (0.19-1.47*factor w)*u) :
    q < 347 := by
  have hpos : 0 ≤ w := by linarith only [hw]
  have he : 0.095 ≤ factor w ∧ factor w ≤ 0.0952 := by
    unfold factor
    rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    constructor <;> linarith only [hw,hu]
  have hq : 0 ≤ q := by linarith only [hu₀,hu₁]
  unfold smallBase at hc
  linarith only [hc, hu, he.2, hu₁, mul_le_mul_of_nonneg_right he.1 hu₀,
    mul_le_mul_of_nonneg_right he.2 hq]

variable {x : X} {i : Fin 4}

theorem waiting_cap (h : Feasible x) (hi : Active x i) :
    Ls x + 0.47 * Lu x ≤ levelQ x i + 20 := by
  have hs : waiting x ≤ levelQ x i := hi 0
  have hr : 0.3998 ≤ rho := by norm_num [rho, ratio]
  have hl := Lu_nonneg h.pos
  unfold waiting at hs
  linarith only [hs, h.branch_bounds.1, hl, mul_le_mul_of_nonneg_right hr hl]

theorem low_PA_contact (h : Feasible x) (hi : Active x i) (hp : (warm x).P ≤ 40)
    (hr : r ≤ Ls x - Lu x + 280)
    (hy : levelQ x i - 0.19 * transferred x - factor (stock x) * r ≤ 95) :
    (1-factor (stock x))*levelQ x i ≤ smallBase (stock x) +
      (0.19-1.47*factor (stock x))*Lu x := by
  have hl : r ≤ levelQ x i + 300 - 1.47 * Lu x := by
    linarith only [hr, waiting_cap h hi]
  unfold smallBase
  unfold transferred at hy
  linarith only [hy, hp,
    mul_le_mul_of_nonneg_left hl (factor_pos (stock_nonneg h.pos)).le]

theorem high_PA_contact (h : Feasible x) (hi : Active x i) (hq : levelQ x i ≤ 350)
    (hr : r ≤ Ls x - Lu x + 280)
    (hy : levelQ x i - 0.19 * transferred x - factor (stock x) * r ≤ 95)
    (hc : curve (stock x) = levelQ x i + slopeAt (stock x) * Ls x) :
    stock x ≤ 892 ∧ 95 ≤ levelQ x i ∧ 40 < (warm x).P := by
  have hw := stock_nonneg h.pos
  have hl := Ls_nonneg h.pos
  have hu := Lu_nonneg h.pos
  have hb : 1.4 * Lu x ≤ levelQ x i := hi 2
  rcases le_total (stock x) 890 with hlo | hhi
  · have hs := (slope_bounds hw hlo).2
    have hq' : 95 ≤ levelQ x i := by
      linarith only [hc, (curve_low hw hlo).1, mul_le_mul_of_nonneg_right hs hl,
        (h.L_bounds hi).2.2]
    refine ⟨by linarith only [hlo], hq', ?_⟩
    by_contra! hp
    exact hc.not_gt (small_PA hw hlo hq' (waiting_cap h hi) hu hb
      (low_PA_contact h hi hp hr hy))
  · have ha : slopeAt (stock x) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hhi)) (by positivity)
    have hle : curve (stock x) ≤ levelQ x i := by
      linarith only [hc, mul_nonpos_of_nonpos_of_nonneg ha hl]
    have hmid : stock x ≤ 892 := by
      by_contra! hbig
      exact (curve_high hbig.le).not_ge (hle.trans hq)
    have hlow := (curve_middle hhi hmid).1.trans_le hle
    refine ⟨hmid, by linarith only [hlow], ?_⟩
    by_contra! hp
    exact hlow.not_ge (mid_PA hhi hmid hu hb (low_PA_contact h hi hp hr hy)).le

end Bridge
