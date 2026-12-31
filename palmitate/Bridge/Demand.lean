module

public import Bridge.Profiles
public import Bridge.Service
public import Bridge.Inventory

/-! Convexity reduces the comparison for an unknown stock W to the
two ends of its possible range. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover

variable {x : X} {s u ms mu w d a t j ds du : ℝ}

theorem Feasible.fast (h : Feasible x) (h₀ : 0 ≤ w) (hw : w ≤ stock x) :
    (warm x).B ≤ fastB w := by
  apply h.B_cap.trans
  have ha := stock_nonneg h.pos
  unfold maxFeedback fastB
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hw,h₀]

theorem secant_fast (h₀ : 0 ≤ w) (hl : w ≤ a) (hu : a ≤ t) :
    (t-w)*fastB a ≤ (t-a)*fastB w + (a-w)*fastB t := by
  have ha := h₀.trans hl
  have ht := ha.trans hu
  unfold fastB
  field_simp
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (sub_nonneg.mpr (hl.trans hu))]

theorem demand_inside (h₀ : 0 ≤ w) (hl : w ≤ a) (hu : a ≤ t)
    (hd : 0 ≤ d) (hw : demand w d < j) (ht : demand t d < j) : demand a d < j := by
  rcases hl.eq_or_lt with h | hl
  · rwa [← h]
  rcases hu.eq_or_lt with h | hu
  · rwa [h]
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (hl.le.trans hu.le))
  have hs := mul_le_mul_of_nonneg_left (secant_fast h₀ hl.le hu.le) hd
  unfold demand at *
  linarith only [hs,mul_lt_mul_of_pos_left hw (sub_pos.mpr hu),
    mul_lt_mul_of_pos_left ht (sub_pos.mpr hl)]

theorem rate_below (h : Feasible x) (h₀ : 0 ≤ w) (hw : w ≤ stock x) (hd : 0 ≤ d)
    (hl : demand w d < j) (hu : demand (inventory x) d < j) :
    d*((warm x).B - (warm x).removal) < j - growth * stock x := by
  have ha := stock_nonneg h.pos
  have he := demand_inside h₀ hw h.stock_le hd hl hu
  unfold demand at he
  change d*((warm x).B - growth * stock x) < _
  have hb := mul_le_mul_of_nonneg_left (h.fast ha le_rfl) hd
  unfold growth
  linarith only [hb,he,ha,mul_nonneg hd ha]

theorem Profile.s_rises (p : Profile (inventory x) w s u ds du ms mu)
    (h : Feasible x) (hw : w ≤ stock x) (hc : lsCost x ≤ ms) (hs : zs x = s) :
    ds*((warm x).B - (warm x).removal) < js x - growth * stock x := by
  have hpos : 0 < 17.52 + (inventory x - s - ms) := by linarith only [p.ys]
  have he := service_s h hc hs p.ys
  exact rate_below h p.lower hw p.ds_pos
    (lt_of_lt_of_le ((lt_div_iff₀ hpos).mpr p.sw) he)
    (lt_of_lt_of_le ((lt_div_iff₀ hpos).mpr p.st) he)

theorem Profile.u_rises (p : Profile (inventory x) w s u ds du ms mu)
    (h : Feasible x) (hw : w ≤ stock x) (hc : luCost x ≤ mu) (hu : zu x = u) (hs : s ≤ zs x) :
    du*((warm x).B - (warm x).removal) < ju x - growth * stock x := by
  have hpos : 0 < 23.34 + gapU (inventory x) s u mu := by linarith only [p.yu]
  have he := service_u h hc hu hs p.order p.yu
  exact rate_below h p.lower hw p.du_pos
    (lt_of_lt_of_le ((lt_div_iff₀ hpos).mpr p.uw) he)
    (lt_of_lt_of_le ((lt_div_iff₀ hpos).mpr p.ut) he)

end Bridge
