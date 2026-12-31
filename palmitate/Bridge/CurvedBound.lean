module

public import Bridge.LowPA

/-! A bound on the derivative at the curved part of the LPA comparison.
The sign of the saturation correction changes at W = 890. -/

@[expose] public section
noncomputable section
namespace Bridge
open Turnover Species Set

def curveGap (x : X) (i : Fin 4) :=
  curve (stock x) - levelQ x i - slopeAt (stock x) * Ls x

def stockRate (x : X) := (warm x).J - (warm x).removal

def gapRate (x : X) (i : Fin 4) :=
  curveRate (stock x) * stockRate x - rateQ x i -
    (-2 * factorRate (stock x) * stockRate x * Ls x +
      slopeAt (stock x) * (Bs x - Cs x))

variable {x : X} {i : Fin 4} {r : ℝ} {z : ℝ → X} {I : Set ℝ} {t : ℝ}

theorem stock_deriv (hz : HasDerivWithinAt z (field (system 0) (z t)) I t) :
    HasDerivWithinAt (fun a => stock (z a)) (stockRate (z t)) I t := by
  have hh := (system_regular (d := 0) le_rfl).deriv_total hz (group pl)
  simp only [total_group, drift_W 0 0] at hh
  exact hh

theorem curveGap_deriv (hz : HasDerivWithinAt z (field (system 0) (z t)) I t)
    (h : Feasible (z t)) (i : Fin 4) :
    HasDerivWithinAt (fun a => curveGap (z a) i) (gapRate (z t) i) I t := by
  have hs := stock_deriv hz
  have hc := (curve_deriv _).comp_hasDerivWithinAt t hs
  have ha := (slope_deriv _ (stock_nonneg h.pos)).comp_hasDerivWithinAt t hs
  exact (hc.sub (levelQ_deriv hz h i)).sub (ha.mul (Ls_deriv hz h.absent))

theorem Feasible.rate_before (h : Feasible x) (hi : Active x i) (hq : 95 ≤ levelQ x i)
    (hw : stock x ≤ 2800) :
    rateQ x i ≤ slopeAt (stock x) * through x :=
  (slopeAt_ok _ (stock_nonneg h.pos) hw).rate h (feedback_le (stock_nonneg h.pos) le_rfl) hi hq

theorem Feasible.rate_late (h : Feasible x) (hi : Active x i) (hq : 95 ≤ levelQ x i)
    (hw : 890 ≤ stock x) : rateQ x i ≤ 0 := by
  have hs : Slope (maxFeedback 890) 0 := by constructor <;> norm_num [maxFeedback]
  simpa only [zero_mul] using hs.rate h (feedback_le (by norm_num) hw) hi hq

theorem Feasible.gross_stock (h : Feasible x) (hp : 40 ≤ (warm x).P) :
    1.5999 - growth * stock x < stockRate x :=
  by
    have hh := State.plenty_PA h.physical hp (r := 1.5999)
      (by norm_num [vmax]) (by norm_num [vmax])
    unfold stockRate
    change 1.5999 - (warm x).removal < _
    linarith only [hh]

theorem Feasible.B_cap (h : Feasible x) :
    (warm x).B ≤ maxFeedback (stock x) * 0.45001 :=
  mul_le_mul (feedback_le (stock_nonneg h.pos) le_rfl)
    (h.physical.b_le.trans (by norm_num [eB])) h.physical.b
    ((feedback_nonnegative h.pos).trans (feedback_le (stock_nonneg h.pos) le_rfl))

theorem gap_rises (h : Feasible x) (hi : Active x i) (hq : levelQ x i ≤ 350)
    (hr : r ≤ Ls x - Lu x + 280)
    (hy : levelQ x i - 0.19 * transferred x - factor (stock x) * r ≤ 95)
    (hc : curveGap x i = 0) : 0 < gapRate x i := by
  obtain ⟨hw, hq', hp⟩ := high_PA_contact h hi hq hr hy
    (by unfold curveGap at hc; linarith only [hc])
  have hw₀ := stock_nonneg h.pos
  have hs := h.gross_stock hp.le
  have hv : 0 < stockRate x := by unfold growth at hs; linarith only [hs, hw, hw₀]
  have hr' := h.rate_before hi hq' (by linarith only [hw])
  have ht := mul_nonneg (mul_nonneg (factorRate_pos hw₀).le hv.le) (Ls_nonneg h.pos)
  have he : (warm x).B = Bs x + Bu x := h.absent.B 0 0
  have hstrong : slopeAt (stock x) * (warm x).B < curveRate (stock x) * stockRate x := by
    rcases le_total (stock x) 890 with hlo | hhi
    · obtain ⟨hpos, hgap⟩ := high_PA_margin hw₀ hlo
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h.B_cap (slope_bounds hw₀ hlo).1)
        (hgap.trans (mul_lt_mul_of_pos_left hs hpos))
    · have ha : slopeAt (stock x) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr hhi)) (by positivity)
      have hb : 0 ≤ (warm x).B := mul_nonneg (feedback_nonnegative h.pos) h.physical.b
      exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg ha hb)
        (mul_pos (curve_middle hhi hw).2 hv)
  rw [he] at hstrong
  unfold through at hr'
  unfold gapRate
  linarith only [hstrong, hr', ht]

end Bridge
