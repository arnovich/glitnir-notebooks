import LipidTiming.Calibration
import LipidTiming.History
import LipidTiming.Observation
import LipidTiming.Selected

/-! # Exact and bracketed tests for the first palmitate series

A bound on relative error refers to the displayed signal. The
calibration is unknown and consistent within the series. In the
positive direction rates and source coordinates are strictly positive.
In the negative direction we allow them to vanish. -/

namespace LipidTiming.Palm
noncomputable section

variable {ε D H : ℝ} {r : ℕ → ℝ}

theorem trade_pos (hd : 1 ≤ D) (hh : 1 ≤ H) : 0 < trade D H :=
  div_pos (add_pos (mul_pos (zero_lt_one.trans_le hd) (zero_lt_one.trans_le hh))
    one_pos) (by linarith)

theorem lower (he : 0 ≤ ε) (he' : ε ≤ 0.03) (hd : 1 ≤ D) (hh : 1 ≤ H)
    (fit : Fits 5 (factor ε) D H palmA r) :
    cutoff < factor ε * trade D H :=
  necessary (zero_lt_one.trans_le (factor_one he (by linarith)))
    (factor_mono he' (by norm_num)) (trade_pos hd hh).le (fit.necessary hd hh)

theorem upper (he : 0 ≤ ε) (he' : ε ≤ 0.03) (hd : 1 ≤ D) (hh : 1 ≤ H)
    (hr : Prescribed 5 r) (test : cutoff < factor ε * trade D H) :
    ∃ a b, History 5 (factor ε) D H a b palmA r := by
  have large : 1 < trade D H := by
    by_contra! h
    have low := test.trans_le (mul_le_of_le_one_right
      (zero_le_one.trans (factor_one he (by linarith))) h)
    have hi := factor_mono he' (by norm_num)
    have m := bounds.1.trans (low.trans_le hi)
    norm_num [factor] at m
  have d : 1 < D := hd.lt_of_ne (by
    rintro rfl
    simp only [trade, one_mul, add_comm H, div_self (by linarith : 1+H ≠ 0)] at large
    exact lt_irrefl _ large)
  have h : 1 < H := hh.lt_of_ne (by
    rintro rfl
    simp only [trade, mul_one, div_self (by linarith : D+1 ≠ 0)] at large
    exact lt_irrefl _ large)
  exact (sufficient test).history (factor_one he (by linarith)) d h palmA_pos hr

/-- For every prescribed retention strictly between zero and one,
the same strict threshold is necessary and sufficient. -/
theorem sharp (he : 0 ≤ ε) (he' : ε ≤ 0.03) (hd : 1 ≤ D) (hh : 1 ≤ H)
    (hr : Prescribed 5 r) :
    Fits 5 (factor ε) D H palmA r ↔ cutoff < factor ε * trade D H := by
  refine ⟨lower he he' hd hh, fun h => ?_⟩
  obtain ⟨_, _, fit⟩ := upper he he' hd hh hr h
  exact fit.fits

end
end LipidTiming.Palm
