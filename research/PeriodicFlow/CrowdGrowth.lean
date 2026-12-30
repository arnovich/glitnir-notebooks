import PeriodicFlow.CrowdStock

/-! Failure forces unbounded growth of two integrated rates. A fixed
positive reserve for the drain suffices because the drain eventually
exceeds every constant times the square of the cutoff exponent. -/
noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory

def crowdInit (Z : Spectrum) := 1 + mass (velocity frequency Z)^2

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T δ : ℝ}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T) (hd : 0 < δ)
include cuts data ht fail hd

/-- Above the leading term 2 log n, the excess passes any fixed level. -/
theorem crowd_first_growth (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.log (n:ℝ) + K < ∫ t in (0:ℝ)..T, crowdRatio δ (2^n) (u n) t := by
  let L := Real.exp (K + Real.log (crowdInit Z))
  have pos : 0 < L := Real.exp_pos _
  filter_upwards [far_drain_obstruction cuts data ht fail (L / (δ/4)),
    eventually_gt_atTop (0:ℕ)] with n large hn
  have terminal : L * (n:ℝ)^2 < crowdStock δ (2^n) (u n) T := by
    have growth := mul_lt_mul_of_pos_left large (show 0 < δ/4 by positivity)
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity : δ/4 ≠ 0)] at growth
    exact growth.trans_le (le_add_of_nonneg_left
      (add_nonneg zero_le_one (visc_rate_nonneg _ _ _)))
  have high := Real.log_lt_log (by positivity) terminal
  rw [Real.log_mul pos.ne' (by positivity),Real.log_pow] at high
  have logL : Real.log L = K + Real.log (crowdInit Z) := Real.log_exp _
  rw [logL,Nat.cast_ofNat] at high
  have low : Real.log (crowdStock δ (2^n) (u n) 0) ≤ Real.log (crowdInit Z) :=
    Real.log_le_log (zero_lt_one.trans_le (crowd_stock_one _ _ le_rfl hd))
      (crowd_stock_initial (cuts n) data δ)
  rw [(crowd_log_change (cuts n) ht.le hd).2]
  linarith only [high,low]

/-- A second logarithm produces a lower bound with a fixed initial offset. -/
theorem crowd_second_growth :
    ∀ᶠ n : ℕ in atTop, Real.log (1 + 2 * Real.log (n:ℝ)) - Real.log (1 + Real.log (crowdInit Z)) <
      ∫ t in (0:ℝ)..T, crowdSecond δ (2^n) (u n) t := by
  filter_upwards [crowd_first_growth cuts data ht fail hd 0,
    eventually_ge_atTop (1:ℕ)] with n high hn
  rw [(crowd_log_change (cuts n) ht.le hd).2,add_zero] at high
  have init := crowd_stock_one (2^n) (u n) (le_rfl : (0:ℝ) ≤ 0) hd
  have low : Real.log (crowdStock δ (2^n) (u n) 0) ≤ Real.log (crowdInit Z) :=
    Real.log_le_log (zero_lt_one.trans_le init) (crowd_stock_initial (cuts n) data δ)
  have nn := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have nn0 := Real.log_nonneg init
  rw [(crowd_second_change (cuts n) ht.le hd).2]
  have strong : 1 + 2 * Real.log (n:ℝ) < 1 + Real.log (crowdStock δ (2^n) (u n) T) := by
    linarith only [high,nn0]
  have high' := Real.log_lt_log (by positivity) strong
  have low' := Real.log_le_log (by positivity) (add_le_add_right low 1)
  linarith only [high',low']

theorem crowd_second_diverges :
    Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..T, crowdSecond δ (2^n) (u n) t) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  let b := M + Real.log (1 + Real.log (crowdInit Z))
  have growth := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [crowd_second_growth cuts data ht fail hd,
    growth.eventually_gt_atTop (Real.exp b)] with n lower large
  change Real.exp b < Real.log (n:ℝ) at large
  have le : Real.exp b < 1 + 2 * Real.log (n:ℝ) := by
    linarith only [large,Real.exp_pos b]
  have high := Real.log_lt_log (Real.exp_pos _) le
  rw [Real.log_exp] at high
  exact ((lt_sub_iff_add_lt.mpr high).trans lower).le

end PeriodicFlow
