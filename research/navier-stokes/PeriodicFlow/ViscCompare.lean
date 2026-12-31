import PeriodicFlow.RefinementCriterion

/-! Scale the comparison parameter by the cutoff as well as the
refinement index. This retains a linear budget threshold and buys
a squared cutoff factor in the discrepancy estimate. -/
namespace PeriodicFlow
open Filter

private theorem visc_threshold {R : ℝ} (hr : 0 < R) :
    ∀ᶠ i : ℕ in atTop, (1+2*(((i:ℝ)+1)*2^i))*R < (2^i)^2 ∧
      (i:ℝ) < logThreshold ((2^i)^2) ((1+2*(((i:ℝ)+1)*2^i))*R) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop
    (8*Real.log (16*R))] with i large
  let N := (2:ℝ)^i
  let r := (1+2*(((i:ℝ)+1)*N))*R
  let x := (1+2*((i:ℝ)+1))/16
  have hn : 1 ≤ N := one_le_pow₀ (by norm_num)
  have np : 0 < N := zero_lt_one.trans_le hn
  have rp : 0 < r := by unfold r; positivity
  have xp : 0 < x := by unfold x; positivity
  have upper : r ≤ N * (x * (16*R)) := by
    unfold r x
    linarith only [mul_le_mul_of_nonneg_right hn hr.le]
  have logs := Real.log_le_log rp upper
  rw [Real.log_mul np.ne' (by positivity), Real.log_mul xp.ne' (by positivity)] at logs
  have lower : (i:ℝ)/2 ≤ Real.log N := by
    rw [show N = (2:ℝ)^i by rfl, Real.log_pow]
    have half := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
    rw [one_div, Real.log_inv] at half
    linarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ Real.log 2 by linarith only [half])
      (Nat.cast_nonneg (α := ℝ) i)]
  have growth : (i:ℝ) < 4 * (Real.log (N^2) - Real.log r) - 2 := by
    rw [Real.log_pow, Nat.cast_ofNat]
    have tangent := Real.log_le_sub_one_of_pos xp
    unfold x at tangent logs
    linarith only [lower, large, logs, tangent]
  constructor
  · by_contra! h
    linarith only [Real.log_le_log (sq_pos_of_pos np) h, growth, Nat.cast_nonneg (α := ℝ) i]
  change (i:ℝ) < logThreshold (N^2) r
  rw [logThreshold, Real.log_div (by positivity) rp.ne']
  exact growth.trans_le (le_add_of_nonneg_right (by positivity))

private theorem visc_gap {N K T j : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}
    (low : LogCut N T Z z g) (high : LogCut K T Z u f) (ht : 0 ≤ T)
    (hj : 0 < j) (small : logBudget z T + 1 ≤ j)
    (err : (2*j)*(2*j+1) * bandSquare u z T < 1) :
    |logBudget u T - logBudget z T| < 1 := by
  have symm : bandSquare z u T = bandSquare u z T := by
    simp only [bandSquare, mass, velocity, Pi.sub_apply, norm_smul, norm_sub_rev]
  have back := band_square_step high low ht hj
  rw [symm] at back
  rw [abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*j+1)
    linarith only [back, err, hj, small]
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2*j)
    linarith only [band_square_step low high ht hj, err, hj, small]

/-- At every sufficiently fine scale the same test works for all larger
cutoffs and every time within the smaller path's linear budget. -/
theorem visc_compare {Z : Spectrum} (data : PhysicalData Z) :
    ∀ᶠ i : ℕ in atTop, ∀ {K T : ℝ} {u f z g : ℝ → Spectrum},
      LogCut (2^i) T Z z g → LogCut K T Z u f → 0 ≤ T → (2:ℝ)^i ≤ K →
      logBudget z T ≤ (i:ℝ) →
      |logBudget u T - logBudget z T| < 1 ∧
        ((2:ℝ)^i)^2 * bandSquare u z T ≤ 1 / ((i:ℝ)+1) := by
  let R := mass (velocity frequency Z) + 1
  have hr : 0 < R := add_pos_of_nonneg_of_pos (mass_nonneg _) zero_lt_one
  have cap : mass (velocity frequency Z) ≤ R := le_add_of_nonneg_right zero_le_one
  filter_upwards [visc_threshold hr, eventually_ge_atTop (1:ℕ)] with i ok hi
  intro K T u f z g low high ht nested small
  let N := (2:ℝ)^i
  let j := (i:ℝ)+1
  have hn : 2 ≤ N := by simpa [N] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  have np : 0 < N := by unfold N; positivity
  have hj : 0 < j := by unfold j; positivity
  have paid := compare_moment low high data ht np nested hr cap (mul_pos hj np)
    ok.1 (small.trans_lt ok.2)
  have en : 0 ≤ bandSquare u z T :=
    intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
  constructor
  · apply visc_gap low high ht hj (add_le_add_left small 1)
    have base : 2*j ≤ j*N := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hn hj.le
    have top : 2*j+1 ≤ 1+2*(j*N) := by linarith only [base, mul_pos hj np]
    exact (mul_le_mul_of_nonneg_right
      (by rw [mul_comm]; exact mul_le_mul top base (by positivity) (by positivity) :
        (2*j)*(2*j+1) ≤ (1+2*(j*N))*(j*N)) en).trans_lt paid
  apply (le_div_iff₀' hj).mpr
  rw [← mul_assoc]
  have top : N ≤ 1+2*(j*N) := by
    unfold j
    linarith only [np, mul_nonneg (Nat.cast_nonneg (α := ℝ) i) np.le]
  have le : j*N^2 ≤ (1+2*(j*N))*(j*N) := by
    rw [show j*N^2 = N*(j*N) by ring]
    exact mul_le_mul_of_nonneg_right top (by positivity)
  exact (mul_le_mul_of_nonneg_right le en).trans paid.le

end PeriodicFlow
