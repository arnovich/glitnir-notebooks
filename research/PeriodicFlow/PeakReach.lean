import PeriodicFlow.MomentObstruction

/-! Space dyadic cutoffs far enough apart that the second-moment
obstruction exceeds a prescribed linear budget on this subsequence. -/
namespace PeriodicFlow
open Filter

/-- The extra unit of slope absorbs the constant initial-data cost. -/
theorem peak_reach {T : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T) (D : ℕ) {A : ℝ} (ha : 0 < A) :
    ∃ P : ℕ, D+1 ≤ P ∧ ∀ᶠ m : ℕ in atTop, 2*A*m < logBudget (z (P*m)) T := by
  let R := mass (velocity frequency Z) + 1
  have hr : 0 < R := add_pos_of_nonneg_of_pos (mass_nonneg _) zero_lt_one
  have cap : mass (velocity frequency Z) ≤ R := le_add_of_nonneg_right zero_le_one
  obtain ⟨P, hd, hp⟩ := ((eventually_ge_atTop (D+1)).and
    (tendsto_natCast_atTop_atTop.eventually_gt_atTop (2*A+1))).exists
  have slope : 2*A+1 ≤ 8*P*Real.log 2 := by
    have low := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have nn : (0:ℝ) ≤ P := Nat.cast_nonneg P
    linarith only [hp, mul_le_mul_of_nonneg_left low nn, nn]
  refine ⟨P, hd, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (4*Real.log R + 2)] with m hm
  let N := (2:ℝ)^(P*m)
  have hn : 0 < N := by unfold N; positivity
  have growth : 2*A*m < 4*(Real.log (N^2) - Real.log R) - 2 := by
    unfold N
    rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right slope (Nat.cast_nonneg m), hm]
  have large : R < N^2 := by
    by_contra! h
    linarith only [Real.log_le_log (sq_pos_of_pos hn) h, growth,
      show 0 ≤ 2*A*m by positivity]
  have obstruction := second_obstruction data ht hn hr cap large fail
  rw [gal_budget_eq data hn ht.le (cuts (P*m)), logThreshold,
    Real.log_div (sq_pos_of_pos hn).ne' hr.ne'] at obstruction
  exact growth.trans_le ((le_add_of_nonneg_right (by positivity)).trans obstruction)

end PeriodicFlow
