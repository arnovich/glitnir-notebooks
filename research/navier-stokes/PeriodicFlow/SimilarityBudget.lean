import PeriodicFlow.SimilarityUpper
import PeriodicFlow.TriadLaw
import PeriodicFlow.TriadSupport

/-! A conditional upper bound for observed input at a proposed similarity
time. The Type I estimate for each exact Galerkin solution need only
hold before the last inverse fourth power of the observation radius. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T H C t : ℝ}

/-- The terminal cost is bounded in terms of the observation radius
and the original data, regardless of the Galerkin enstrophy. -/
theorem similarity_cap (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (hh : 1 ≤ H) (hn : 2*H ≤ (2:ℝ)^n) :
    triadPrefix H u H t ≤ 125*H^4*mass Z^4 := by
  let v := velocity frequency (u t)
  have size : H ≤ (2:ℝ)^n := by linarith only [hh,hn]
  have sub : (log_finite H).toFinset ⊆ (log_finite (2^n)).toFinset :=
    fun k hk => (log_finite _).mem_toFinset.mpr
      ((show frequency k ≤ H from (log_finite _).mem_toFinset.mp hk).trans size)
  have energy : logKinetic (2^n) Z ≤ mass Z^2 :=
    visc_squares _ (by simpa using data.rapid 0)
  have support (R : ℝ) : TriadSupport (2^n) u T R frequency := by
    intro k _ _
    exact ⟨frequency_nonneg _,fun _ _ q _ _ _ =>
      (triad_altitude_le k q).trans (min_le_left _ _)⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (triad_weight_upper hh)
    (pow_nonneg (mass_nonneg _) 4))
  rw [triadPrefix,triadWeight,Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  split
  · rename_i h
    have low : triadInput H v k ≤ triadInput (2^n) v k :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun q _ _ =>
        mul_nonneg (mul_nonneg (triad_altitude_nonneg _ _) (norm_nonneg _)) (norm_nonneg _)
    have band : frequency k/2 < frequency k ∧ frequency k ≤ 2*(frequency k/2) :=
      ⟨half_lt_self h.1,by linarith⟩
    have work := low.trans (triad_input_support cut data energy ht (support _) (sub hk) band)
    rw [div_le_iff₀ h.1]
    exact (pow_le_pow_left₀ (triad_input_nonneg _ _ _) work 2).trans_eq (by ring)
  exact mul_nonneg (frequency_nonneg _) (pow_nonneg (mass_nonneg _) _)

private theorem integral_time_gap (hh : 1 ≤ H) (fit : 1/H^4 ≤ T) :
    IntervalIntegrable (fun r => 1/(T-r)) volume 0 (T-1/H^4) ∧
    (∫ r in (0:ℝ)..T-1/H^4, 1/(T-r)) = Real.log T + 4*Real.log H := by
  let b := T-1/H^4
  have pos : 0 ≤ b := sub_nonneg.mpr fit
  have early : b < T := sub_lt_self _ (by positivity)
  have nz : ∀ r ∈ Icc (0:ℝ) b, T-r ≠ 0 := fun _ h => (sub_pos.mpr (h.2.trans_lt early)).ne'
  have cont : ContinuousOn (fun r => 1/(T-r)) (Icc (0:ℝ) b) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) nz
  have primitive : ContinuousOn (fun r => -Real.log (T-r)) (Icc (0:ℝ) b) :=
    ((continuousOn_const.sub continuousOn_id).log nz).neg
  have diff (r : ℝ) (hr : r ∈ Ioo (0:ℝ) b) :
      HasDerivAt (fun x => -Real.log (T-x)) (1/(T-r)) r :=
    (((hasDerivAt_id' r).const_sub T).log (nz r (Ioo_subset_Icc_self hr))).neg.congr_deriv
      (by rw [neg_div,neg_neg])
  have int := cont.intervalIntegrable_of_Icc (μ := volume) pos
  refine ⟨int,(intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le pos primitive diff int).trans ?_⟩
  dsimp only [b]
  rw [sub_sub_cancel,one_div,Real.log_inv,Real.log_pow,sub_zero]
  push_cast
  ring

theorem similarity_budget (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hh : 1 ≤ H) (hn : 2*H ≤ (2:ℝ)^n) (fit : 1/H^4 ≤ T) (_hc : 0 ≤ C)
    (rate : ∀ t ∈ Icc (0:ℝ) (T-1/H^4), (T-t) * viscRate (2^n) u t ^ 2 ≤ C) :
    (∫ t in (0:ℝ)..T, triadPrefix H u H t) ≤
      500*C*(Real.log T + 4*Real.log H) + 125*mass Z^4 := by
  let b := T-1/H^4
  have pos : 0 ≤ b := sub_nonneg.mpr fit
  have early : b < T := sub_lt_self _ (by positivity)
  have work := triad_prefix_cont_at cut H H
  have left := (work.mono (Icc_subset_Icc le_rfl early.le)).intervalIntegrable_of_Icc
    (μ := volume) pos
  have right := (work.mono (Icc_subset_Icc pos le_rfl)).intervalIntegrable_of_Icc
    (μ := volume) early.le
  rw [← intervalIntegral.integral_add_adjacent_intervals left right]
  refine add_le_add ?_ ?_
  · obtain ⟨int,eq⟩ := integral_time_gap hh fit
    rw [← eq,← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on pos left (int.const_mul _) ?_
    intro r hr
    refine (similarity_rate H _ u r hn).trans ?_
    rw [mul_assoc,← mul_div_assoc,mul_one]
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀' (sub_pos.mpr (hr.2.trans_lt early))).mpr
      (rate r hr)) (by norm_num)
  have cap : IntervalIntegrable (fun _ => 125*H^4*mass Z^4) volume b T := intervalIntegrable_const
  have endCost := intervalIntegral.integral_mono_on early.le right cap
    (fun r mem => similarity_cap cut data ⟨pos.trans mem.1,mem.2⟩ hh hn)
  refine endCost.trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,show T-b = 1/H^4 from sub_sub_cancel T _]
  field_simp

end PeriodicFlow
