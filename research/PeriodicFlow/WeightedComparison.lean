import PeriodicFlow.ViscCompare
import PeriodicFlow.WeightedDistance

/-! All finer paths approximate the same reserve on a common linear budget
prefix. The uniformity over finer cutoffs is essential for the crossing proof. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

private theorem weighted_exp_diff {x y : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - Real.exp (-y) ≤ |x-y| := by
  have cmp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add,show x-y + -x = -y by ring] at cmp
  have cost := mul_le_mul (neg_le_abs (x-y)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
    (Real.exp_pos _).le (abs_nonneg _)
  linarith only [cmp,cost]

private theorem weighted_small {C ε T : ℝ} (hc : 0 < C) (ht : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, 4 * C^3 * Real.exp (18*((i:ℝ)/128+1)) *
      ((T+1)/2^i) ≤ ε := by
  let L := 4 * C^3 * (T+1) / ε
  have hl : 0 < L := by unfold L; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (4*(Real.log L+18))] with i big
  have half : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have bound : Real.log L + 18*((i:ℝ)/128+1) ≤ (i:ℝ) * Real.log 2 := by
    linarith only [big,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α := ℝ) i),
      Nat.cast_nonneg (α := ℝ) i]
  have pay := Real.exp_le_exp.mpr bound
  rw [Real.exp_add,Real.exp_log hl,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at pay
  unfold L at pay
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at pay
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [pay]

variable {n l : ℕ} {T t ε : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

private theorem weighted_error (low : LogCut (2^n) t Z z g) (high : LogCut (2^l) t Z u f)
    (ht : 0 ≤ t) (last : t ≤ T) (err : ((2:ℝ)^n)^2 * bandSquare u z t ≤ 1 / ((n:ℝ)+1)) :
    (∫ r in (0:ℝ)..t, mass (velocity frequency (u r - z r))) ≤ (T+1)/2^n := by
  let N := (2:ℝ)^n
  let d := fun r => mass (velocity frequency (u r - z r))
  have a : ContinuousOn d (Icc 0 t) := (band_velocity low high).total
  have ai := a.intervalIntegrable_of_Icc (μ := volume) ht
  have bi := ((a.pow 2).intervalIntegrable_of_Icc (μ := volume) ht).const_mul (N^2)
  have pay := intervalIntegral.integral_mono_on ht (ai.const_mul N)
    ((intervalIntegrable_const (c := (1:ℝ))).add bi) (fun r _ => by
      change N * d r ≤ 1 + N^2 * d r ^ 2
      linarith only [sq_nonneg (N*d r - 1),sq_nonneg (N*d r)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const bi,
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul] at pay
  change N * (∫ r in (0:ℝ)..t, d r) ≤ (t-0)*1 + N^2 * bandSquare u z t at pay
  have tiny : 1 / ((n:ℝ)+1) ≤ 1 := div_le_self zero_le_one
    (le_add_of_nonneg_left (Nat.cast_nonneg n))
  apply (le_div_iff₀' (by positivity)).mpr
  change N * (∫ r in (0:ℝ)..t, d r) ≤ T+1
  change N^2 * bandSquare u z t ≤ _ at err
  linarith only [pay,err,tiny,last]

/-- At fixed horizon, the difference between reserves tends to zero
uniformly on all finer cutoffs up to a common fraction of the budget. -/
theorem weighted_compare (data : PhysicalData Z) (ht : 0 ≤ T) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ {l : ℕ} {t : ℝ} {u f z g : ℝ → Spectrum},
      LogCut (2^i) t Z z g → LogCut (2^l) t Z u f → 0 ≤ t → t ≤ T → i ≤ l →
      logBudget z t ≤ (i:ℝ)/128 →
      |logBudget u t - logBudget z t| < 1 ∧
        |weightedReserve (2^l) u t - weightedReserve (2^i) z t| ≤ ε := by
  have hc := zero_lt_one.trans_le (weighted_initial_one Z)
  filter_upwards [visc_compare data,weighted_small hc ht he] with i cmp small
  intro l t u f z g low high pos last nest cap
  obtain ⟨dist,err⟩ := cmp low high pos (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) nest)
    (by linarith only [cap,Nat.cast_nonneg (α := ℝ) i])
  refine ⟨dist,?_⟩
  let Y := (i:ℝ)/128+1
  let C := 4 * weightedInitial Z ^ 3 * Real.exp (18*Y)
  have a : logBudget z t ≤ Y := cap.trans (le_add_of_nonneg_right zero_le_one)
  have b : logBudget u t ≤ Y := by unfold Y; linarith only [cap,(abs_lt.mp dist).2]
  have md : |weightedMass (2^l) u t - weightedMass (2^i) z t| ≤ ε := by
    have d := (band_velocity low high).total.intervalIntegrable_of_Icc (μ := volume) pos
    have ca := (weighted_rate_cont high).intervalIntegrable_of_Icc (μ := volume) pos
    have cb := (weighted_rate_cont low).intervalIntegrable_of_Icc (μ := volume) pos
    unfold weightedMass
    rw [← intervalIntegral.integral_sub ca cb,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm pos).trans ?_
    have pay := intervalIntegral.integral_mono_on pos (ca.sub cb).norm (d.const_mul C)
      (fun r hr => (Real.norm_eq_abs _).trans_le
        (weighted_rate_gap low high data nest hr (show 0 ≤ Y by unfold Y; positivity) a b))
    rw [intervalIntegral.integral_const_mul] at pay
    exact pay.trans ((mul_le_mul_of_nonneg_left (weighted_error low high pos last err)
      (show 0 ≤ C by unfold C; positivity)).trans small)
  have up : 0 ≤ weightedMass (2^l) u t :=
    intervalIntegral.integral_nonneg pos (fun _ _ => weighted_rate_nonneg _ _ _)
  have down : 0 ≤ weightedMass (2^i) z t :=
    intervalIntegral.integral_nonneg pos (fun _ _ => weighted_rate_nonneg _ _ _)
  unfold weightedReserve
  rw [abs_sub_le_iff]
  refine ⟨(weighted_exp_diff up).trans md, (weighted_exp_diff down).trans ?_⟩
  rwa [abs_sub_comm]

end PeriodicFlow
