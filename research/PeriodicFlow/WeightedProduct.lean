import PeriodicFlow.WeightedFactor

/-! Scale the pointwise quadratic test by the exponential of the current
signed prefix, then optimize after integration. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

variable {n : ℕ} {T A s t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem weighted_work_cont (cut : LogCut (2^n) T Z z g) (ht : 0 ≤ T) (A : ℝ) :
    ContinuousOn (fun r => Real.exp (triPrefix (2^n) z A r) * viscRate (2^n) z r)
      (Icc 0 T) :=
  (Real.continuous_exp.comp_continuousOn
    (weighted_primitive_cont (tri_prefix_cont cut A) ht)).mul (visc_rate_cont cut)

theorem weighted_work_nonneg (N A : ℝ) (z : ℝ → Spectrum) (st : s ≤ t) :
    0 ≤ weightedWork N z A s t :=
  intervalIntegral.integral_nonneg st fun _ _ =>
    mul_nonneg (Real.exp_pos _).le (visc_rate_nonneg _ _ _)

private theorem weighted_coeff (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ha : 0 ≤ A) (ht : t ∈ Icc (0:ℝ) T) :
    residenceViscosity (2^n) z t ≤
      (2 * (1 + mass (velocity frequency Z)^2) *
        Real.exp ((500000 + 4*A) * (mass Z^2/2))) *
        (weightedReserve (2^n) z t * weightedRate (2^n) z t) *
        Real.exp (triPrefix (2^n) z A t) := by
  let N := (2:ℝ)^n
  let C := (500000 + 4*A) * (mass Z^2/2)
  have pd (r) : 0 < 1 + viscRate N z r :=
    add_pos_of_pos_of_nonneg zero_lt_one (visc_rate_nonneg _ _ _)
  have cmp : Real.log (1 + viscRate N z t) ≤ Real.log (1 + viscRate N z 0) +
      C + -weightedMass N z t + triPrefix N z A t := by
    unfold C N
    linarith only [weighted_prefix cut data ha ht]
  have pay := Real.exp_le_exp.mpr cmp
  rw [Real.exp_log (pd t),Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (pd 0)] at pay
  have bound := pay.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (1:ℝ)) (transit_initial cut data)) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (Real.exp_pos _).le)
  have eq : residenceViscosity N z t = (1 + viscRate N z t) * (2 * weightedRate N z t) := by
    unfold weightedRate
    field_simp [(pd t).ne']
  refine eq.trans_le ((mul_le_mul_of_nonneg_right bound (mul_nonneg
    (by norm_num : (0:ℝ) ≤ 2) (weighted_rate_nonneg N z t))).trans_eq ?_)
  unfold weightedReserve C N
  ring

/-- Only the weighted dissipation on this interval pays for the crossing.
The second factor is the drop of a bounded reserve independent of A. -/
theorem weighted_product (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z)
    (ha : 0 ≤ A) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    (logBudget z t - logBudget z s)^2 ≤ twiceConstant Z A * weightedWork (2^n) z A s t *
      (weightedReserve (2^n) z s - weightedReserve (2^n) z t) := by
  let N := (2:ℝ)^n
  let C := 2 * (1 + mass (velocity frequency Z)^2) * Real.exp ((500000 + 4*A) * (mass Z^2/2))
  let work := fun r => Real.exp (triPrefix N z A r) * viscRate N z r
  let pay := fun r => weightedReserve N z r * weightedRate N z r
  have whole := hs.trans (st.trans ht)
  have sub := Icc_subset_Icc hs ht
  have c : ContinuousOn (fun r => logSize z r ^ 2) (Icc 0 T) := cut.path.vel.total.pow 2
  have a := (c.mono sub).intervalIntegrable_of_Icc (μ := volume) st
  have b : IntervalIntegrable work volume s t :=
    ((weighted_work_cont cut whole A).mono sub).intervalIntegrable_of_Icc st
  have cr := weighted_rate_cont cut
  have ce : ContinuousOn (weightedReserve N z) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (weighted_primitive_cont cr whole).neg
  have d : IntervalIntegrable pay volume s t :=
    ((ce.mul cr).mono sub).intervalIntegrable_of_Icc st
  have k : twiceConstant Z A = 4 * 500000 * C := by unfold C twiceConstant; ring
  unfold logBudget
  rw [k,intervalIntegral.integral_interval_sub_left
    ((c.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans st))
    ((c.mono (Icc_subset_Icc le_rfl (st.trans ht))).intervalIntegrable_of_Icc hs)]
  change _ ≤ 4 * 500000 * C * weightedWork N z A s t *
    (weightedReserve N z s - weightedReserve N z t)
  rw [show 4 * 500000 * C * weightedWork N z A s t *
      (weightedReserve N z s - weightedReserve N z t) =
      4 * (500000 * weightedWork N z A s t) *
      (C * (weightedReserve N z s - weightedReserve N z t)) by ring]
  apply twice_quadratic (intervalIntegral.integral_nonneg st (fun _ _ => sq_nonneg _))
    (mul_nonneg (by norm_num) (weighted_work_nonneg N A z st))
  intro x hx
  have local_bound (r : ℝ) (hr : r ∈ Icc s t) :
      logSize z r ^ 2 * x ≤ C * pay r + 500000 * x^2 * work r := by
    let E := Real.exp (triPrefix N z A r)
    have pos : 0 < E := Real.exp_pos _
    apply (mul_le_mul_iff_left₀ pos).mp
    have slope := rise_absorb cut (sub hr) (mul_nonneg hx pos.le)
    have coeff : residenceViscosity N z r ≤ C * pay r * E := weighted_coeff cut data ha (sub hr)
    change logSize z r ^ 2 * (x * E) ≤ residenceViscosity N z r +
      500000 * (x * E)^2 * viscRate N z r at slope
    change _ ≤ (C * pay r + 500000 * x^2 * (E * viscRate N z r)) * E
    linarith only [slope,coeff]
  have est := intervalIntegral.integral_mono_on st (a.mul_const x)
    ((d.const_mul C).add (b.const_mul (500000*x^2))) local_bound
  rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_add (d.const_mul _)
    (b.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at est
  have eq : (∫ r in s..t, pay r) = weightedReserve N z s - weightedReserve N z t :=
    weighted_drop cut hs st ht
  rw [eq] at est
  change _ ≤ C * (weightedReserve N z s - weightedReserve N z t) +
    500000 * x^2 * weightedWork N z A s t at est
  linarith only [est]

end PeriodicFlow
