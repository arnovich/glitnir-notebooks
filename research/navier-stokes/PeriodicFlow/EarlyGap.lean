import PeriodicFlow.LogCriterion
import PeriodicFlow.WeightedMoment

/-! The retained Fourier mass obeys a cutoff-independent short-time bound.
The proof also applies at any restart without a regularity assumption. -/
namespace PeriodicFlow
open Set Filter MeasureTheory

variable {N s t T : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

private theorem damped_size (cut : LogCut N T Z z g) (data : PhysicalData Z)
    (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) T) :
    logSize z t ^ 2 * Real.exp (-(logBudget z t / 2)) ≤ mass Z ^ 2 := by
  have init : logSize z 0 ≤ mass Z := (div_le_div_iff_of_pos_right hn).mp
    ((le_add_of_nonneg_left (mass_nonneg _)).trans (cut.initial data hn))
  have sz := (peak_growth (cut.shorten ht.2) hn ht.1).trans
    (mul_le_mul_of_nonneg_right init (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mass_nonneg _) sz 2)
    (Real.exp_pos _).le).trans_eq ?_
  rw [mul_pow,← Real.exp_nat_mul,mul_assoc,← Real.exp_add]
  norm_num
  rw [show 2*(logBudget z t/4) + -(logBudget z t/2) = 0 by ring,Real.exp_zero,mul_one]

/-- Comparison with the scalar majorant m² / (1 - t m² / 2), without division.
The inequality holds even at zero mass and at the critical time. -/
theorem early_gap_comparison (cut : LogCut N T Z z g) (data : PhysicalData Z)
    (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) T) :
    logSize z t ^ 2 * (1 - t * mass Z ^ 2 / 2) ≤ mass Z ^ 2 := by
  let F := fun r => Real.exp (-(logBudget z r / 2))
  let f := fun r => -(logSize z r ^ 2 / 2) * F r
  have cy : ContinuousOn (fun r => logSize z r ^ 2) (Icc 0 t) :=
    (cut.shorten ht.2).path.vel.total.pow 2
  have cj : ContinuousOn (logBudget z) (Icc 0 t) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (cy.intervalIntegrable_of_Icc ht.1 (μ := volume)) left_mem_uIcc
    rwa [uIcc_of_le ht.1] at h
  have cF : ContinuousOn F (Icc 0 t) := (cj.div_const 2).neg.rexp
  have cf : ContinuousOn f (Icc 0 t) := (cy.div_const 2).neg.mul cF
  have deriv (r : ℝ) (hr : r ∈ Ioo (0:ℝ) t) : HasDerivAt F (f r) r := by
    have d : HasDerivAt (logBudget z) (logSize z r ^ 2) r := intervalIntegral.integral_hasDerivAt_right
      ((cy.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      ((cy.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (cy.continuousAt (Icc_mem_nhds hr.1 hr.2))
    simpa only [F,f,mul_comm,Pi.neg_apply] using (d.div_const 2).neg.exp
  have lower (r : ℝ) (hr : r ∈ Icc (0:ℝ) t) : -(mass Z ^ 2 / 2) ≤ f r := by
    unfold f F
    linarith only [damped_size cut data hn (t := r) ⟨hr.1,hr.2.trans ht.2⟩]
  have i := cf.intervalIntegrable_of_Icc (μ := volume) ht.1
  have bound := intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const i lower
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 cF deriv i,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero,
    show F 0 = 1 by simp [F,logBudget]] at bound
  exact (mul_le_mul_of_nonneg_left (show 1-t*mass Z^2/2 ≤ F t by linarith only [bound])
    (sq_nonneg _)).trans (damped_size cut data hn ht)

/-- Every positive cutoff has the same initial doubling-time guarantee. -/
theorem early_gap_size (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (ht : t ∈ Icc (0:ℝ) T) (small : 2*t*mass Z^2 ≤ 3) : logSize z t ≤ 2*mass Z := by
  have lo : 1/4 ≤ 1 - t * mass Z ^ 2 / 2 := by linarith only [small]
  have cmp := (mul_le_mul_of_nonneg_left lo (sq_nonneg _)).trans
    (early_gap_comparison cut data hn ht)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (mass_nonneg _))
  linarith only [cmp]

/-- The window length may be chosen afresh using the observed mass at s. -/
theorem early_gap_restart (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) (small : 2*(t-s)*logSize z s^2 ≤ 3) :
    logSize z t ≤ 2*logSize z s := by
  have cap := early_gap_size (peak_translate cut hn hs st ht)
    (cut.physical data hn s ⟨hs,st.trans ht⟩) hn (right_mem_Icc.mpr (sub_nonneg.mpr st)) small
  change logSize z (s+(t-s)) ≤ 2*logSize z s at cap
  rwa [add_sub_cancel] at cap

/-- On a regular slab the bound holds throughout at all sufficiently fine cutoffs. -/
theorem early_gap_regular {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (reg : LogRegular Z T) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ r ∈ Icc (0:ℝ) T, logSize (z n) r ≤ B := by
  obtain ⟨K,cap⟩ := reg.bounded data ht
  refine ⟨weightedInitial Z * Real.exp (6*K),?_⟩
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop K] with n large
  intro r hr
  have bound := cap _ large
  rw [gal_budget_eq data (by positivity) ht.le (cuts n)] at bound
  exact (weighted_moment (cuts n) data (by positivity) hr
    (bound.1.trans bound.2) bound.2).1

end PeriodicFlow
