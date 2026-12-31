import PeriodicFlow.TransitFlux
import PeriodicFlow.ViscLoss

/-! Dissipation growth in a spherical Galerkin cutoff. Completing a square
against viscosity leaves half the squared forcing. The integrating factor
controls growth on every subinterval, including when dissipation vanishes. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {N T s t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

/-- The first absolute moment of the data bounds the initial dissipation. -/
theorem transit_initial (cut : LogCut N T Z z g) (data : PhysicalData Z) :
    viscRate N z 0 ≤ mass (velocity frequency Z) ^ 2 := by
  have sum : Summable fun k => ‖velocity frequency Z k‖ := by
    simp_rw [velocity, norm_smul, Real.norm_of_nonneg (frequency_nonneg _)]
    simpa only [pow_one] using data.rapid 1
  refine le_of_eq_of_le ?_ (visc_squares (log_finite N).toFinset sum)
  apply Finset.sum_congr rfl
  intro k hk
  have keep : frequency k ≤ N := (log_finite N).mem_toFinset.mp hk
  rw [velocity, cut.init, ite_eq_left keep, inverseWeight, velocity]
  by_cases zero : frequency k = 0
  · simp [zero]
  rw [smul_inv_smul₀ zero, norm_smul, Real.norm_of_nonneg (frequency_nonneg _), mul_pow]

private theorem transit_square (a : ℝ) (v F : RefSpace) :
    a ^ 2 * (2 * inner ℝ v (F - a ^ 2 • v)) ≤ ‖F‖ ^ 2 / 2 := by
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left (real_inner_le_norm v F) (sq_nonneg a),
    sq_nonneg (2 * a ^ 2 * ‖v‖ - ‖F‖)]

/-- Keep the full signed enstrophy derivative before estimating the acceleration. -/
theorem transit_raw_deriv (cut : LogCut N T Z z g) (hs : s ∈ Ioo (0:ℝ) T) :
    let v := velocity frequency (z s)
    let F := velocity frequency (flux refDirection v)
    HasDerivAt (viscRate N z) (∑ k ∈ (log_finite N).toFinset, frequency k ^ 2 *
      (2 * inner ℝ (v k) (F k - frequency k ^ 2 • v k))) s := by
  let S := (log_finite N).toFinset
  let v := fun t => velocity frequency (z t)
  let F := velocity frequency (flux refDirection (v s))
  have mem := Ioo_subset_Icc_self hs
  let rate := fun k => frequency k ^ 2 *
    (2 * inner ℝ (v s k) (F k - frequency k ^ 2 • v s k))
  have step (k : RefGrid) (hk : k ∈ S) :
      HasDerivAt (fun t => frequency k ^ 2 * ‖v t k‖ ^ 2) (rate k) s := by
    have keep : frequency k ≤ N := (log_finite N).mem_toFinset.mp hk
    have d := (cut.path.eqn k s hs).const_smul (frequency k)
    rw [cut.source s mem k, ite_eq_left keep, smul_sub, smul_comm (frequency k)] at d
    have cv : HasDerivAt (fun t => v t k) (F k - frequency k ^ 2 • v s k) s := d
    exact cv.norm_sq.const_mul (frequency k ^ 2)
  exact HasDerivAt.fun_sum (u := S) (A := fun k t => frequency k ^ 2 * ‖v t k‖ ^ 2) step

private theorem transit_deriv (cut : LogCut N T Z z g) (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) :
    ∃ d, HasDerivAt (viscRate N z) d s ∧ d ≤ logSize z s ^ 2 * viscRate N z s / 2 := by
  let S := (log_finite N).toFinset
  let v := fun t => velocity frequency (z t)
  let F := velocity frequency (flux refDirection (v s))
  have mem := Ioo_subset_Icc_self hs
  have off (k : RefGrid) (hk : k ∉ S) : v s k = 0 := by
    have outside := lt_of_not_ge (fun h : frequency k ≤ N => hk ((log_finite N).mem_toFinset.mpr h))
    simp [v, velocity, cut.support s mem k outside]
  refine ⟨_,transit_raw_deriv cut hs,?_⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right (transit_flux S off) (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.sum_div]
  exact Finset.sum_le_sum fun k _ => transit_square (frequency k) (v s k) (F k)

/-- Only the budget spent between the endpoints enters the growth factor. -/
theorem transit_growth (cut : LogCut N T Z z g) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    viscRate N z t ≤ viscRate N z s * Real.exp ((logBudget z t - logBudget z s) / 2) := by
  let f := fun r => viscRate N z r * Real.exp (-(logBudget z r / 2))
  have c : ContinuousOn (fun r => logSize z r ^ 2) (Icc 0 T) := cut.path.vel.total.pow 2
  have cb : ContinuousOn (logBudget z) (Icc 0 T) := by
    have hT := hs.trans (st.trans ht)
    have h := intervalIntegral.continuousOn_primitive_interval'
      (c.intervalIntegrable_of_Icc hT (μ := volume)) left_mem_uIcc
    rwa [uIcc_of_le hT] at h
  have cf : ContinuousOn f (Icc 0 T) :=
    (visc_rate_cont cut).mul (Real.continuous_exp.comp_continuousOn (cb.div_const 2).neg)
  have slope (r : ℝ) (hr : r ∈ Ioo (0:ℝ) T) :
      DifferentiableAt ℝ f r ∧ deriv f r ≤ 0 := by
    obtain ⟨d, hd, bound⟩ := transit_deriv cut r hr
    have db : HasDerivAt (logBudget z) (logSize z r ^ 2) r :=
      intervalIntegral.integral_hasDerivAt_right
        ((c.mono (Icc_subset_Icc le_rfl hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
        ((c.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
        (c.continuousAt (Icc_mem_nhds hr.1 hr.2))
    have df : HasDerivAt f _ r := hd.mul (db.div_const 2).neg.exp
    refine ⟨df.differentiableAt, ?_⟩
    rw [df.deriv, Pi.neg_apply]
    linarith only [mul_le_mul_of_nonneg_right bound (Real.exp_pos (-(logBudget z r / 2))).le]
  have dec : AntitoneOn f (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) cf
    · rw [interior_Icc]
      exact fun r hr => (slope r hr).1.differentiableWithinAt
    rw [interior_Icc]
    exact fun r hr => (slope r hr).2
  have bound := dec ⟨hs, st.trans ht⟩ ⟨hs.trans st, ht⟩ st
  unfold f at bound
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_assoc,
    ← Real.exp_add, neg_add_eq_sub, ← sub_div] at bound
  exact bound

end PeriodicFlow
