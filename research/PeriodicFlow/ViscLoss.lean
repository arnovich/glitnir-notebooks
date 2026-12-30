import PeriodicFlow.RefinementCriterion

/-! Galerkin dissipation in velocity coordinates. Twice the accumulated
dissipation is the kinetic energy lost on the interval. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

variable {N K T s t : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

def viscRate (N : ℝ) (z : ℝ → Spectrum) (r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset, frequency k ^ 2 * ‖velocity frequency (z r) k‖ ^ 2

def viscLoss (N : ℝ) (z : ℝ → Spectrum) (t : ℝ) :=
  ∫ r in (0:ℝ)..t, viscRate N z r

theorem visc_squares (S : Finset RefGrid) {V : Spectrum} (sum : Summable fun k => ‖V k‖) :
    ∑ k ∈ S, ‖V k‖^2 ≤ mass V ^ 2 := by
  have cap : ∑ k ∈ S, ‖V k‖ ≤ mass V := sum.sum_le_tsum S (fun _ _ => norm_nonneg _)
  rw [sq (mass V)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cap (mass_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left ((Finset.single_le_sum (f := fun p => ‖V p‖)
    (fun _ _ => norm_nonneg _) hk).trans cap) (norm_nonneg _)

theorem visc_rate_cont (cut : LogCut N T Z z g) :
    ContinuousOn (viscRate N z) (Icc 0 T) :=
  continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((cut.path.vel.cont k).norm.pow 2)

theorem visc_loss_eq (cut : LogCut N T Z z g) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    viscLoss N z t - viscLoss N z s = ∫ r in s..t, viscRate N z r := by
  have c := visc_rate_cont cut
  exact intervalIntegral.integral_interval_sub_left
    ((c.mono (Icc_subset_Icc le_rfl ht)).intervalIntegrable_of_Icc (hs.trans st))
    ((c.mono (Icc_subset_Icc le_rfl (st.trans ht))).intervalIntegrable_of_Icc hs)

theorem visc_loss_mono (cut : LogCut N T Z z g) (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T) :
    viscLoss N z s ≤ viscLoss N z t := by
  rw [← sub_nonneg, visc_loss_eq cut hs st ht]
  exact intervalIntegral.integral_nonneg st fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem visc_loss_bound (cut : LogCut N T Z z g) (data : PhysicalData Z) (hn : 0 < N)
    (ht : t ∈ Icc (0:ℝ) T) : 2 * viscLoss N z t ≤ mass Z ^ 2 := by
  have cap : logKinetic N Z ≤ mass Z ^ 2 := visc_squares _ (by simpa using data.rapid 0)
  rw [← cut.energy_eq data hn t ht] at cap
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans cap

theorem visc_rate_nonneg (N : ℝ) (z : ℝ → Spectrum) (r : ℝ) : 0 ≤ viscRate N z r :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)

end PeriodicFlow
