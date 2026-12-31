import PeriodicFlow.FarPair
import PeriodicFlow.TriGap

/-! The retained work uses only pairs with a large input frequency and
large radial separation. The energy identity controls the absolute cost
of all omitted terms while the retained terms keep their signs. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped InnerProductSpace

def farFlow (N : ℝ) (z : ℝ → Spectrum) (h r : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset,
    ∑ q ∈ (log_finite N).toFinset with h < frequency q ∧ h < frequency k - frequency q,
      (frequency k ^ 2 - frequency q ^ 2) * triExchange (velocity frequency (z r)) k q

variable {n : ℕ} {N T t h : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem far_cont (cut : LogCut N T Z z g) (h : ℝ) :
    ContinuousOn (farFlow N z h) (Icc 0 T) := by
  let v := fun r => velocity frequency (z r)
  have c (k : RefGrid) : ContinuousOn (fun r => v r k) (Icc 0 T) := cut.path.vel.cont k
  refine continuousOn_finsetSum _ fun k _ => continuousOn_finsetSum _ fun q _ => ?_
  have work : ContinuousOn (fun r => Complex.I * ⟪refVector k, v r (k-q)⟫_ℂ *
      ⟪v r k, v r q⟫_ℂ) (Icc 0 T) :=
    (continuousOn_const.mul (continuousOn_const.inner (c (k-q)))).mul ((c k).inner (c q))
  exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn work).neg

theorem far_rate_scaled {δ : ℝ} (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 ≤ h) (hd : 0 < δ) :
    δ * (2 * (residenceTransfer (2^n) z t - residenceViscosity (2^n) z t)) +
      δ*(2-δ) * residenceViscosity (2^n) z t ≤
      2*δ * farFlow (2^n) z h t + 4*h^2*mass Z^2 * logSize z t ^ 2 := by
  let S := (log_finite (2^n)).toFinset
  let v := velocity frequency (z t)
  let C := fun k => ∑ q ∈ S, ‖v (k-q)‖ * ‖v q‖
  let Y := fun k => (2*h * frequency k^2 * ‖v k‖) * C k
  have work : residenceTransfer (2^n) z t ≤ farFlow (2^n) z h t + ∑ k ∈ S, Y k := by
    change triFlow (2^n) z (fun k => frequency k ^ 2) t ≤ _
    rw [tri_gap cut data (by positivity) ht, farFlow, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold Y C
    rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun q _ => far_pair (cut.physical data (by positivity) t ht) hh k q
  have energy : (∑ k ∈ S, ‖v k‖^2) ≤ mass Z^2 := by
    have cap : logKinetic (2^n) Z ≤ mass Z^2 := visc_squares _ (by simpa using data.rapid 0)
    rw [← cut.energy_eq data (by positivity) t ht] at cap
    exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
      (intervalIntegral.integral_nonneg ht.1 fun r _ => visc_rate_nonneg _ _ _))).trans cap
  have conv : (∑ k ∈ S, C k ^ 2) ≤ logSize z t ^ 2 * mass Z^2 :=
    (far_convolution S (cut.path.vel.series t ht)).trans
      (mul_le_mul_of_nonneg_left energy (sq_nonneg _))
  have cost : 2*δ * (∑ k ∈ S, Y k) ≤ δ^2 * residenceViscosity (2^n) z t +
      4*h^2 * (∑ k ∈ S, C k ^ 2) := by
    unfold residenceViscosity
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    change 2*δ * (2*h * frequency k^2 * ‖v k‖ * C k) ≤
      δ^2 * (frequency k ^ 4 * ‖v k‖^2) + 4*h^2 * C k^2
    linarith only [sq_nonneg (δ*(frequency k^2 * ‖v k‖) - 2*h * C k)]
  linarith only [mul_le_mul_of_nonneg_left work hd.le,cost,mul_le_mul_of_nonneg_left conv (show 0 ≤ 4*h^2 by positivity)]

theorem far_rate (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (hh : 0 ≤ h) :
    2 * (residenceTransfer (2^n) z t - residenceViscosity (2^n) z t) +
      residenceViscosity (2^n) z t ≤
      2 * farFlow (2^n) z h t + 4*h^2*mass Z^2 * logSize z t ^ 2 := by
  simpa [show (2:ℝ)-1 = 1 by norm_num] using far_rate_scaled cut data ht hh (show (0:ℝ) < 1 by norm_num)

end PeriodicFlow
