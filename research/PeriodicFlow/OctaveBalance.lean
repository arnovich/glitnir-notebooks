import PeriodicFlow.BurstExcess
import PeriodicFlow.NeighbourBalance
import PeriodicFlow.TriGap

/-! The squared critical norm on one octave has an exact signed
balance. A pair with both modes in the octave contributes the radial
difference, and a pair crossing either edge contributes the weight
of its retained mode. -/
noncomputable section
namespace PeriodicFlow
open Set

def octaveWeight (R : ℝ) (k : RefGrid) :=
  if R < frequency k ∧ frequency k ≤ 2*R then Real.sqrt (frequency k) else 0

def octaveFlow (N : ℝ) (u : ℝ → Spectrum) (R : ℝ) :=
  triFlow N u (fun k => octaveWeight R k ^ 2)

def octaveDiss (N : ℝ) (u : ℝ → Spectrum) (R : ℝ) :=
  bandDiss N u (octaveWeight R)

theorem octave_stock (N : ℝ) (u : ℝ → Spectrum) (R : ℝ) :
    criticalBand N R (2*R) u = bandStock N u (octaveWeight R) := by
  funext t
  unfold criticalBand bandStock
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : R < frequency k ∧ frequency k ≤ 2*R
  · simp [octaveWeight,h,Real.sq_sqrt (frequency_nonneg k)]
  · simp [octaveWeight,h]

theorem octave_diss_lower (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) {R : ℝ} (hr : 0 < R) :
    R^2*criticalBand N R (2*R) u t ≤ octaveDiss N u R t := by
  rw [octave_stock]
  unfold bandStock octaveDiss bandDiss
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : R < frequency k ∧ frequency k ≤ 2*R
  · rw [mul_assoc (frequency k ^ 2)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le h.1.le 2) (by positivity)
  · simp [octaveWeight,h]

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t : ℝ}
    (cut : LogCut (2^n) T Z u f)
include cut

theorem octave_flow_cont (R : ℝ) : ContinuousOn (octaveFlow (2^n) u R) (Icc 0 T) :=
  band_flow_cont cut (octaveWeight R)

theorem octave_diss_cont (R : ℝ) : ContinuousOn (octaveDiss (2^n) u R) (Icc 0 T) :=
  band_diss_cont cut (octaveWeight R)

theorem octave_deriv (ht : t ∈ Ioo (0:ℝ) T) (R : ℝ) :
    HasDerivAt (criticalBand (2^n) R (2*R) u)
      (2 * (octaveFlow (2^n) u R t - octaveDiss (2^n) u R t)) t := by
  rw [octave_stock]
  exact band_stock_deriv cut ht (octaveWeight R)

/-- Orient by the weight of the chosen octave. Exchanges in opposite
directions cancel before the signed transfer is integrated. -/
theorem octave_pairs (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (R : ℝ) :
    octaveFlow (2^n) u R t = ∑ k ∈ (log_finite (2^n)).toFinset,
      ∑ q ∈ (log_finite (2^n)).toFinset with octaveWeight R q ^ 2 < octaveWeight R k ^ 2,
        (octaveWeight R k ^ 2 - octaveWeight R q ^ 2) *
          triExchange (velocity frequency (u t)) k q :=
  tri_gap cut data (by positivity) ht (fun k => octaveWeight R k ^ 2)

end PeriodicFlow
