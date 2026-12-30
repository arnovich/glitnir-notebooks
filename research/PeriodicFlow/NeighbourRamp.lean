import PeriodicFlow.CriticalBand
import PeriodicFlow.NeighbourDefs
import PeriodicFlow.TransitGrowth

/-! A radial ramp that is zero up to L and flat beyond H. Its squared
weight controls the critical mass on (2L,H] at every time. -/
noncomputable section
namespace PeriodicFlow
open Set

def bandRamp (L H : ℝ) (k : RefGrid) :=
  min (max (frequency k - L) 0) (max (H-L) 0)

theorem band_ramp_weight (L H : ℝ) : BandWeight (bandRamp L H) := by
  constructor
  · intro k
    exact le_min (le_max_right _ _) (le_max_right _ _)
  · intro q k le
    unfold bandRamp
    exact min_le_min (max_le_max (sub_le_sub_right le L) le_rfl) le_rfl
  · intro q k le
    unfold bandRamp
    by_cases cap : max (frequency q - L) 0 ≤ max (H-L) 0
    · rw [min_eq_left cap, sub_le_iff_le_add]
      refine (min_le_left _ _).trans (max_le ?_ ?_)
      · linarith only [le_max_left (frequency q - L) 0]
      · exact add_nonneg (sub_nonneg.mpr le) (le_max_right _ _)
    · rw [min_eq_right (le_of_not_ge cap)]
      exact (sub_nonpos.mpr (min_le_right _ _)).trans (sub_nonneg.mpr le)

theorem band_ramp_cap {L : ℝ} (hl : 0 ≤ L) (H : ℝ) (k : RefGrid) :
    bandRamp L H k ≤ frequency k :=
  (min_le_left _ _).trans (max_le (sub_le_self _ hl) (frequency_nonneg _))

/-- The factor 2 allows frequencies arbitrarily close to the lower edge. -/
theorem band_ramp_stock (N : ℝ) (u : ℝ → Spectrum) {L : ℝ} (hl : 0 ≤ L) (H t : ℝ) :
    L * criticalBand N (2*L) H u t ≤ 2 * bandStock N u (bandRamp L H) t := by
  unfold criticalBand bandStock
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases mem : 2*L < frequency k ∧ frequency k ≤ H
  · rw [ite_eq_left mem, ← mul_assoc, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have low : 0 ≤ frequency k - L := by linarith only [hl,mem.1]
    rw [bandRamp, max_eq_left low, min_eq_left ((sub_le_sub_right mem.2 L).trans (le_max_left _ _))]
    linarith only [mul_nonneg (sub_nonneg.mpr mem.1.le)
      (show 0 ≤ 2*frequency k - L by linarith only [hl,mem.1])]
  · rw [ite_eq_right mem, mul_zero]
    positivity

theorem band_ramp_initial {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) {L : ℝ} (hl : 0 ≤ L) (H : ℝ) :
    bandStock (2^n) u (bandRamp L H) 0 ≤ mass (velocity frequency Z) ^ 2 := by
  refine le_trans ?_ (transit_initial cut data)
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact pow_le_pow_left₀ ((band_ramp_weight L H).nonneg k) (band_ramp_cap hl H k) 2

private theorem ramp_mode (k : RefGrid) {a L H : ℝ} (hl : 0 ≤ L) (hh : 0 < H) :
    frequency k^2 * a^2 ≤ 2*L^2 * a^2 + 2 * (bandRamp L H k ^ 2 * a^2) +
      frequency k ^ 4 * a^2 / H^2 := by
  by_cases inside : frequency k ≤ H
  · have low : frequency k - L ≤ bandRamp L H k :=
      le_min (le_max_left _ _) ((sub_le_sub_right inside L).trans (le_max_left _ _))
    have cap : frequency k ≤ bandRamp L H k + L := sub_le_iff_le_add.mp low
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [← mul_assoc 2, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have cmp := (sq_le_sq₀ (frequency_nonneg k)
      (add_nonneg ((band_ramp_weight L H).nonneg k) hl)).mpr cap
    linarith only [cmp, sq_nonneg (bandRamp L H k - L)]
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ frequency k^2 * a^2 * frequency k^2 := by gcongr; exact (lt_of_not_ge inside).le
      _ = _ := by ring

/-- At every time the stock accounts for all enstrophy beyond the low
energy allowance and the palinstrophy tail. -/
theorem band_ramp_split {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t L H : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)
    (hl : 0 ≤ L) (hh : 0 < H) :
    viscRate (2^n) u t ≤ 2*L^2*mass Z^2 + 2 * bandStock (2^n) u (bandRamp L H) t +
      residenceViscosity (2^n) u t / H^2 := by
  have cap : logKinetic (2^n) Z ≤ mass Z^2 := visc_squares _ (by simpa using data.rapid 0)
  have e := (cut.decay data (by positivity) t ht).trans cap
  refine le_trans ?_ (add_le_add (add_le_add (mul_le_mul_of_nonneg_left e
    (show 0 ≤ 2*L^2 by positivity)) le_rfl) le_rfl)
  unfold viscRate bandStock logKinetic residenceViscosity
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => ramp_mode k hl hh

end PeriodicFlow
