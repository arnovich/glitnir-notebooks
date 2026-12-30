import PeriodicFlow.BandChain
import PeriodicFlow.BandScale
import PeriodicFlow.BandSquare

/-! Sum the squared differences between independently evolved solutions.
Noncontinuation forces the sum to grow at least logarithmically in the
number of doublings, even if individual differences tend to zero. -/
namespace PeriodicFlow
open Filter

variable {Z : Spectrum} {T : ℝ} {z g : ℕ → ℝ → Spectrum}

theorem band_square_chain {N : ℕ → ℝ} (cuts : ∀ i, LogCut (N i) T Z (z i) (g i))
    (nested : Monotone N) (data : PhysicalData Z) (ht : 0 ≤ T)
    (small : mass (inverseWeight Z) ≤ 1/2) (n : ℕ) :
    (∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) T) ≤ 5/12 := by
  have cmp := Finset.sum_le_sum (s := Finset.range n)
    (fun i _ => band_square_bound (cuts i) (cuts (i+1)) ht)
  rw [← Finset.mul_sum] at cmp
  linarith only [cmp,band_chain cuts nested data ht small n]

variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T)

include cuts data ht

theorem band_variation_obstruction (fail : ¬ LogRegular Z T) (n : ℕ) :
    Real.log 2 * (Real.log ((n:ℝ)+2) - Real.log 2) ≤
      (∑ i ∈ Finset.range n, bandSquare (z (i+2)) (z (i+1)) T) +
        (Real.log (mass Z + 1) + 1/2) + logBudget (z 1) T / 2 := by
  let R := mass Z + 1
  have hr : 1 ≤ R := le_add_of_nonneg_left (mass_nonneg _)
  have pos := zero_lt_one.trans_le hr
  have nn (i : ℕ) : 0 ≤ logBudget (z i) T :=
    intervalIntegral.integral_nonneg ht.le fun s _ => sq_nonneg _
  refine band_scale (B := fun i => logBudget (z i) T)
    (E := fun i => bandSquare (z (i+1)) (z i) T) (Real.log_nonneg (by norm_num))
    (add_nonneg (Real.log_nonneg hr) (by norm_num)) nn
    (fun _ => intervalIntegral.integral_nonneg ht.le fun s _ => sq_nonneg _) ?_ ?_ n
  · intro i
    by_cases large : R < 2^i
    · have h := (cuts i).obstruction data ht pos (le_add_of_nonneg_right zero_le_one) large fail
      unfold logThreshold at h
      rw [Real.log_div (by positivity) pos.ne',Real.log_pow] at h
      linarith only [h,show 0 ≤ 2*R/2^i by positivity]
    have cmp := Real.log_le_log (by positivity) (le_of_not_gt large)
    rw [Real.log_pow] at cmp
    linarith only [cmp,nn i]
  intro i hi
  exact band_square_step (cuts i) (cuts (i+1)) ht.le (by positivity)

theorem band_variation_continue {C : ℝ}
    (bounded : ∀ n : ℕ, (∑ i ∈ Finset.range n, bandSquare (z (i+2)) (z (i+1)) T) ≤ C) :
    LogRegular Z T := by
  by_contra fail
  let a := Real.log 2
  have ha : 0 < a := Real.log_pos (by norm_num)
  let d := C + (Real.log (mass Z + 1) + 1/2) + logBudget (z 1) T / 2
  have growth := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n,large,pos⟩ := ((growth.eventually_gt_atTop (d/a + a)).and
    (eventually_gt_atTop (0:ℕ))).exists
  have cmp : Real.log (n:ℝ) ≤ Real.log ((n:ℝ)+2) := Real.log_le_log (by positivity) (by linarith)
  change d/a + a < Real.log (n:ℝ) at large
  have bound := (div_lt_iff₀ ha).mp (lt_sub_iff_add_lt.mpr large)
  unfold d a at bound
  linarith only [band_variation_obstruction cuts data ht fail n,bounded n,bound,
    mul_le_mul_of_nonneg_left cmp ha.le]

end PeriodicFlow
