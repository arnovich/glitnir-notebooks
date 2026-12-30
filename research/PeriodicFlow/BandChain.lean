import PeriodicFlow.BudgetComparison
import PeriodicFlow.BandSmall

/-! Each refinement spends part of the same bounded increase in budget.
Telescoping controls the sum of weighted distances between successive
solutions, even if the radii do not grow at a fixed rate. -/
namespace PeriodicFlow

variable {T : ℝ} {Z : Spectrum}

theorem band_step_small {N K : ℝ} {u f z g : ℝ → Spectrum}
    (low : LogCut N T Z z g) (high : LogCut K T Z u f) (nested : N ≤ K)
    (data : PhysicalData Z) (ht : 0 ≤ T) (small : mass (inverseWeight Z) ≤ 1/2) :
    bandDistance u z T ≤ 5/4 * (logBudget u T - logBudget z T) := by
  have cap := add_le_add (band_small high data ht small) (band_small low data ht small)
  have cmp := compare_budget low high nested ht (by norm_num : (0:ℝ) < 3/10)
    (cap.trans (by norm_num))
  linarith only [cmp]

variable {N : ℕ → ℝ} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (N i) T Z (z i) (g i)) (nested : Monotone N)
    (data : PhysicalData Z) (ht : 0 ≤ T) (small : mass (inverseWeight Z) ≤ 1/2)

include cuts nested data ht small

theorem band_chain (n : ℕ) :
    (∑ i ∈ Finset.range n, bandDistance (z (i+1)) (z i) T) ≤ 5/24 := by
  have step (i : ℕ) := band_step_small (cuts i) (cuts (i+1)) (nested (Nat.le_succ i))
    data ht small
  have cmp := Finset.sum_le_sum (s := Finset.range n) (fun i _ => step i)
  rw [← Finset.mul_sum, Finset.sum_range_sub (fun i => logBudget (z i) T)] at cmp
  have start : 0 ≤ logBudget (z 0) T :=
    intervalIntegral.integral_nonneg ht (fun _ _ => sq_nonneg _)
  linarith only [cmp, start, band_small (cuts n) data ht small]

theorem band_chain_summable :
    (Summable fun i => bandDistance (z (i+1)) (z i) T) ∧
    (∑' i, bandDistance (z (i+1)) (z i) T) ≤ 5/24 := by
  have bound := band_chain cuts nested data ht small
  have nn (i : ℕ) := band_distance_nonneg (z (i+1)) (z i) ht
  exact ⟨summable_of_sum_range_le nn bound, Real.tsum_le_of_sum_range_le nn bound⟩

end PeriodicFlow
