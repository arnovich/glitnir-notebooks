import PeriodicFlow.BandSeed
import PeriodicFlow.BandVariation
import PeriodicFlow.LogCriterion

/-! Regularity is equivalent to summability of squared velocity changes
over successive dyadic refinements. The forward direction uses the
bounded budgets of a smooth interval to get a geometric estimate. -/
namespace PeriodicFlow
open Filter

variable {Z : Spectrum} {T : ℝ} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T)

include cuts data ht

theorem band_distance_summable (reg : LogRegular Z T) :
    Summable (fun i => bandDistance (z (i+1)) (z i) T) := by
  obtain ⟨L,cap⟩ := reg.bounded data ht
  let C := mass Z * Real.exp (L/4) * (4 * Real.exp (L/4))
  have geo := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left C
  apply geo.of_norm_bounded_eventually_nat
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop L]
    with i hi
  have hn : (0:ℝ) < 2^i := by positivity
  have nested : (2:ℝ)^i ≤ 2^(i+1) := pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)
  have bound (j : ℕ) (large : L < 2^j) : logBudget (z j) T ≤ L := by
    rw [← gal_budget_eq data (by positivity) ht.le (cuts j)]
    exact (cap _ large).2
  have low := bound i hi
  have high := bound (i+1) (hi.trans_le nested)
  have cost := band_cost (cuts i) (cuts (i+1)) ht.le
  have growth : 4 * Real.exp (bandCost (z (i+1)) (z i) T / 4) - 3 ≤ 4 * Real.exp (L/4) := by
    have le : bandCost (z (i+1)) (z i) T / 4 ≤ L/4 := by linarith only [low,high,cost]
    linarith only [Real.exp_le_exp.mpr le]
  have seed := (band_seed_bound (cuts i) data hn nested ht.le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right low (by norm_num)))
      (div_nonneg (mass_nonneg _) hn.le))
  rw [Real.norm_of_nonneg (band_distance_nonneg _ _ ht.le)]
  refine (band_distance_bound (cuts i) (cuts (i+1)) ht.le).trans ?_
  refine (mul_le_mul_of_nonneg_left growth (band_seed_nonneg _ _ _ _ ht.le)).trans ?_
  refine (mul_le_mul_of_nonneg_right seed (by positivity : 0 ≤ 4 * Real.exp (L/4))).trans_eq ?_
  unfold C
  rw [div_pow,one_pow]
  ring

theorem band_square_iff :
    LogRegular Z T ↔ Summable (fun i => bandSquare (z (i+1)) (z i) T) := by
  constructor
  · intro reg
    exact Summable.of_nonneg_of_le
      (fun i => intervalIntegral.integral_nonneg ht.le fun _ _ => sq_nonneg _)
      (fun i => band_square_bound (cuts i) (cuts (i+1)) ht.le)
      ((band_distance_summable cuts data ht reg).mul_left 2)
  intro total
  have tail : Summable (fun i => bandSquare (z (i+2)) (z (i+1)) T) :=
    (summable_nat_add_iff 1).mpr total
  apply band_variation_continue cuts data ht
    (C := ∑' i, bandSquare (z (i+2)) (z (i+1)) T)
  intro n
  exact tail.sum_le_tsum (Finset.range n)
    (fun _ _ => intervalIntegral.integral_nonneg ht.le fun _ _ => sq_nonneg _)

end PeriodicFlow
