import PeriodicFlow.TriadPacking

/-! The critical half-derivative energy on a prefix. A single time
interval pays once for all the low-frequency dissipation. -/
noncomputable section
namespace PeriodicFlow
open Set

def packWeight (K : ℝ) (k : RefGrid) :=
  if 0 < frequency k ∧ frequency k ≤ K then Real.sqrt (frequency k) else 0

def packDiss (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) :=
  ∑ k ∈ (log_finite N).toFinset, frequency k ^ 3 * ‖velocity frequency (u t) k‖ ^ 2

theorem pack_stock_bound (N : ℝ) (u : ℝ → Spectrum) (t K : ℝ) :
    0 ≤ bandStock N u (packWeight K) t ∧ bandStock N u (packWeight K) t ≤ viscRate N u t := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => by positivity
  unfold bandStock viscRate
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold packWeight
  split
  · rename_i h
    have one : 1 ≤ frequency k := lattice_gap k (fun e => h.1.ne' ((ref_length_zero k).mpr e))
    rw [Real.sq_sqrt h.1.le]
    exact le_self_pow₀ one (by norm_num)
  simp [sq_nonneg]

theorem pack_diss_split (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) (K : ℝ) :
    bandDiss N u (packWeight K) t ≤ packDiss N u t ∧
    K * (packDiss N u t - bandDiss N u (packWeight K) t) ≤ residenceViscosity N u t := by
  unfold packDiss bandDiss residenceViscosity
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    have h := frequency_nonneg k
    unfold packWeight
    split
    · rw [Real.sq_sqrt h]
      exact le_of_eq (by ring)
    rw [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
    positivity
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have h := frequency_nonneg k
  by_cases high : K < frequency k
  · have off : packWeight K k = 0 := ite_eq_right (fun m => high.not_ge m.2)
    rw [off,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,sub_zero]
    exact (mul_le_mul_of_nonneg_right high.le (by positivity)).trans_eq (by ring)
  by_cases zero : frequency k = 0
  · simp [zero]
  simp only [packWeight,lt_of_le_of_ne h (Ne.symm zero),not_lt.mp high,and_self,
    ite_true,Real.sq_sqrt h]
  rw [show frequency k^2*frequency k = frequency k^3 by ring,sub_self,mul_zero]
  positivity

theorem pack_prefix_input {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t : ℝ}
    (rule : TriadAbsorbRule) (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (ht : t ∈ Icc (0:ℝ) T) (K : ℝ) :
    2 * triFlow (2^n) u (fun k => packWeight K k ^ 2) t ≤
      bandDiss (2^n) u (packWeight K) t + triadPrefix (2^n) u K t := by
  have phys := cut.physical data (by positivity) t ht
  have off (k : RefGrid) (hk : k ∉ (log_finite (2^n)).toFinset) :
      velocity frequency (u t) k = 0 := by
    have above : (2:ℝ)^n < frequency k :=
      lt_of_not_ge (fun h => hk ((log_finite _).mem_toFinset.mpr h))
    simp [velocity, cut.support t ht k above]
  unfold triFlow bandDiss triadPrefix
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases h : 0 < frequency k ∧ frequency k ≤ K
  · simp only [packWeight,ite_eq_left h,Real.sq_sqrt h.1.le]
    have point := rule (frequency k) _ _ _ h.1 (triad_input_row phys off k)
    linarith only [point]
  simp [packWeight,h]

end PeriodicFlow
