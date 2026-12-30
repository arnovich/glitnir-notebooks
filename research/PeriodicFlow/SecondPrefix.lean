import PeriodicFlow.MomentComparison

/-! All data admit a summable family of prefix discrepancies. The
stopping level is explicit, and the budget reaches it if necessary. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def secondLevel (R : ℝ) (i : ℕ) :=
  4 * Real.log (((2:ℝ)^i)^2 / ((1+2*((i:ℝ)+1))*R)) - 2

variable {T R : ℝ} {Z : Spectrum}

theorem second_prefix_step {i : ℕ} {u f z g : ℝ → Spectrum}
    (low : LogCut (2^i) T Z z g) (high : LogCut (2^(i+1)) T Z u f)
    (data : PhysicalData Z) (ht : 0 ≤ T) (hr : 0 < R)
    (cap : mass (velocity frequency Z) ≤ R) (safe : logBudget z T ≤ secondLevel R i) :
    bandSquare u z T ≤ 1 / (((i:ℝ)+1)*((i:ℝ)+2)) := by
  let c := (i:ℝ)+1
  let r := (1+2*c)*R
  have hc : 0 < c := by unfold c; positivity
  have pos : 0 < r := by unfold r; positivity
  have nn : 0 ≤ logBudget z T :=
    intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
  change logBudget z T ≤ 4 * Real.log (((2:ℝ)^i)^2/r) - 2 at safe
  have large : r < ((2:ℝ)^i)^2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < ((2:ℝ)^i)^2/r)
    exact (one_lt_div pos).mp (by linarith only [h,nn,safe])
  have pass : logBudget z T < logThreshold (((2:ℝ)^i)^2) r :=
    safe.trans_lt (lt_add_of_pos_right _ (by positivity))
  have nested := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ i)
  have cmp := compare_moment low high data ht (by positivity) nested hr cap hc large pass
  have en : 0 ≤ bandSquare u z T :=
    intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
  apply (le_div_iff₀' (by positivity)).mpr
  exact (mul_le_mul_of_nonneg_right (by unfold c; nlinarith :
    ((i:ℝ)+1)*((i:ℝ)+2) ≤ (1+2*c)*c) en).trans cmp.le

private theorem second_stop {i : ℕ} {u f z g : ℝ → Spectrum}
    (low : LogCut (2^i) T Z z g) (high : LogCut (2^(i+1)) T Z u f)
    (data : PhysicalData Z) (ht : 0 ≤ T) (hr : 0 < R) (cap : mass (velocity frequency Z) ≤ R) :
    ∃ t ∈ Icc (0:ℝ) T, logBudget z t = min (logBudget z T) (max 0 (secondLevel R i)) ∧
      bandSquare u z t ≤ 1 / (((i:ℝ)+1)*((i:ℝ)+2)) := by
  have nn : 0 ≤ logBudget z T :=
    intervalIntegral.integral_nonneg ht fun _ _ => sq_nonneg _
  by_cases pos : 0 < secondLevel R i
  · have prim := intervalIntegral.continuousOn_primitive_interval'
      ((low.path.vel.total.pow 2).intervalIntegrable_of_Icc ht (μ := volume)) left_mem_uIcc
    rw [uIcc_of_le ht] at prim
    rw [max_eq_right pos.le]
    obtain ⟨t,mem,hit⟩ := intermediate_value_Icc ht
      (show ContinuousOn (logBudget z) (Icc 0 T) from prim)
      (show min (logBudget z T) (secondLevel R i) ∈ Icc (logBudget z 0) (logBudget z T) from
        ⟨by simpa [logBudget] using le_min nn pos.le, min_le_left _ _⟩)
    exact ⟨t,mem,hit,second_prefix_step (low.shorten mem.2) (high.shorten mem.2)
      data mem.1 hr cap (hit.trans_le (min_le_right _ _))⟩
  rw [max_eq_left (le_of_not_gt pos),min_eq_right nn]
  exact ⟨0,left_mem_Icc.mpr ht,by simp [logBudget],by simp [bandSquare]; positivity⟩

theorem second_prefix {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 ≤ T) (hr : 0 < R) (cap : mass (velocity frequency Z) ≤ R) :
    ∃ s : ℕ → ℝ, (∀ i, s i ∈ Icc (0:ℝ) T ∧
      logBudget (z i) (s i) = min (logBudget (z i) T) (max 0 (secondLevel R i))) ∧
      ∀ n : ℕ, (∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) (s i)) ≤ 1 := by
  choose s mem hit step using fun i => second_stop (cuts i) (cuts (i+1)) data ht hr cap
  refine ⟨s,fun i => ⟨mem i,hit i⟩,fun n => ?_⟩
  have bound (k : ℕ) :
      (∑ i ∈ Finset.range k, bandSquare (z (i+1)) (z i) (s i)) ≤ 1 - 1/((k:ℝ)+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,Nat.cast_succ]
      refine (add_le_add ih (step k)).trans_eq ?_
      field_simp
      ring
  exact (bound n).trans (sub_le_self _ (by positivity))

end PeriodicFlow
