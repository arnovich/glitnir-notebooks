import PeriodicFlow.BandCriterion
import PeriodicFlow.SecondGrowth
import PeriodicFlow.SecondPrefix

/-! Separating the unconditionally bounded contribution leaves only
the discrepancies after the resolution-dependent stopping times. -/
noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory

def secondTail (z : ℕ → ℝ → Spectrum) (s : ℕ → ℝ) (T : ℝ) (i : ℕ) :=
  bandSquare (z (i+1)) (z i) T - bandSquare (z (i+1)) (z i) (s i)

variable {T R b : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))

include cuts

theorem second_tail_integral {s : ℕ → ℝ} (i : ℕ) (mem : s i ∈ Icc (0:ℝ) T) :
    secondTail z s T i = ∫ t in s i..T,
      mass (velocity frequency (z (i+1) t - z i t)) ^ 2 := by
  have cv := (band_velocity (cuts i) (cuts (i+1))).total.pow 2
  exact intervalIntegral.integral_interval_sub_left
    (cv.intervalIntegrable_of_Icc (mem.1.trans mem.2))
    ((cv.mono (Icc_subset_Icc le_rfl mem.2)).intervalIntegrable_of_Icc mem.1)

variable (data : PhysicalData Z) (ht : 0 < T)
include data ht

theorem second_tail_iff (hr : 0 < R) (cap : mass (velocity frequency Z) ≤ R) :
    ∃ s : ℕ → ℝ, (∀ i, s i ∈ Icc (0:ℝ) T ∧
      logBudget (z i) (s i) = min (logBudget (z i) T) (max 0 (secondLevel R i))) ∧
      (∀ n : ℕ, (∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) (s i)) ≤ 1) ∧
      (LogRegular Z T ↔ Summable (secondTail z s T)) := by
  obtain ⟨s,mem,bound⟩ := second_prefix cuts data ht.le hr cap
  have front : Summable (fun i => bandSquare (z (i+1)) (z i) (s i)) :=
    summable_of_sum_range_le
      (fun i => intervalIntegral.integral_nonneg (mem i).1.1 fun _ _ => sq_nonneg _) bound
  refine ⟨s,mem,bound,?_⟩
  rw [band_square_iff cuts data ht]
  refine ⟨fun total => total.sub front,fun tail => ?_⟩
  simpa only [secondTail,sub_add_cancel] using tail.add front

/-- A bound along an unbounded subsequence suffices. The prefix bound
is discharged for the times supplied by second_tail_iff. -/
theorem second_tail_continue {s : ℕ → ℝ}
    (bound : ∀ n : ℕ, (∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) (s i)) ≤ 1)
    (small : b < 8 * Real.log 2)
    (rare : ∃ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, secondTail z s T i) ≤
      b * Real.log ((n:ℝ)+2)) : LogRegular Z T := by
  by_contra fail
  have pos : 0 < 8 * Real.log 2 :=
    mul_pos (by norm_num) (Real.log_pos (by norm_num))
  obtain ⟨a,lt,top⟩ := exists_between (max_lt pos small)
  obtain ⟨ha,ba⟩ := max_lt_iff.mp lt
  obtain ⟨C,cost⟩ := second_growth cuts data ht fail ha top
  have growth := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have large := growth.eventually_gt_atTop ((C+1)/(a-b))
  obtain ⟨n,low,high,wide,hn⟩ := (rare.and_eventually (cost.and (large.and
    (eventually_gt_atTop (0:ℕ))))).exists
  change (C+1)/(a-b) < Real.log (n:ℝ) at wide
  have logle := Real.log_le_log (by positivity : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ n+2)
  have excess := (div_lt_iff₀ (sub_pos.mpr ba)).mp (wide.trans_le logle)
  unfold secondTail at low
  rw [Finset.sum_sub_distrib] at low
  linarith only [low,high,excess,bound n]

end PeriodicFlow
