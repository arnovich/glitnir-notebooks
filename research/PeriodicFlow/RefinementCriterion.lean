import PeriodicFlow.PeakCollect
import PeriodicFlow.PeakLimit
import PeriodicFlow.SecondTail

/-! If smooth continuation fails, the sum of the squared dyadic changes
eventually exceeds every fixed multiple of the logarithm of the number
of refinements. A subsequence with any finite logarithmic bound suffices. -/
namespace PeriodicFlow
open Filter

private theorem peak_log_top :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+2)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (2:ℝ)
    tendsto_natCast_atTop_atTop)

section
variable {T : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T)

include cuts data ht

theorem peak_superlog (fail : ¬ LogRegular Z T) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * Real.log ((n:ℝ)+2) <
      ∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) T := by
  have mono : Monotone (fun n => secondTotal z n T) := by
    intro m n h
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono h) (fun _ _ _ =>
        intervalIntegral.integral_nonneg ht.le fun _ _ => sq_nonneg _))
  have large := peak_limit mono (peak_collect cuts data ht fail) (A+1)
  filter_upwards [large,peak_log_top.eventually_gt_atTop (logBudget (z 0) T)] with n cost wide
  unfold secondTotal at cost
  linarith only [cost,wide]

theorem peak_iff :
    LogRegular Z T ↔ ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) T) ≤ C * Real.log ((n:ℝ)+2) := by
  constructor
  · intro reg
    have total := (band_square_iff cuts data ht).mp reg
    refine ⟨1,Eventually.frequently ?_⟩
    filter_upwards [peak_log_top.eventually_gt_atTop
      (∑' i, bandSquare (z (i+1)) (z i) T)] with n large
    rw [one_mul]
    exact (total.sum_le_tsum (Finset.range n)
      (fun _ _ => intervalIntegral.integral_nonneg ht.le fun _ _ => sq_nonneg _)).trans large.le
  rintro ⟨C,rare⟩
  by_contra fail
  obtain ⟨_,low,high⟩ := (rare.and_eventually (peak_superlog cuts data ht fail C)).exists
  exact high.not_ge low

theorem peak_tail_continue {s : ℕ → ℝ} {b : ℝ}
    (bound : ∀ n : ℕ, (∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) (s i)) ≤ 1)
    (rare : ∃ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, secondTail z s T i) ≤
      b * Real.log ((n:ℝ)+2)) : LogRegular Z T := by
  by_contra fail
  obtain ⟨n,low,high,wide⟩ := (rare.and_eventually
    ((peak_superlog cuts data ht fail (b+1)).and (peak_log_top.eventually_gt_atTop 1))).exists
  unfold secondTail at low
  rw [Finset.sum_sub_distrib] at low
  linarith only [low,high,wide,bound n]

end

/-- From physical initial data alone, construct the exact paths and a
bounded family of initial intervals. It suffices to control the actual
integrals on the remaining intervals along an unbounded subsequence. -/
theorem peak_stopped {Z : Spectrum} {T : ℝ} (data : PhysicalData Z) (ht : 0 < T) :
    ∃ (z g : ℕ → ℝ → Spectrum) (s : ℕ → ℝ),
      (∀ i : ℕ, LogCut (2^i) T Z (z i) (g i)) ∧
      (∀ i, s i ∈ Set.Icc (0:ℝ) T ∧ logBudget (z i) (s i) =
        min (logBudget (z i) T) (max 0 (secondLevel (mass (velocity frequency Z) + 1) i))) ∧
      (∀ n : ℕ, (∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) (s i)) ≤ 1) ∧
      (LogRegular Z T ↔ ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        (∑ i ∈ Finset.range n, ∫ t in s i..T,
          mass (velocity frequency (z (i+1) t - z i t)) ^ 2) ≤ C * Real.log ((n:ℝ)+2)) := by
  choose z g cuts using fun i : ℕ => log_exists data (by positivity : (0:ℝ) < 2^i) ht.le
  obtain ⟨s,mem,bound,summ⟩ := second_tail_iff cuts data ht
    (add_pos_of_nonneg_of_pos (mass_nonneg _) zero_lt_one) (le_add_of_nonneg_right zero_le_one)
  refine ⟨z,g,s,cuts,mem,bound,?_⟩
  have eq (n : ℕ) : (∑ i ∈ Finset.range n, ∫ t in s i..T,
      mass (velocity frequency (z (i+1) t - z i t)) ^ 2) =
      ∑ i ∈ Finset.range n, secondTail z s T i :=
    Finset.sum_congr rfl fun i _ => (second_tail_integral cuts i (mem i).1).symm
  simp_rw [eq]
  constructor
  · intro reg
    have total := summ.mp reg
    refine ⟨1,Eventually.frequently ?_⟩
    filter_upwards [peak_log_top.eventually_gt_atTop (∑' i, secondTail z s T i)] with n large
    rw [one_mul]
    refine (total.sum_le_tsum (Finset.range n) ?_).trans large.le
    intro i _
    rw [second_tail_integral cuts i (mem i).1]
    exact intervalIntegral.integral_nonneg (mem i).1.2 fun _ _ => sq_nonneg _
  rintro ⟨_,rare⟩
  exact peak_tail_continue cuts data ht bound rare

/-- The outstanding estimate is needed only for a unit time interval.
Exact Galerkin paths are supplied by log_exists, independently of regularity. -/
theorem peak_global_iff :
    (∀ Z, PhysicalData Z → NoBlowup (field Z)) ↔
    ∀ Z, PhysicalData Z → ∀ z g : ℕ → ℝ → Spectrum,
      (∀ i : ℕ, LogCut (2^i) 1 Z (z i) (g i)) →
      ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
        (∑ i ∈ Finset.range n, bandSquare (z (i+1)) (z i) 1) ≤ C * Real.log ((n:ℝ)+2) := by
  rw [log_unit_iff]
  constructor
  · intro all Z data z g cuts
    exact (peak_iff cuts data zero_lt_one).mp
      ((log_characterization data zero_lt_one).mpr (all Z data))
  intro bound Z data
  choose z g cuts using fun i : ℕ => log_exists data (by positivity : (0:ℝ) < 2^i) zero_le_one
  exact (log_characterization data zero_lt_one).mp
    ((peak_iff cuts data zero_lt_one).mpr (bound Z data z g cuts))

end PeriodicFlow
