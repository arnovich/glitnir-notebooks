import PeriodicFlow.PeakClose
import PeriodicFlow.PeakIndex
import PeriodicFlow.PeakWindow

/-! A fine budget that grows past twice the comparison cap must reach
the peak before spending that budget. Transfer the gain on the final
ascent to the upper comparison cutoff and bound the lower one directly. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

private theorem peak_prefix {Z : Spectrum} {u f : ℝ → Spectrum} {N s t : ℝ}
    (cut : LogCut N t Z u f) (hs : 0 ≤ s) (st : s ≤ t) :
    logBudget u s ≤ logBudget u t :=
  intervalIntegral.integral_mono_interval le_rfl hs st
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((cut.path.vel.total.pow 2).intervalIntegrable_of_Icc (hs.trans st))

/-- Select an interval where the fine trajectory spends a definite budget
while the lower comparison trajectory stays below half its amplitude. -/
theorem peak_select {Z : Spectrum} {T : ℝ} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i)) (data : PhysicalData Z) (ht : 0 < T)
    {D : ℕ} (hd : 6 ≤ D) {A : ℝ} (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, (D+1)*(k+1) ≤ n →
      2*A*((k:ℝ)+1) < logBudget (z n) T →
      logBudget (z ((D-1)*(k+1))) T ≤ A*((k:ℝ)+1) →
      logBudget (z ((D+1)*(k+1))) T ≤ A*((k:ℝ)+1) →
      ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ T ∧
        (∀ r ∈ Icc (0:ℝ) t, logSize (z n) r ≤ 2^(D*(k+1))) ∧
        2^(D*k) < logSize (z n) s ∧
        2*((D:ℝ)-1) ≤ logBudget (z n) t - logBudget (z n) s ∧
        logBudget (z n) t - logBudget (z n) s - 2 ≤
          logBudget (z ((D+1)*(k+1))) t - logBudget (z ((D+1)*(k+1))) s ∧
        (∀ r ∈ Icc s t, 2 * logSize (z ((D-1)*(k+1))) r ≤ logSize (z n) r) := by
  have grow := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (1/A)
  have late := (tendsto_add_atTop_nat 1).eventually (peak_close data D ha)
  filter_upwards [late,peak_low hd (mass_nonneg Z) ha,grow] with k close low big
  intro n hn high left right
  have one : 1 < A*((k:ℝ)+1) := by
    rw [div_lt_iff₀ ha] at big
    linarith only [big,ha]
  have compare (t : ℝ) (mem : t ∈ Icc (0:ℝ) T)
      (cost : logBudget (z n) t ≤ 2*A*((k:ℝ)+1))
      (cap : ∀ r ∈ Icc (0:ℝ) t, logSize (z n) r ≤ 2^(D*(k+1))) :
      |logBudget (z ((D+1)*(k+1))) t - logBudget (z n) t| < 1 :=
    close hn ((cuts n).shorten mem.2) ((cuts ((D+1)*(k+1))).shorten mem.2) mem.1
      (by rwa [Nat.cast_succ]) cap
  have hit (t : ℝ) (mem : t ∈ Icc (0:ℝ) T) (eq : logBudget (z n) t = 2*A*((k:ℝ)+1)) :
      ¬ ∀ r ∈ Icc (0:ℝ) t, logSize (z n) r ≤ 2^(D*(k+1)) := by
    intro cap
    have budget := (peak_prefix (cuts ((D+1)*(k+1))) mem.1 mem.2).trans right
    linarith only [one,eq,budget,(abs_lt.mp (compare t mem eq.le cap)).1]
  have start : mass Z < 2 * 2^(D*k) := by
    have le : mass Z ≤ 2^(D*k) := (le_add_of_nonneg_right (by positivity)).trans low
    linarith only [le, show (0:ℝ) < 2^(D*k) by positivity]
  have wide : 2 * (2:ℝ)^(D*k) < 2^(D*(k+1)) := by
    rw [mul_comm,← pow_succ,Nat.mul_succ]
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  obtain ⟨s,t,hs,st,htT,cost,cap,floor,_,gain⟩ :=
    peak_window (cuts n) data (by positivity) ht.le start wide high hit (by positivity)
  have endGap := abs_lt.mp (compare t ⟨hs.trans st, htT⟩ cost cap)
  have startGap := abs_lt.mp (compare s ⟨hs,st.trans htT⟩
    ((peak_prefix ((cuts n).shorten htT) hs st).trans cost)
    (fun r hr => cap r (Icc_subset_Icc le_rfl st hr)))
  refine ⟨s,t,hs,st,htT,cap,?_,(peak_ratio hd k).trans gain,?_,?_⟩
  · have lower := floor s (left_mem_Icc.mpr st)
    linarith only [lower,show (0:ℝ) < 2^(D*k) by positivity]
  · linarith only [endGap.1,startGap.2]
  intro r hr
  have time := hs.trans hr.1
  have before := hr.2.trans htT
  have small := (peak_prefix (cuts ((D-1)*(k+1))) time before).trans left
  have size := peak_mass ((cuts ((D-1)*(k+1))).shorten before) data (by positivity) time
  have bound := size.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_left small (by positivity))).trans low)
  exact (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans (floor r hr)

end PeriodicFlow
