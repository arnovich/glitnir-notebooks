import PeriodicFlow.CriticalPersistence
import PeriodicFlow.NeighbourRamp

/-! Any failure of the unit limit forces a clipped radial stock of
order P for at least half of each window along an infinite subsequence. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

/-- The same positive constants work at all the selected cutoffs. -/
theorem first_ramp_spike (rule : CubicBarrier)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ ∃ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      0 < P ∧ P⁻¹ ^ 2 ≤ firstObstruction Z ∧
        P⁻¹ ^ 2 / 2 ≤ volume.real {s : ℝ |
          s ∈ Icc (firstObstruction Z - P⁻¹ ^ 2) (firstObstruction Z) ∧
          c * P ≤ bandStock (2^n) (u n) (bandRamp (a * Real.sqrt P) (b * P)) s} := by
  obtain ⟨c,hc,often⟩ := first_joint_window cuts data ht fail rule bad
  have hm := mass_nonneg Z
  obtain ⟨a,b,ha,hb,edges⟩ := critical_band_edges hc (show 0 ≤ 2 * mass Z by positivity)
  have last := (first_obstruction_spec cuts data ht fail).2.1
  refine ⟨a,2*b,c/4,ha,by positivity,by positivity,often.mono ?_⟩
  rintro n ⟨pos,fit,many⟩
  let P := farDrain (2^n) (u n) (firstObstruction Z)
  have pos' : 0 < P := pos
  refine ⟨pos,fit,many.trans (measureReal_mono ?_ ?_)⟩
  · rintro s ⟨mem,floor,cap⟩
    refine ⟨mem,?_⟩
    have hs := (sub_nonneg.mpr fit).trans mem.1
    have split := band_ramp_split ((cuts n).shorten last) data ⟨hs,mem.2⟩
      (show 0 ≤ a * Real.sqrt P by positivity) (show 0 < (2*b)*P by positivity)
    have low : 2 * (a * Real.sqrt P)^2 * mass Z^2 ≤ (a * Real.sqrt P)^2 * (2 * mass Z)^2 := by
      linarith only [sq_nonneg (a * Real.sqrt P * mass Z)]
    have cost := persistent_band_cost pos' hb edges floor cap
      (split.trans (add_le_add (add_le_add low le_rfl) le_rfl))
    linarith only [cost]
  · refine ne_of_lt (lt_of_le_of_lt (measure_mono ?_)
      (measure_Icc_lt_top (a := firstObstruction Z - P⁻¹ ^ 2) (b := firstObstruction Z)))
    exact fun _ h => h.1

end PeriodicFlow
