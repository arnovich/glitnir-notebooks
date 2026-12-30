import PeriodicFlow.ResidualAmplitude
import PeriodicFlow.TerminalFlow

/-! A validated path can establish existence over its whole time interval.
If the endpoint lies in the small-data region, the solution is global. -/
namespace PeriodicFlow
open Set

variable {T x C D : ℝ} {a : Spectrum} {z g : ℝ → Spectrum}

/-- Construct the comparison evolution, with no prior assumption on its lifetime. -/
theorem residual_exists (ha : Rapid frequency a) (hT : 0 ≤ T) (hz : ResidualPath T z g)
    (init : mass (a - z 0) ≤ x)
    (cost : (∫ s in (0:ℝ)..T, mass (velocity frequency (z s)) ^ 2 / 2) ≤ C)
    (budget : (∫ s in (0:ℝ)..T, mass (residualDefect (z s) (g s))) ≤ D)
    (ok : (x+D) * Real.exp C < 1) :
    ∃ u, Segment refDirection frequency T u ∧ u 0 = a ∧
      ∀ t ∈ Icc (0:ℝ) T, mass (u t - z t) ≤ (x+D) * Real.exp C := by
  obtain ⟨u,seg,start⟩ := finite_restart ha hT
    (residual_amplitude hT hz init cost budget ok)
  rw [← start] at init
  exact ⟨u, seg, start, residual_error_of_cost
    (seg.evolution ref_direction_unit frequency_nonneg ref_length_add) hz init cost budget ok⟩

theorem terminal_mass {b : Spectrum} {y : ℝ}
    (sa : Summable fun k => ‖a k‖) (sb : Summable fun k => ‖b k‖)
    (err : mass (a - b) ≤ y) (small : y + mass b < 1) : mass a < 1 := by
  have diff : Summable fun k => ‖(a - b) k‖ := (sa.of_norm.sub sb.of_norm).norm
  have bound := (mass_add _ _ diff sb).2
  rw [sub_add_cancel] at bound
  exact (bound.trans (add_le_add_left err _)).trans_lt small

/-- This criterion uses the comparison path only up to the handoff time. -/
theorem residual_no_blowup (data : PhysicalData a) (hT : 0 < T) (hz : ResidualPath T z g)
    (init : mass (inverseWeight a - z 0) ≤ x)
    (cost : (∫ s in (0:ℝ)..T, mass (velocity frequency (z s)) ^ 2 / 2) ≤ C)
    (budget : (∫ s in (0:ℝ)..T, mass (residualDefect (z s) (g s))) ≤ D)
    (small : (x+D) * Real.exp C + mass (z T) < 1) : NoBlowup (field a) := by
  have normed : PhysicalData (inverseWeight a) := inverse_data (x := mass (inverseWeight a))
    ⟨data.rapid, data.real, data.div, data.mean, le_rfl⟩
  have ok := (le_add_of_nonneg_right (mass_nonneg _)).trans_lt small
  obtain ⟨u,seg,start,b⟩ := residual_exists normed.rapid hT.le hz init cost budget ok
  have ht := right_mem_Icc.mpr hT.le
  have last := terminal_mass (seg.smooth.base.series T ht) (hz.reg.series T ht) (b T ht) small
  obtain ⟨U,hu⟩ := terminal_flow data hT seg start last
  obtain ⟨v,p,sol,_⟩ := terminal_solution data hu
  exact ⟨v,p,sol⟩

end PeriodicFlow
