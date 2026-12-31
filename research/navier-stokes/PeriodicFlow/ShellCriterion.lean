import PeriodicFlow.ShellFlow
import PeriodicFlow.Extension

/-! A sufficient condition for global existence with a finite shell reference. -/
namespace PeriodicFlow

theorem series_add {u v : Spectrum} (hu : Summable fun k => ‖u k‖)
    (hv : Summable fun k => ‖v k‖) : field (u + v) = field u + field v := by
  funext x
  simp only [field, Pi.add_apply, smul_add]
  exact (field_series hu x).tsum_add (field_series hv x)

variable {N : ℕ}

/-- The exponential criterion can also be used directly, with real interaction bounds. -/
theorem shell_no_blowup {a : Fin N → Spectrum} {d L : Fin N → ℝ}
    {B : Fin N → Fin N → ℝ} {w : Wind} {x : ℝ}
    (hd : ∀ i, 0 < d i) (da : ∀ i, PhysicalData (a i)) (sa : OnShell d a)
    (ml : ∀ i, mass (a i) ≤ L i)
    (mb : ∀ i j, mass (bilinear refDirection (a i) (a j)) ≤ B i j)
    (hw : SpatialPerturbation x w) (ok : shellSeed d B x * Real.exp (shellCost d L) < 1) :
    NoBlowup (field (∑ i, a i) + w) := by
  have decay := coefficient_rapid hw.toSmoothWind
  have data : Perturbation x (coefficient w) :=
    ⟨decay, coefficient_real hw, coefficient_div hw, coefficient_mean hw, hw.small⟩
  have sw : Summable fun k => ‖coefficient w k‖ := by
    simpa only [pow_zero, one_mul] using decay 0
  have ss : Summable fun k => ‖(∑ i, a i) k‖ := by
    simpa only [pow_zero, one_mul] using (physical_data_sum da).rapid 0
  obtain ⟨u, hu⟩ := shell_flow hd da sa ml mb data ok
  apply realize_flow hu
  rw [flowField, hu.initial, zero_add, series_add ss sw, coefficient_inversion hw.toSmoothWind sw]

end PeriodicFlow
