import PeriodicFlow.ErrorBounds
import PeriodicFlow.Globalize
import PeriodicFlow.Glue
import PeriodicFlow.Normalize
import PeriodicFlow.Picard
import PeriodicFlow.Characters

/-! Local solutions from rapidly decreasing Fourier data. -/

noncomputable section
namespace PeriodicFlow

def frequency (k : RefGrid) := ‖refVector k‖

theorem lattice_gap (k : RefGrid) (hk : k ≠ 0) : 1 ≤ ‖refVector k‖ := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  refine le_trans ?_ (PiLp.norm_apply_le (refVector k) i)
  change 1 ≤ ‖(k i : ℂ)‖
  rw [Complex.norm_intCast, ← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hi

theorem frequency_nonneg (k : RefGrid) : 0 ≤ frequency k := norm_nonneg _
theorem frequency_zero : frequency 0 = 0 := (ref_length_zero _).mpr rfl

theorem launch (x : RefGrid → RefSpace) (D : ℝ) (hx : Rapid frequency x) (hd : 0 < D)
    (small : Real.sqrt D * (mass (velocity frequency x) + 1) ≤ 1 / 8) :
    ∃ u, Segment refDirection frequency D u ∧ u 0 = x := by
  have ha : Summable fun k => ‖velocity frequency x k‖ := by
    simpa only [pow_zero, one_mul] using (hx.velocities frequency_nonneg) 0
  obtain ⟨a, reg, fix⟩ := local_fixed_point refDirection frequency (velocity frequency x)
    D ref_direction_unit frequency_nonneg hd.le ha small
  exact segment_of_mild refDirection frequency x D a ref_direction_unit frequency_zero
    lattice_gap ref_length_add hd.le hx reg fix

end PeriodicFlow
