import PeriodicFlow.CrowdRate
import PeriodicFlow.FanGeometry

/-! Discard weak positive exchanges using the number of possible
lower-frequency inputs to each output k. -/
noncomputable section
namespace PeriodicFlow
open Finset
open scoped Classical

def crowdWeak (α : ℝ) (V : Spectrum) : Fan :=
  fun k q => crowdPositive V k q ∧ fanWork V k q ≤ α * frequency k * ‖V k‖ ^ 2

/-- At each target the lattice count costs at most three powers of the
target radius. The allowed work per input contributes the fourth power. -/
theorem crowd_weak (N : ℝ) (u : ℝ → Spectrum) (t : ℝ) {α : ℝ} (ha : 0 ≤ α) :
    let V := velocity frequency (u t)
    fanAbs N (crowdWeak α V) V ≤ 27 * α * residenceViscosity N u t := by
  intro V
  let S := (log_finite N).toFinset
  rw [fanAbs,residenceViscosity,mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_filter]
  by_cases zero : k = 0
  · subst k
    have off (q : RefGrid) : ¬ crowdWeak α V 0 q := by
      intro h
      exact (frequency_nonneg q).not_gt (by simpa only [frequency_zero] using h.1.1)
    simp [off,frequency_zero]
  let A := S.filter fun q => crowdWeak α V k q
  have card : (A.card : ℝ) ≤ 27 * frequency k ^ 3 := by
    refine le_trans ?_ (annulus_inner_card (lattice_gap k zero) S)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro q hq
    obtain ⟨mem,h⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem,h.1.1.le⟩
  have bound (q : RefGrid) (hq : q ∈ A) :
      |fanWork V k q| ≤ α * frequency k * ‖V k‖ ^ 2 := by
    have weak := (mem_filter.mp hq).2
    rw [abs_of_pos weak.1.2]
    exact weak.2
  refine (sum_le_card_nsmul A (fun q => |fanWork V k q|) _ bound).trans ?_
  rw [nsmul_eq_mul]
  have hk := frequency_nonneg k
  refine (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq ?_
  unfold V
  ring

end PeriodicFlow
