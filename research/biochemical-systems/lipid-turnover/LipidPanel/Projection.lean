import LipidPanel.Adjusted
import LipidPanel.Contrast
import LipidPanel.Observation

/-! # Removing the feature with its own error allowance

The restricted model can absorb the omitted feature into its unobserved
remainder. All surviving channels retain their original responses and
the common tolerance. -/

namespace LipidPanel

private theorem scale_interval {ε m u v y : ℝ} (hv : 0 < v)
    (bounds : (1 - ε) * m ≤ u ∧ u ≤ (1 + ε) * m)
    (reading : v * u ≤ y ∧ y ≤ 1 * (v * u)) :
    (1 - ε) * (v * m) ≤ y ∧ y ≤ (1 + ε) * (v * m) := by
  rw [mul_left_comm (1 - ε), mul_left_comm (1 + ε)]
  rw [one_mul] at reading
  exact ⟨(mul_le_mul_of_nonneg_left bounds.1 hv.le).trans reading.1,
    reading.2.trans (mul_le_mul_of_nonneg_left bounds.2 hv.le)⟩

/-- A common replacement fit must pass the nine-feature test for every
allowance δ on the omitted channel. -/
theorem Mixed.omission {n : ℕ} {ε δ : ℝ} {a b : Fin 10 → ℝ} {m : ℕ → Row (Fin 10)}
    (lo : 0 ≤ ε) (hi : ε < 1) (run : Mixed n ε δ a b m) :
    Fits n (factor ε) (fun i => a (Contrast.omit i)) (fun i => b (Contrast.omit i))
      (Contrast.pullback Contrast.omit m) := by
  obtain ⟨u, adjusted, fit⟩ := run
  have ha := fit.2.1
  have hb := fit.2.2.1
  have exactFit : Fits n 1 (fun i => a (Contrast.omit i)) (fun i => b (Contrast.omit i))
      (Contrast.pullback Contrast.omit u) :=
    (fits_iff_reduced (fun i => ha (Contrast.omit i)) (fun i => hb (Contrast.omit i))).mpr
      (Contrast.restrict Contrast.omit ((fits_iff_reduced ha hb).mp fit))
  obtain ⟨_, pa, pb, x, read, step⟩ := exactFit
  refine ⟨factor_one lo hi, pa, pb, x, fun t ht => ?_, step⟩
  obtain ⟨comp, v, w, hv, hw, seen⟩ := read t ht
  refine ⟨comp, (within_iff hi).mp ⟨v, w, hv, hw, fun i => ?_⟩⟩
  have bounds := adjusted t ht (Contrast.omit i)
  have ne : Contrast.omit i ≠ 1 := Fin.succAbove_ne _ _
  simp only [allowance, ite_eq_right ne] at bounds
  exact ⟨scale_interval hv bounds.1 (seen i).1, scale_interval hw bounds.2 (seen i).2⟩

end LipidPanel
