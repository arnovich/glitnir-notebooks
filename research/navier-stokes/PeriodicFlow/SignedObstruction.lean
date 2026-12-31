import PeriodicFlow.SignedWorkBound
import PeriodicFlow.ViscWindow

/-! A crossing of width n/2 has arbitrarily small dissipation loss.
The square of that width must be paid for even after temporal cancellation. -/
namespace PeriodicFlow
open Filter Set

theorem twice_surplus {Z : Spectrum} {T A : ℝ} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T) (ha : 0 ≤ A) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ t ∈ Icc (0:ℝ) T,
      2 * Real.log ((n:ℝ)+1) + K < triPrefix (2^n) (z n) A t := by
  let C := twiceConstant Z A
  have hc : 0 < C := by unfold C twiceConstant; positivity
  let ε := (32 * C * Real.exp K)⁻¹
  have small : 0 < ε := by unfold ε; positivity
  filter_upwards [visc_cross cuts data ht fail,visc_tight cuts data ht small,
    eventually_ge_atTop (1:ℕ)] with n cross tiny big
  by_contra! cap
  obtain ⟨s,t,hs,st,last,left,right⟩ := cross
  have loss := tiny s t hs st last left.ge right.le
  let U := 2 * Real.log ((n:ℝ)+1) + K
  have cost := (twice_bound (cuts n) data hs st last ha cap).trans
    (mul_le_mul_of_nonneg_left loss (mul_pos hc (Real.exp_pos U)).le)
  have pay : C * Real.exp U * ε = ((n:ℝ)+1)^2/32 := by
    unfold U ε
    rw [Real.exp_add,two_mul,Real.exp_add,Real.exp_log (by positivity)]
    field_simp
  rw [left,right,pay] at cost
  have hn : (1:ℝ) ≤ n := by exact_mod_cast big
  linarith only [cost,hn,sq_nonneg ((n:ℝ)-1)]

end PeriodicFlow
