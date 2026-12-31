import PeriodicFlow.MultiCost
import PeriodicFlow.ExponentialBounds

/-! Estimates uniform in the number of geometrically separated frequencies. -/
namespace PeriodicFlow

variable {N : ℕ} {U : Fin N → Spectrum} {h a : Fin N → ℝ} {x r E : ℝ}

theorem separated_shells (hr : 1 < r) (pos : ∀ i, 0 < h i)
    (gap : ∀ i j, i < j → r * h i ≤ h j) (cap : (∑ i, a i^2) ≤ E)
    (data : ∀ i, PhysicalData (U i)) (shell : OnShell (fun i => h i^2) U)
    (size : ∀ i, mass (U i) ≤ a i * h i)
    (cancel : ∀ i, bilinear refDirection (U i) (U i) = 0)
    (test : x + E/(r-1) < Real.exp (-(E/4 + E/(r-1))))
    (w : Wind) (hw : SpatialPerturbation x w) :
    NoBlowup (field (∑ i, U i) + w) := by
  apply shell_no_blowup (fun i => sq_pos_of_pos (pos i)) data shell size
    (curl_pairs data size cancel) hw
  rw [← lt_div_iff₀ (Real.exp_pos _),one_div,← Real.exp_neg]

  have loss := (multi_loss hr pos gap a).trans (div_le_div_of_nonneg_right cap (sub_pos.mpr hr).le)
  rw [multi_diagonal pos]
  have cost := add_le_add (div_le_div_of_nonneg_right cap (by norm_num : (0:ℝ) ≤ 4)) loss
  exact lt_of_le_of_lt (add_le_add le_rfl loss)
    (lt_of_lt_of_le test (Real.exp_le_exp.mpr (neg_le_neg cost)))

theorem multi_ball (pos : ∀ i, 0 < h i) (gap : ∀ i j, i < j → 21 * h i ≤ h j)
    (cap : (∑ i, a i^2) ≤ 4)
    (data : ∀ i, PhysicalData (U i)) (shell : OnShell (fun i => h i^2) U)
    (size : ∀ i, mass (U i) ≤ a i * h i)
    (cancel : ∀ i, bilinear refDirection (U i) (U i) = 0)
    (w : Wind) (hw : SpatialPerturbation (1/10) w) :
    NoBlowup (field (∑ i, U i) + w) := by
  refine separated_shells (by norm_num) pos gap cap data shell size cancel ?_ w hw
  rw [Real.exp_neg,← one_div,lt_div_iff₀ (Real.exp_pos _)]
  exact guard_pass (by norm_num [SupportPass])

theorem multi_wide (pos : ∀ i, 0 < h i) (gap : ∀ i j, i < j → 32 * h i ≤ h j)
    (cap : (∑ i, a i^2) ≤ 4)
    (data : ∀ i, PhysicalData (U i)) (shell : OnShell (fun i => h i^2) U)
    (size : ∀ i, mass (U i) ≤ a i * h i)
    (cancel : ∀ i, bilinear refDirection (U i) (U i) = 0)
    (w : Wind) (hw : SpatialPerturbation (3/16) w) :
    NoBlowup (field (∑ i, U i) + w) := by
  refine separated_shells (by norm_num) pos gap cap data shell size cancel ?_ w hw
  rw [Real.exp_neg,← one_div,lt_div_iff₀ (Real.exp_pos _)]
  exact guard_pass (by norm_num [SupportPass])

end PeriodicFlow
