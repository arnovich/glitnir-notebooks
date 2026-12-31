import SaltPulse.Evolution

/-!
# A finite pulse on the forward-flow branch

In the scalar, fixed-temperature Stommel model, set y = 1/2 + x/8 and t = s/8.
The baseline forcing is 15/64. It gives the equilibria x = −1 and x = 1 on
this branch. During the excursion F = 1/4 + q/64, so x' = x² + q there.

Use a bounded extension for first-passage questions. It agrees with the
physical field all the way from x = −1 to x = 4, while the target is x = 1.
No behavior of the physical equation after flow reversal is inferred from this
extension. Absolute continuity includes pulses with switches.
-/
noncomputable section
namespace SaltPulse
open Set MeasureTheory
open scoped NNReal

/-- Bounded extension of the quadratic drift. -/
def D (x : ℝ) : ℝ := (min 4 |x|)^2

/-- The extension used for first-passage calculations. -/
abbrev Solution (T : ℝ) (q x : ℝ → ℝ) := Evolution D (-1) T q x

/-- The state in the original nondimensional salinity coordinate. -/
def salt (x : ℝ) : ℝ := 1/2 + x/8

theorem D_cont : Continuous D := by unfold D; fun_prop

theorem D_nonneg (x : ℝ) : 0 ≤ D x := sq_nonneg _

theorem D_cap (x : ℝ) : D x ≤ 16 := by
  have H := min_le_left (4:ℝ) |x|
  have J := le_min (by norm_num : (0:ℝ) ≤ 4) (abs_nonneg x)
  unfold D
  nlinarith

theorem D_eq {x : ℝ} (h : x ∈ Icc (-4:ℝ) 4) : D x = x^2 := by
  rw [D, min_eq_right (abs_le.mpr h), sq_abs]

/-- Algebraic change of coordinates, including the factor from time scaling. -/
theorem stommel_field {x : ℝ} (hx : x ∈ Icc (-4:ℝ) 4) (q : ℝ) :
    (D x + q)/64 = 1/4 + q/64 - salt x * |1 - salt x| := by
  have h : 0 ≤ 1 - salt x := by unfold salt; linarith [hx.2]
  rw [abs_of_nonneg h,D_eq hx,salt]
  ring

theorem D_lipschitz : LipschitzWith 8 D := by
  have cap : LipschitzWith 1 (fun t : ℝ => min 4 |t|) := by
    have H : LipschitzWith 1 (fun t : ℝ => |t|) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using abs_abs_sub_abs_le_abs_sub x y
    simpa only [min_comm] using H.min_const 4
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := cap.dist_le_mul x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
  have w : abs (min 4 |x| + min 4 |y|) ≤ 8 := by
    rw [abs_of_nonneg (add_nonneg (le_min (by norm_num) (abs_nonneg _))
      (le_min (by norm_num) (abs_nonneg _)))]
    linarith [min_le_left (4:ℝ) |x|,min_le_left (4:ℝ) |y|]
  rw [Real.dist_eq,Real.dist_eq,D,D,sq_sub_sq,abs_mul,NNReal.coe_ofNat]
  exact mul_le_mul w h (abs_nonneg _) (by norm_num)

/-- Every interval-integrable input determines one path on the specified window. -/
theorem well_posed {T : ℝ} {q : ℝ → ℝ} (hT : 0 ≤ T) (hq : IntervalIntegrable q volume 0 T) :
    ∃ x, Solution T q x ∧ ∀ y, Solution T q y → EqOn x y (Icc 0 T) := by
  apply solve (-1) D_lipschitz (M:=16) _ hT hq
  intro u
  rw [Real.norm_eq_abs, abs_of_nonneg (D_nonneg _),NNReal.coe_ofNat]
  exact D_cap _

#print axioms well_posed
end SaltPulse
