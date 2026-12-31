import PeriodicFlow.DualControl
import PeriodicFlow.ShellBudget

/-! Dissipation control for arbitrary finite systems of positive heat rates.
Both integrated budgets retain each ordered pair's own decay rate. -/

namespace PeriodicFlow
open Set MeasureTheory

variable {N : ℕ} {d L : Fin N → ℝ} {B : Fin N → Fin N → ℝ} {x : ℝ}

theorem shell_square (d L : Fin N → ℝ) (s : ℝ) :
    shellSize d L s ^ 2 / 2 = shellForce d (fun i j => L i * L j / 2) s := by
  rw [shellSize, sq, Finset.sum_mul, Finset.sum_div, shellForce]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_add, add_mul, Real.exp_add]
  ring

theorem shell_force_bound (hd : ∀ i, 0 < d i) (hb : ∀ i j, 0 ≤ B i j) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, shellForce d B s) ≤ ∑ i, ∑ j, B i j / (d i + d j) := by
  unfold shellForce
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_le_sum fun j _ => heat_integral (hb i j) (add_pos (hd i) (hd j))
    intro j _
    apply Continuous.intervalIntegrable
    fun_prop
  intro i _
  apply Continuous.intervalIntegrable
  fun_prop

theorem shell_cost_bound (hd : ∀ i, 0 < d i) (hl : ∀ i, 0 ≤ L i) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, shellSize d L s ^ 2 / 2) ≤ shellCost d L := by
  simp_rw [shell_square]
  have hb (i j : Fin N) : 0 ≤ L i * L j / 2 := div_nonneg (mul_nonneg (hl i) (hl j)) (by norm_num)
  simpa only [shellCost, div_mul_eq_div_div] using shell_force_bound hd hb t

theorem shell_control
    (hd : ∀ i, 0 < d i) (hl : ∀ i, 0 ≤ L i) (hb : ∀ i j, 0 ≤ B i j)
    (hx : 0 ≤ x) (ok : shellSeed d B x * Real.exp (shellCost d L) < 1) :
    ∃ D : ℝ, ∀ (T : ℝ) (q y h : ℝ → ℝ),
      ContinuousOn q (Icc 0 T) → ContinuousOn y (Icc 0 T) → ContinuousOn h (Icc 0 T) →
      (∀ s ∈ Icc (0 : ℝ) T, 0 ≤ q s) → (∀ s ∈ Icc (0 : ℝ) T, 0 ≤ y s) → q 0 ≤ x →
      (∀ t ∈ Icc (0 : ℝ) T, q t + (∫ s in (0 : ℝ)..t, y s) ≤ q 0 + (∫ s in (0 : ℝ)..t, h s)) →
      (∀ s ∈ Icc (0 : ℝ) T, h s ≤ shellForce d B s +
        shellSize d L s * Real.sqrt (q s * y s) + q s / 2 * y s) →
      ∀ t ∈ Icc (0 : ℝ) T, (∫ s in (0 : ℝ)..t, y s) ≤ D := by
  refine envelope_control (by unfold shellForce; fun_prop) (by unfold shellSize; fun_prop)
    hx ?_ (shell_cost_bound hd hl) ok
  intro t
  exact add_le_add le_rfl (shell_force_bound hd hb t)

end PeriodicFlow
