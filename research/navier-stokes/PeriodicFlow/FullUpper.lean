import PeriodicFlow.FullCost

/-! Integrated bounds for the actual velocity and residual, retaining
skew cancellation in the transported scalar. -/
noncomputable section
namespace PeriodicFlow
open Real MeasureTheory

variable {a T : ℝ} {n : ℕ}

private theorem exp_decay (T : ℝ) :
    (∫ t in (0:ℝ)..T, exp (-t)) ≤ 1 := by
  have d (t : ℝ) : HasDerivAt (fun s => -exp (-s)) (exp (-t)) t := by
    simpa using ((hasDerivAt_id' t).fun_neg.exp).fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((show Continuous (fun t : ℝ => exp (-t)) by fun_prop).intervalIntegrable _ _)]
  simp only [neg_zero,exp_zero]
  linarith only [exp_pos (-T)]

private theorem exp_decay_sq (T : ℝ) :
    (∫ t in (0:ℝ)..T, exp (-t)^2) ≤ 1/2 := by
  have d (t : ℝ) : HasDerivAt (fun s => (-1/2)*exp (-s)^2) (exp (-t)^2) t := by
    convert (((hasDerivAt_id' t).fun_neg.exp).fun_pow 2).const_mul (-1/2) using 1
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t)
    ((show Continuous (fun t : ℝ => exp (-t)^2) by fun_prop).intervalIntegrable _ _)]
  simp only [neg_zero,exp_zero]
  linarith only [sq_nonneg (exp (-T))]

theorem full_loss_upper (ha : 2 ≤ a) (hn : (n:ℝ) ≤ a^2) (ht : 0 ≤ T) :
    fullLoss a n T ≤ 5*a^3 * fullAmp a n := by
  have pos : 0 ≤ a := by linarith
  have h := amp_nn pos n
  let B := 5*a^3 * fullAmp a n
  have g : Continuous (fun t : ℝ => B * exp (-t)) := by fun_prop
  refine le_trans (intervalIntegral.integral_mono_on ht
    ((full_defect_cont a n).intervalIntegrable 0 T) (g.intervalIntegrable 0 T) ?_) ?_
  · intro t hT
    have d (k : ℤ) := (div_le_self (abs_nonneg (lastAction a n k t))
      (one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg (k:ℝ))))).trans
      (last_upper pos n hT.1 k)
    refine le_trans (Finset.sum_le_sum (s := bandKeys (n+1)) (fun k _ => d k)) ?_
    rw [Finset.sum_const,nsmul_eq_mul,bandKeys_card]
    push_cast
    have k : 2*((n:ℝ)+1)+1 ≤ 5*a^2 := by nlinarith only [hn,ha]
    exact (mul_le_mul_of_nonneg_right k (by positivity)).trans_eq (by unfold B; ring)
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_of_le_one_right (by unfold B; positivity) (exp_decay T)

private theorem full_mass_square (ha : 0 ≤ a) (n : ℕ) (t : ℝ) :
    fullMass a n t ^ 2 / 2 ≤
      ((a^2+a)/2)*exp (-t)^2 + ((a+1)*(2*(n:ℝ)+1)/2)*shearEnergy a n t := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (bandKeys n) (fun _ => (1:ℝ))
    (fun k => |shearSum a n k t|)
  simp only [one_mul,one_pow,sq_abs,Finset.sum_const,nsmul_eq_mul,bandKeys_card,mul_one] at cs
  push_cast at cs
  let y := ∑ k ∈ bandKeys n, |shearSum a n k t|
  have esq : y^2 ≤ (2*(n:ℝ)+1)*shearEnergy a n t := cs
  change (a * exp (-t) + y)^2 / 2 ≤ _
  linarith only [mul_nonneg ha (sq_nonneg (exp (-t) - y)),
    mul_le_mul_of_nonneg_left esq (show 0 ≤ a+1 by positivity)]

theorem full_cost_upper (ha : 0 ≤ a) (n : ℕ) (ht : 0 ≤ T) :
    fullCost a n T ≤ (a^2+a)/4 + ((a+1)*(2*(n:ℝ)+1)/2)*
      ((1/a^2)^2 + (2*(n:ℝ)+1)*(a*fullAmp a n)^2) := by
  let C := (a^2+a)/2
  let D := (a+1)*(2*(n:ℝ)+1)/2
  have g : Continuous (fun t : ℝ => C*exp (-t)^2) := by fun_prop
  have e : Continuous (shearEnergy a n) :=
    continuous_iff_continuousAt.mpr fun t => (shear_energy_deriv a n t).continuousAt
  have h := e.const_mul D
  have f : Continuous (fun t : ℝ => (fullMass a n t)^2 / 2) :=
    ((full_mass_cont a n).pow 2).div_const 2
  have j := intervalIntegral.integral_mono_on (μ := volume) ht
    (f.intervalIntegrable 0 T) ((g.add h).intervalIntegrable 0 T)
    (fun s _ => full_mass_square ha n s)
  simp only [Pi.add_apply] at j
  rw [intervalIntegral.integral_add (g.intervalIntegrable _ _) (h.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at j
  refine j.trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left (exp_decay_sq T)
      (by unfold C; positivity)).trans_eq (by unfold C; ring)
  exact mul_le_mul_of_nonneg_left (shear_energy_bound ht
    (fun _ hs => last_upper ha n hs)) (by unfold D; positivity)

end PeriodicFlow
