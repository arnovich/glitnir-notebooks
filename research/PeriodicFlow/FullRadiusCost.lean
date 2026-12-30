import PeriodicFlow.FullAccept

/-! To retain half the ideal radius, use a fixed additive cost allowance.
For supercritical rounded orders the band count is little-o of a². -/
noncomputable section
namespace PeriodicFlow
open Real MeasureTheory Filter Topology

variable {a T : ℝ} {n : ℕ}

theorem full_narrow (c : ℝ) (hc : 1 < c) : ∀ᶠ a : ℝ in atTop,
    2*(⌈c * fullScale a⌉₊ : ℝ)+1 ≤ a^2/64 := by
  filter_upwards [eventually_ge_atTop 24,
    tendsto_log_atTop.eventually (eventually_ge_atTop (64*c))] with a ha hl
  have high : 1 < a := by linarith
  have lp := log_pos high
  have cp := zero_lt_one.trans hc
  have bound : c * fullScale a ≤ a^2/256 := by
    unfold fullScale
    field_simp
    linarith
  have ceil := Nat.ceil_lt_add_one (mul_pos cp (full_scale_pos high)).le
  nlinarith only [ha,bound,ceil]

private theorem radius_mass (a : ℝ) (n : ℕ) (t : ℝ) :
    fullMass a n t ^ 2 / 2 ≤
      ((a^2+1/2)/2)*exp (-t)^2 + (2*a^2+1)/2*(2*(n:ℝ)+1)*shearEnergy a n t := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (bandKeys n) (fun _ => (1:ℝ))
    (fun k => |shearSum a n k t|)
  simp only [one_mul,one_pow,sq_abs,Finset.sum_const,nsmul_eq_mul,bandKeys_card,mul_one] at cs
  push_cast at cs
  let y := ∑ k ∈ bandKeys n, |shearSum a n k t|
  have esq : y^2 ≤ (2*(n:ℝ)+1)*shearEnergy a n t := cs
  change (a * exp (-t) + y)^2 / 2 ≤ _
  linarith only [sq_nonneg (exp (-t) - 2*a*y),
    mul_le_mul_of_nonneg_left esq (show 0 ≤ 2*a^2+1 by positivity)]

private theorem radius_energy (ha : 2 ≤ a) (hn : 2*(n:ℝ)+1 ≤ a^2/64)
    (hs : fullAmp a n ≤ 1/a^4) (ht : 0 ≤ T) :
    (2*a^2+1)/2*(2*(n:ℝ)+1) * (∫ t in (0:ℝ)..T, shearEnergy a n t) ≤ 1/8 := by
  have pos : 0 < a := by linarith
  have z : a * fullAmp a n ≤ 1/a^3 :=
    (mul_le_mul_of_nonneg_left hs pos.le).trans_eq (by field_simp)
  have nn := amp_nn pos.le n
  have b : 2*(n:ℝ)+1 ≤ 3*a^2 := by linarith only [hn,sq_nonneg a]
  have e : (2*(n:ℝ)+1)*(a*fullAmp a n)^2 ≤ 3/a^4 :=
    (mul_le_mul b (pow_le_pow_left₀ (by positivity) z 2)
      (by positivity) (by positivity)).trans_eq (by field_simp)
  have en := shear_energy_bound (a := a) (n := n) ht (fun _ h => last_upper pos.le n h)
  have v : (2*a^2+1)/2 ≤ 2*a^2 := by nlinarith only [ha]
  refine le_trans (mul_le_mul_of_nonneg_left (en.trans (add_le_add le_rfl e))
    (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul v hn
    (by positivity) (by positivity)) (by positivity)) ?_
  field_simp
  norm_num

theorem full_cost_narrow (ha : 2 ≤ a) (hn : 2*(n:ℝ)+1 ≤ a^2/64)
    (hs : fullAmp a n ≤ 1/a^4) (ht : 0 ≤ T) : fullCost a n T ≤ a^2/4 + 1/4 := by
  let C := (a^2+1/2)/2
  let D := (2*a^2+1)/2*(2*(n:ℝ)+1)
  have g : Continuous (fun t : ℝ => C*exp (-t)^2) := by fun_prop
  have e : Continuous (shearEnergy a n) :=
    continuous_iff_continuousAt.mpr fun t => (shear_energy_deriv a n t).continuousAt
  have h := e.const_mul D
  have f : Continuous (fun t : ℝ => (fullMass a n t)^2 / 2) :=
    ((full_mass_cont a n).pow 2).div_const 2
  have j := intervalIntegral.integral_mono_on (μ := volume) ht
    (f.intervalIntegrable 0 T) ((g.add h).intervalIntegrable 0 T)
    (fun s _ => radius_mass a n s)
  have d (t : ℝ) : HasDerivAt (fun s => (-C/2)*exp (-s)^2) (C * exp (-t)^2) t := by
    convert (((hasDerivAt_id' t).fun_neg.exp).fun_pow 2).const_mul (-C/2) using 1
    push_cast
    ring
  simp only [Pi.add_apply] at j
  rw [intervalIntegral.integral_add (g.intervalIntegrable _ _) (h.intervalIntegrable _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => d t) (g.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,neg_zero,exp_zero] at j
  have step := radius_energy ha hn hs ht
  have rem : 0 ≤ C * exp (-T)^2 := by unfold C; positivity
  unfold C D at j
  unfold C at rem
  exact j.trans (by linarith only [step,rem])

end PeriodicFlow
