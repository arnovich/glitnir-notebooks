import PeriodicFlow.VerticalSkew

/-! The derivative-weighted signed sum controls the integrated H² norm.
Taking the energy with an exponential weight retains decay in time. -/
noncomputable section
namespace PeriodicFlow
open Real

def verticalEnergy (a : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ bandKeys n, verticalWeight a k * (shearSum a n k t)^2

def verticalSlope (a : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ k ∈ bandKeys n, 2 * verticalWeight a k * shearSum a n k t *
    (shearAction a (shearSum a n) k t - lastAction a n k t - bandRate k * shearSum a n k t)

def verticalPrice (a : ℝ) (n : ℕ) (R : ℝ) :=
  (2*(n:ℝ)+1) * (2*(8*a+(1+(n:ℝ)^2)) * R^2)

theorem vertical_deriv (a : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (verticalEnergy a n) (verticalSlope a n t) t := by
  unfold verticalEnergy verticalSlope
  apply HasDerivAt.fun_sum
  intro k _
  convert ((shear_sum_deriv a n k t).fun_pow 2).const_mul (verticalWeight a k) using 1
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem vertical_initial (a : ℝ) (n : ℕ) :
    verticalEnergy a n 0 = (8*a+1)*(1/a^2)^2 := by
  have h : (0:ℤ) ∈ bandKeys n := by rw [bandKeys,Finset.mem_Icc]; omega
  rw [verticalEnergy,Finset.sum_eq_single_of_mem 0 h]
  · simp [shear_sum_initial,verticalWeight,bandRate]
  intro k _ hk
  simp [shear_sum_initial,hk]

private theorem weighted_rate {a r M x y F R : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r)
    (bound : r ≤ M) (small : |F| ≤ R) :
    2*(8*a+r)*x*(y-F-r*x) + (8*a+r)*x^2 + r^2*x^2/2 + a*(r*x^2) ≤
      2*(8*a+r)*x*y + 2*(8*a+M)*R^2 := by
  have h₀ := zero_le_one.trans hr
  have err := mul_le_mul (add_le_add_right bound (8*a))
    ((sq_abs F).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) small 2))
    (sq_nonneg _) (show 0 ≤ 8*a+M by linarith only [ha,hr,bound])
  have w := mul_nonneg (show 0 ≤ 8*a+r by positivity) (sq_nonneg (x+2*F))
  have p := mul_nonneg (sub_nonneg.mpr hr) (sq_nonneg x)
  linarith only [err,w,mul_nonneg ha p,mul_nonneg h₀ p,mul_nonneg ha (sq_nonneg x)]

theorem vertical_energy_rate {a R t : ℝ} {n : ℕ} (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hr : ∀ k : ℤ, |lastAction a n k t| ≤ R * exp (-t)) :
    verticalSlope a n t + verticalEnergy a n t +
      (∑ k ∈ bandKeys n, bandRate k ^ 2 * (shearSum a n k t)^2)/2 ≤
        verticalPrice a n R * (exp (-t))^2 := by
  have step (k : ℤ) (hk : k ∈ bandKeys n) :=
    weighted_rate (x := shearSum a n k t) (y := shearAction a (shearSum a n) k t)
      ha (show 1 ≤ bandRate k by exact le_add_of_nonneg_right (sq_nonneg _))
      (vertical_rate_bound hk) (hr k)
  have pay := Finset.sum_le_sum step
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_div, ← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,bandKeys_card] at pay
  push_cast at pay
  have skew := vertical_skew ha ht n
  unfold verticalSlope verticalEnergy verticalPrice verticalWeight
  unfold verticalWeight at skew
  linarith only [pay,skew]

end PeriodicFlow
