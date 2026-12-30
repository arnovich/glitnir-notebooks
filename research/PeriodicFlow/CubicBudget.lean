import PeriodicFlow.DrivenBudget

/-! Integrated bounds for the cubic trial on any time interval. The parameter
z replaces exp(-t) in both tail primitives. The upper endpoint uses a lower
estimate of z, which can be set to zero for a uniform bound to infinity. -/
noncomputable section
namespace PeriodicFlow

def tailCost (m n p t z : ℝ) : ℝ :=
  m^2/4 * z^2 + m*n/9 * ((1+3*t) * z^3) +
    (n^2/2+m*p)/32 * ((1+4*t+8*t^2) * z^4) +
    n*p/625 * ((6+30*t+75*t^2+125*t^3) * z^5) +
    p^2/648 * ((1+6*t+18*t^2+36*t^3+54*t^4) * z^6)

def tailLoss (l d e t z : ℝ) : ℝ :=
  l/9 * ((1+3*t) * z^3) + d/27 * ((2+6*t+9*t^2) * z^3) +
    e/32 * ((1+4*t+8*t^2) * z^4)

private theorem tail_cost_deriv (m n p t : ℝ) :
    HasDerivAt (fun s => -tailCost m n p s (Real.exp (-s)))
      ((m * Real.exp (-t) + n * (t * Real.exp (-2*t)) +
        p * (t^2 * Real.exp (-3*t)))^2 / 2) t := by
  have d := hasDerivAt_id' t
  have g := d.neg.exp
  have poly₁ := (d.const_mul 3).const_add 1
  have poly₂ := ((d.const_mul 4).const_add 1).add ((d.pow 2).const_mul 8)
  have poly₃ := (((d.const_mul 30).const_add 6).add ((d.pow 2).const_mul 75)).add
    ((d.pow 3).const_mul 125)
  have poly₄ := ((((d.const_mul 6).const_add 1).add ((d.pow 2).const_mul 18)).add
    ((d.pow 3).const_mul 36)).add ((d.pow 4).const_mul 54)
  have a := (g.pow 2).const_mul (m^2/4)
  have b := (poly₁.mul (g.pow 3)).const_mul (m*n/9)
  have c := (poly₂.mul (g.pow 4)).const_mul ((n^2/2+m*p)/32)
  have f := (poly₃.mul (g.pow 5)).const_mul (n*p/625)
  have h := (poly₄.mul (g.pow 6)).const_mul (p^2/648)
  convert ((((a.add b).add c).add f).add h).neg using 1
  · rfl
  have exp_n (k : ℕ) : Real.exp (-(k : ℝ)*t) = Real.exp (-t)^k := by
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  have e2 := exp_n 2
  have e3 := exp_n 3
  norm_num only [Nat.cast_ofNat] at e2 e3
  simp only [e2, e3, Pi.add_apply, Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat]
  ring

private theorem tail_loss_deriv (l d e t : ℝ) :
    HasDerivAt (fun s => -tailLoss l d e s (Real.exp (-s)))
      (t * Real.exp (-3*t) * l + t^2 * Real.exp (-3*t) * d +
        t^2 * Real.exp (-4*t) * e) t := by
  have dt := hasDerivAt_id' t
  have g := dt.neg.exp
  have poly₁ := (dt.const_mul 3).const_add 1
  have poly₂ := ((dt.const_mul 6).const_add 2).add ((dt.pow 2).const_mul 9)
  have poly₃ := ((dt.const_mul 4).const_add 1).add ((dt.pow 2).const_mul 8)
  have a := (poly₁.mul (g.pow 3)).const_mul (l/9)
  have b := (poly₂.mul (g.pow 3)).const_mul (d/27)
  have c := (poly₃.mul (g.pow 4)).const_mul (e/32)
  convert ((a.add b).add c).neg using 1
  · rfl
  have exp_n (k : ℕ) : Real.exp (-(k : ℝ)*t) = Real.exp (-t)^k := by
    rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  have e3 := exp_n 3
  have e4 := exp_n 4
  norm_num only [Nat.cast_ofNat] at e3 e4
  simp only [e3, e4, Pi.add_apply, Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat]
  ring

theorem cubic_cost_budget {m n p a b u v : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hu : Real.exp (-a) ≤ u)
    (hv : 0 ≤ v) (hv' : v ≤ Real.exp (-b)) :
    (∫ t in a..b, (m * Real.exp (-t) + n * (t * Real.exp (-2*t)) +
      p * (t^2 * Real.exp (-3*t)))^2 / 2) ≤ tailCost m n p a u - tailCost m n p b v := by
  have hc : Continuous (fun t => (m * Real.exp (-t) + n * (t * Real.exp (-2*t)) +
      p * (t^2 * Real.exp (-3*t)))^2 / 2) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => tail_cost_deriv m n p t)
    (hc.intervalIntegrable _ _), neg_sub_neg]
  have hb := ha.trans hab
  unfold tailCost
  gcongr

theorem cubic_loss_budget {l d e a b u v : ℝ} (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e)
    (ha : 0 ≤ a) (hab : a ≤ b) (hu : Real.exp (-a) ≤ u)
    (hv : 0 ≤ v) (hv' : v ≤ Real.exp (-b)) :
    (∫ t in a..b, t * Real.exp (-3*t) * l + t^2 * Real.exp (-3*t) * d +
      t^2 * Real.exp (-4*t) * e) ≤ tailLoss l d e a u - tailLoss l d e b v := by
  have hc : Continuous (fun t => t * Real.exp (-3*t) * l + t^2 * Real.exp (-3*t) * d +
      t^2 * Real.exp (-4*t) * e) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => tail_loss_deriv l d e t)
    (hc.intervalIntegrable _ _), neg_sub_neg]
  have hb := ha.trans hab
  unfold tailLoss
  gcongr

end PeriodicFlow
