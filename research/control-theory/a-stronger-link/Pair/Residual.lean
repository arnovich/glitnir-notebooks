import Pair.Balanced

/-! # The unused part of the transfer bound

Track the integrated square of p−(F+c)a. A pulse reaching the bound
would need this discrepancy to vanish. -/
namespace Chain
noncomputable section

def misfit (M : ℝ) (p : ℝ → ℝ) (w : Amplitudes) (t : ℝ) : ℝ := p t-M*w.a t

variable {g K F m c M l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

private theorem right_test (hlr : l ≤ r) (hs : Continuous s)
    (hz : Motion g K p s l r z) (iz : Prepared z l) (d : ℝ) :
    2*d*|z.y r| ≤ fluence s l r + d^2*fluence z.b l r := by
  rcases le_total 0 (z.y r) with h | h
  · have H := square_integral hlr hs.continuousOn hz.b_cont 1 d
    rw [hz.signal hlr hs,iz.2.2.2,sub_zero] at H
    rw [abs_of_nonneg h]
    linarith only [H]
  · have H := square_integral hlr hs.continuousOn hz.b_cont (-1) d
    rw [hz.signal hlr hs,iz.2.2.2,sub_zero] at H
    rw [abs_of_nonpos h]
    linarith only [H]

theorem Balance.residual (b : Balance g K F m c) (hlr : l ≤ r)
    (hp : Continuous p) (hs : Continuous s) (hz : Motion g K p s l r z)
    (iz : Prepared z l) (hM : M = F+c)
    (budget : fluence p l r+fluence s l r ≤ 2*F) :
    (M*z.x r-c)^2+(M*m*|z.y r|+c)^2 + c*fluence (misfit M p z) l r ≤ M^2 := by
  have H := b.occupations hlr hz iz
  have hc := b.cost
  have ineq := integrated_residual hlr hp.continuousOn hz.a_cont 1 M
  rw [hz.source hlr hp,iz.1] at ineq
  simp only [one_mul,one_pow] at ineq
  have ht := right_test hlr hs hz iz (M*m)
  have bill : fluence p l r+fluence s l r ≤ 2*(M-c) := by linarith only [budget,hM]
  unfold misfit
  linear_combination M^2 * H + c * ht + c * bill + c * ineq +
    M^2*m^2 * sq_abs (z.y r)

end
end Chain
