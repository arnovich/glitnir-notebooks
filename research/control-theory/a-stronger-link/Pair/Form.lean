import Transfer.Chain

/-! # A four-term Cauchy inequality

The derivative of the source-side test is quadratic in one variable with
positive leading coefficient. Bound the remaining linear forms by their
coefficient norms. -/
namespace Chain.Assist
noncomputable section

def form (a b c d u t e w : ℝ) : ℝ := a*u+b*t+c*e+d*w

def size (a b c d : ℝ) : ℝ := a^2+b^2+c^2+d^2

theorem form_sq (a b c d u t e w : ℝ) :
    (form a b c d u t e w)^2 ≤ size a b c d*size u t e w := by
  unfold form size
  linear_combination sq_nonneg (a*t-b*u) + sq_nonneg (a*e-c*u) +
    sq_nonneg (a*w-d*u) + sq_nonneg (b*e-c*t) + sq_nonneg (b*w-d*t) +
    sq_nonneg (c*w-d*e)

/-- The extra cost of the residuals. Only its finiteness matters to the
asymptotic exponent. -/
def response (α β R : ℝ) : ℝ :=
  let q := 2*β+α
  let κ := α^2/(2*β)
  size 0 0 (-(q+α*R)) (-α)/α^2 + κ + size (1-α) (1-α) R 1/κ

theorem response_pos {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (R : ℝ) :
    0 < response α β R := by
  simp only [response,size]
  positivity

private theorem leading {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (hs : α ≤ 1) (u t a : ℝ) :
    -(α/β)*(u^2+t^2)+α^2*a^2+α^2/(2*β)*(u^2+t^2) ≤
      2*α*(2*β+α)*a^2-2*α*(2-α)*u*a := by
  have hh : 0 < 2-α := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*β by positivity)
  have he : 2*β*(α/β) = 2*α := by field_simp
  have hj : 2*β*(α^2/(2*β)) = α^2 := by field_simp
  rw [mul_add,mul_add,← mul_assoc, mul_neg,he,← mul_assoc (2*β) (α^2/(2*β)),hj]
  linear_combination α*(2-α) * sq_nonneg (u-2*β*a) +
    α*(2-α) * sq_nonneg t + 2*α^2*β*(1+2*β) * sq_nonneg a

private theorem second {κ N : ℝ} (hk : 0 < κ) (hn : 0 < N) (u t e w h : ℝ)
    (hh : h^2 ≤ N*size u t e w) :
    -κ*(u^2+t^2)-(κ+N/κ)*(e^2+w^2) ≤ 2*e*h := by
  apply le_of_mul_le_mul_left _ (mul_pos hk hn)
  have he : κ*N*(κ+N/κ) = κ^2*N+N^2 := by field_simp
  rw [mul_sub,← mul_assoc (κ*N) (κ+N/κ),he]
  unfold size at hh
  linear_combination sq_nonneg (N*e+κ*h) + κ^2 * hh + sq_nonneg (N*w)

/-- The coefficient α/β is adjustable while the residual cost remains finite. -/
theorem estimate {α β : ℝ} (ha : 0 < α) (hb : 0 < β) (hs : α ≤ 1)
    (R a u t e w : ℝ) :
    -(α/β)*(u^2+t^2)-response α β R*(e^2+w^2) ≤
      2*(-α*u*a + α*(a-e)*t + (e-α*a)*((1-α)*u-(2*β+α)*a+R*e+t+w)) := by
  let d := form 0 0 (-((2*β+α)+α*R)) (-α) 0 0 e w
  let M := size 0 0 (-((2*β+α)+α*R)) (-α)
  let N := size (1-α) (1-α) R 1
  have hd : d^2 ≤ M*(e^2+w^2) := by
    have H := form_sq 0 0 (-((2*β+α)+α*R)) (-α) 0 0 e w
    simpa [size,M,d] using H
  have c1 : -(M/α^2)*(e^2+w^2) ≤ α^2*a^2+2*a*d := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
    rw [← mul_assoc,mul_neg,mul_div_cancel₀ _ (by positivity)]
    linear_combination hd + sq_nonneg (α^2*a+d)
  have hn : 0 < N := by unfold N size; positivity
  have c2 := second (show 0 < α^2/(2*β) by positivity) hn u t e w _
    (form_sq (1-α) (1-α) R 1 u t e w)
  change -(α/β)*(u^2+t^2)-(M/α^2+α^2/(2*β)+N/(α^2/(2*β)))*(e^2+w^2) ≤ _
  unfold d form at c1
  unfold form at c2
  linear_combination leading ha hb hs u t a + c1 + c2

end
end Chain.Assist
