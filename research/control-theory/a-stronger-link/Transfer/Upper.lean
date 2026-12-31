import Transfer.Delay
import Transfer.Reverse

/-! # Eliminating the unmeasured integrals

The proof uses the integrated squares of two residuals. Write Y for the final
amplitude. The first is 2K a − (F + 2g) b and the second is Y s − F b.
Their nonnegativity turns the balance equations into a bound using just F. -/
namespace Chain
open Set MeasureTheory
noncomputable section

variable {l r g K F : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

private theorem weighted_integral {x y z : ℝ → ℝ} (hlr : l ≤ r)
    (hx : ContinuousOn x (Icc l r)) (hy : ContinuousOn y (Icc l r))
    (hz : ContinuousOn z (Icc l r)) (A B C : ℝ)
    (h : ∀ t, A*x t ≤ B*y t + C*z t) :
    A*(∫ t in l..r, x t) ≤ B*(∫ t in l..r, y t) + C*(∫ t in l..r, z t) := by
  have iy : IntervalIntegrable (fun t => B*y t) volume l r :=
    (continuousOn_const.mul hy).intervalIntegrable_of_Icc hlr
  have iz : IntervalIntegrable (fun t => C*z t) volume l r :=
    (continuousOn_const.mul hz).intervalIntegrable_of_Icc hlr
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add iy iz]
  exact intervalIntegral.integral_mono_on hlr
    ((continuousOn_const.mul hx).intervalIntegrable_of_Icc hlr)
    (iy.add iz) (fun t _ => h t)

private theorem square_test {a b : ℝ → ℝ} (hlr : l ≤ r)
    (ha : ContinuousOn a (Icc l r)) (hb : ContinuousOn b (Icc l r)) (m n : ℝ) :
    2*m*n*cross a b l r ≤ m^2*fluence a l r + n^2*fluence b l r := by
  have hx : ContinuousOn (fun t => a t*b t) (Icc l r) := fun t ht => (ha t ht).mul (hb t ht)
  have hy : ContinuousOn (fun t => (a t)^2) (Icc l r) := fun t ht => (ha t ht).pow 2
  have hz : ContinuousOn (fun t => (b t)^2) (Icc l r) := fun t ht => (hb t ht).pow 2
  have sq (x y : ℝ) : 2*m*n*(x*y) ≤ m^2*x^2 + n^2*y^2 := by
    linarith only [sq_nonneg (m*x-n*y)]
  unfold cross fluence
  exact weighted_integral hlr hx hy hz (2*m*n) (m^2) (n^2) (fun t => sq (a t) (b t))

/-- The nonnegative slack is exactly the integrated square of the amplitude mismatch. -/
private theorem slack (hlr : l ≤ r) (h : Motion g K p s l r z) (F : ℝ) :
    fluence (mismatch g K F z) l r = (2*K)^2*fluence z.a l r +
      (F+2*g)^2*fluence z.b l r - 2*(2*K)*(F+2*g)*cross z.a z.b l r := by
  let U := fun t => (2*K)^2*(z.a t)^2
  let V := fun t => (F+2*g)^2*(z.b t)^2
  let W := fun t => 2*(2*K)*(F+2*g)*(z.a t*z.b t)
  have hc : ContinuousOn U (Icc l r) := continuousOn_const.mul (h.a_cont.pow 2)
  have hd : ContinuousOn V (Icc l r) := continuousOn_const.mul (h.b_cont.pow 2)
  have he : ContinuousOn W (Icc l r) := continuousOn_const.mul (h.a_cont.mul h.b_cont)
  have heq : fluence (mismatch g K F z) l r = ∫ t in l..r, U t+V t-W t := by
    apply intervalIntegral.integral_congr
    intro t _
    unfold mismatch U V W
    ring
  have huv : IntervalIntegrable (fun t => U t + V t) volume l r :=
    (hc.add hd).intervalIntegrable_of_Icc hlr
  rw [heq, intervalIntegral.integral_sub huv (he.intervalIntegrable_of_Icc hlr),
    intervalIntegral.integral_add (hc.intervalIntegrable_of_Icc hlr) (hd.intervalIntegrable_of_Icc hlr)]
  unfold U V W
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rfl

/-- Denominator of the free-time population bound. -/
def denominator (g K F : ℝ) : ℝ := (F+2*g)*(2*K^2+g*(F+2*g))

private theorem combine {A B J E R Y M : ℝ} (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (loss : E + 2*g*(A+B) = 1) (flow : R = (2*K)*J - (2*g)*B)
    (hidden : M = (2*K)^2*A + (F+2*g)^2*B - 2*(2*K)*(F+2*g)*J)
    (signal : g*(4*(g^2+K^2)-F^2)*Y^2 ≤ g*(4*(g^2+K^2)-F^2)*(F*B))
    (out : Y^2 ≤ R) (part : R ≤ E) :
    Y^2*denominator g K F + g*F*M ≤ 2*K^2*F := by
  unfold denominator
  linear_combination 2*K^2*F * loss + 2*g*F*(F+2*g) * flow + g*F * hidden +
    signal + (2*K^2*F+2*g*F*(F+2*g)) * out + 2*K^2*F * part

theorem margin (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) (hs : Continuous s) (h : Motion g K p s l r z)
    (init : Prepared z l) (budget : fluence s l r ≤ F ∨ F^2 = 4*(g^2+K^2)) :
    (z.y r)^2*denominator g K F + g*F*fluence (mismatch g K F z) l r ≤ 2*K^2*F := by
  have loss := h.loss hlr
  have flow := h.flow hlr
  have signal := h.signal hlr hs
  obtain ⟨hx,ha,hb,hy⟩ := init
  rw [show population z l = 1 by simp [population,hx,ha,hb,hy]] at loss
  rw [show right z l = 0 by simp [right,hb,hy],sub_zero] at flow
  rw [hy,sub_zero] at signal
  apply combine hg hK hF loss flow (slack hlr h F)
  · rcases budget with h₁ | h₂
    · have H := square_test hlr hs.continuousOn h.b_cont (z.y r) F
      rw [signal] at H
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hg.le (sub_nonneg.mpr hmax))
      apply le_of_mul_le_mul_left _ hF
      linarith only [H, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (z.y r))]
    · simp [h₂]
  · exact le_add_of_nonneg_left (sq_nonneg _)
  · unfold right population
    linarith only [sq_nonneg (z.x r),sq_nonneg (z.a r)]

theorem stokes_bound (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) (hs : Continuous s) (h : Motion g K p s l r z)
    (init : Prepared z l) (budget : fluence s l r ≤ F) : (z.y r)^2 ≤ limit g K F := by
  have H := margin hlr hg hK hF hmax hs h init (Or.inl budget)
  have hc : 0 ≤ fluence (mismatch g K F z) l r :=
    intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _
  unfold limit
  apply (le_div_iff₀ (by positivity)).mpr
  exact (le_add_of_nonneg_right (mul_nonneg (mul_pos hg hF).le hc)).trans H

/-- The measured budget on one drive suffices, without a cap on the other. -/
theorem upper (hlr : l ≤ r) (hg : 0 < g) (hK : 0 < K) (hF : 0 < F)
    (hmax : F^2 ≤ 4*(g^2+K^2)) (hp : Continuous p) (hs : Continuous s)
    (h : Motion g K p s l r z) (init : Prepared z l)
    (budget : fluence p l r ≤ F ∨ fluence s l r ≤ F) : (z.y r)^2 ≤ limit g K F := by
  rcases budget with h₁ | h₂
  · obtain ⟨w, iw, hw⟩ := exists_motion (neg_le_neg hlr) g K (mirror_cont hs) (mirror_cont hp)
    rw [reciprocal hlr h hw init iw]
    exact stokes_bound (neg_le_neg hlr) hg hK hF hmax (mirror_cont hp) hw iw
      ((mirror_cost p l r).trans_le h₁)
  · exact stokes_bound hlr hg hK hF hmax hs h init h₂

end
end Chain
