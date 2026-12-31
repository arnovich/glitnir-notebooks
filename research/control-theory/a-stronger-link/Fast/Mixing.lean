import Rigidity.Bound

/-! # At strong coupling the two occupations must be close

The product of the two intermediate amplitudes differentiates to K
times their population difference, up to three cross terms with
bounded integrals. This comparison holds on every finite interval.
The slightly larger ball permits an imperfect initial preparation in
the construction used for the converse. -/
namespace Chain.Fast
open Set MeasureTheory
noncomputable section

variable {l r g K : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

theorem mixed (hlr : l ≤ r) (hp : Continuous p) (hs : Continuous s)
    (h : Motion g K p s l r z) :
    K*(fluence z.a l r-fluence z.b l r) =
    z.a r*z.b r-z.a l*z.b l + 2*g*cross z.a z.b l r -
      cross p (z.x*z.b) l r + cross s (z.y*z.a) l r := by
  let f := fun t => K*((z.a t)^2-(z.b t)^2)
  let c := fun t => 2*g*(z.a t*z.b t)
  let u := fun t => p t*(z.x t*z.b t)
  let v := fun t => s t*(z.y t*z.a t)
  have hc : ContinuousOn z.x (Icc l r) := fun t ht => (h.input t ht).continuousWithinAt
  have hd : ContinuousOn z.y (Icc l r) := fun t ht => (h.output t ht).continuousWithinAt
  have ha := h.a_cont
  have hb := h.b_cont
  have hf : ContinuousOn f (Icc l r) := by unfold f; fun_prop
  have hC : ContinuousOn c (Icc l r) := by unfold c; fun_prop
  have hu : ContinuousOn u (Icc l r) := by unfold u; fun_prop
  have hv : ContinuousOn v (Icc l r) := by unfold v; fun_prop
  have int {q : ℝ → ℝ} (h : ContinuousOn q (Icc l r)) : IntervalIntegrable q volume l r :=
    h.intervalIntegrable_of_Icc hlr
  have H : (∫ t in l..r, f t-c t+u t-v t) = z.a r*z.b r-z.a l*z.b l := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr (f := fun t => z.a t*z.b t)
      (ha.mul hb) ?_ (int (((hf.sub hC).add hu).sub hv))
    intro t ht
    have H := Ioo_subset_Icc_self ht
    refine (((h.first t H).mul (h.second t H)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_
    unfold f c u v
    ring
  have hh : (∫ t in l..r, f t-c t+u t-v t) =
      (∫ t in l..r, f t) - (∫ t in l..r, c t) + (∫ t in l..r, u t) - (∫ t in l..r, v t) := by
    refine (intervalIntegral.integral_sub (((int hf).sub (int hC)).add (int hu)) (int hv)).trans ?_
    rw [intervalIntegral.integral_add ((int hf).sub (int hC)) (int hu),
      intervalIntegral.integral_sub (int hf) (int hC)]
  rw [hh] at H
  have ff : (∫ t in l..r, f t) = K*(fluence z.a l r-fluence z.b l r) := by
    unfold f
    rw [intervalIntegral.integral_const_mul]
    exact congrArg (K * ·) (intervalIntegral.integral_sub (int (ha.pow 2)) (int (hb.pow 2)))
  have cc : (∫ t in l..r, c t) = 2*g*cross z.a z.b l r := intervalIntegral.integral_const_mul _ _
  rw [ff,cc] at H
  change _ - _ + cross p (z.x*z.b) l r - cross s (z.y*z.a) l r = _ at H
  linarith only [H]

private theorem weighted {x b : ℝ → ℝ} (hlr : l ≤ r) (hp : Continuous p)
    (hx : ContinuousOn x (Icc l r)) (hb : ContinuousOn b (Icc l r))
    (small : ∀ t ∈ Icc l r, (x t)^2 ≤ 4) :
    |cross p (x*b) l r| ≤ fluence p l r+fluence b l r := by
  have H : fluence (x*b) l r ≤ 4*fluence b l r := by
    unfold fluence
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hlr
      (((hx.mul hb).pow 2).intervalIntegrable_of_Icc hlr)
      ((continuousOn_const.mul (hb.pow 2)).intervalIntegrable_of_Icc hlr) ?_
    intro t ht
    rw [Pi.mul_apply,mul_pow]
    exact mul_le_mul_of_nonneg_right (small t ht) (sq_nonneg _)
  rw [abs_le]
  constructor
  · linarith only [H,square_integral hlr hp.continuousOn (hx.mul hb) (-2) 1]
  · linarith only [H,square_integral hlr hp.continuousOn (hx.mul hb) 2 1]

def occupied (z : Amplitudes) (t : ℝ) : ℝ := (z.a t)^2+(z.b t)^2

theorem mix (hlr : l ≤ r) (hg : 0 < g) (hp : Continuous p) (hs : Continuous s)
    (h : Motion g K p s l r z) (zero : z.b l = 0)
    (ball : ∀ t ∈ Icc l r, population z t ≤ 4) :
    |K*(fluence z.a l r-fluence z.b l r)| ≤ occupied z r/2+
      (1+g)*(fluence z.a l r+fluence z.b l r)+fluence p l r+fluence s l r := by
  have hc : ContinuousOn z.x (Icc l r) := fun t ht => (h.input t ht).continuousWithinAt
  have hd : ContinuousOn z.y (Icc l r) := fun t ht => (h.output t ht).continuousWithinAt
  have x := weighted hlr hp hc h.b_cont (by
    intro t ht
    have H := ball t ht
    unfold population at H
    linarith only [H,sq_nonneg (z.a t),sq_nonneg (z.b t),sq_nonneg (z.y t)])
  have y := weighted hlr hs hd h.a_cont (by
    intro t ht
    have H := ball t ht
    unfold population at H
    linarith only [H,sq_nonneg (z.a t),sq_nonneg (z.b t),sq_nonneg (z.x t)])
  obtain ⟨x₁,x₂⟩ := abs_le.mp x
  obtain ⟨y₁,y₂⟩ := abs_le.mp y
  rw [mixed hlr hp hs h,zero,abs_le]
  unfold occupied
  constructor
  · linear_combination x₂+y₁+g * square_integral hlr h.a_cont h.b_cont (-1) 1+
      (1/2)*sq_nonneg (z.a r+z.b r)
  · linear_combination x₁+y₂+g * square_integral hlr h.a_cont h.b_cont 1 1+
      (1/2)*sq_nonneg (z.a r-z.b r)

end
end Chain.Fast
