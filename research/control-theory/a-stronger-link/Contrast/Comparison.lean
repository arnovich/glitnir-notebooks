import Fast.Limit
import Rigidity.Integral

/-! # A comparison for a fast but finite link

For K≥25 the two occupations cannot be treated as identical. A
cross term in the quadratic form pays for the difference between
the two occupations. The only amplitude information it needs is
that the input stays above 4/5 and the output population below 1/15. -/
namespace Chain.Contrast
open Set MeasureTheory
noncomputable section

variable {l r K : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

private theorem remaining {t : ℝ} (ht : t ∈ Icc l r) (hp : Continuous p) :
    fluence p l t ≤ fluence p l r := by
  have H := intervalIntegral.integral_add_adjacent_intervals
    ((hp.pow 2).intervalIntegrable (μ := volume) l t) ((hp.pow 2).intervalIntegrable t r)
  apply le_of_add_le_of_nonneg_left H.le
  exact intervalIntegral.integral_nonneg ht.2 (fun u _ => sq_nonneg (p u))

private theorem endpoints (hp : Continuous p) (hs : Continuous s) (iz : Prepared z l)
    (hz : Motion 1 K p s l r z) (bp : fluence p l r ≤ 1/5) (bs : fluence s l r ≤ 269/50)
    {t : ℝ} (ht : t ∈ Icc l r) :
    4/5 ≤ z.x t ∧ z.x t ≤ 1 ∧ (z.y t)^2 ≤ 1/15 := by
  have sub := Icc_subset_Icc (le_refl l) ht.2
  have H : Motion 1 K p s l t z :=
    ⟨fun u hu => (hz.input u (sub hu)).mono sub,fun u hu => (hz.first u (sub hu)).mono sub,
      fun u hu => (hz.second u (sub hu)).mono sub,fun u hu => (hz.output u (sub hu)).mono sub⟩
  have B := (remaining ht hp).trans bp
  have C := (remaining ht hs).trans bs
  have q : (z.y t)^2 ∈ joint 1 K (1/5) (269/50) :=
    ⟨l,t,p,s,z,ht.1,hp,hs,iz,H,B,C,rfl⟩
  have high := simple_ceiling (by norm_num) (by norm_num) (by norm_num) _ q
  have d := capped_cross ht.1 hp H.a_cont (by norm_num) B
  rw [H.source ht.1 hp,iz.1] at d
  have loss := H.loss ht.1
  simp only [population,iz.1,iz.2.1,iz.2.2.1,iz.2.2.2] at loss
  have b : 0 ≤ fluence z.b l t := intervalIntegral.integral_nonneg ht.1 fun _ _ => sq_nonneg _
  have low : (z.x t)^2 + 10*(1-z.x t)^2 ≤ 1 := by
    linarith only [loss,b,d,sq_nonneg (z.a t),sq_nonneg (z.b t),sq_nonneg (z.y t)]
  exact ⟨by nlinarith only [low],by nlinarith only [low],by norm_num at high; linarith only [high]⟩

private def reserve (q x a b y : ℝ) : ℝ :=
  (x-19/20)^2 + (a-79/2000*q*b)^2 + (1+q^2/400-(79/2000*q)^2)*b^2 + (1+q^2/400)*y^2

private def changeRate (x a b y p s : ℝ) : ℝ :=
  -159/40*a^2-3/100*b^2+283/1000*a*b+p*(19/10*a-79/1000*x*b)+79/1000*s*y*a

private theorem young (t a c : ℝ) (hc : 0 < c) : t*a ≤ c*t^2+a^2/(4*c) := by
  have h := sq_nonneg (2*c*t-a)
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [h]

private theorem mixed (x a b : ℝ) (lo : 4/5 ≤ x) (hi : x ≤ 1) :
    (283/1000-1501/4800*x)*(a*b) ≤ 1/50*(a^2+b^2) := by
  rcases le_total 0 (a*b) with h | h
  · have H := mul_le_mul_of_nonneg_right (show 283/1000-1501/4800*x ≤ 1/25
      by linarith only [lo]) h
    linarith only [H,sq_nonneg (a-b)]
  · have H := mul_le_mul_of_nonpos_right (show -1/25 ≤ 283/1000-1501/4800*x
      by linarith only [hi]) h
    linarith only [H,sq_nonneg (a+b)]

private theorem rate (x a b y p s : ℝ) (lo : 4/5 ≤ x) (hi : x ≤ 1) (out : y^2 ≤ 1/15) :
    changeRate x a b y p s ≤ (1/2)^2*(24/25*p^2)+11/20000*s^2 := by
  have hp := young p (19/10*a-79/1000*x*b) (6/25) (by norm_num)
  have hs := young s (79/1000*y*a) (11/20000) (by norm_num)
  have hx := mul_le_mul_of_nonneg_right (show x^2 ≤ 1 by nlinarith only [lo,hi]) (sq_nonneg b)
  have hy := mul_le_mul_of_nonneg_right out (sq_nonneg a)
  unfold changeRate
  linear_combination hp + hs + mixed x a b lo hi + (79/1000)^2/(4*(6/25))*hx +
    (79/1000)^2/(4*(11/20000))*hy + (721/132000)*sq_nonneg a + (3359/960000)*sq_nonneg b

theorem weighted {q : ℝ} (ratio : K*q = 25) (small : q^2 ≤ 1)
    (hlr : l ≤ r) (hp : Continuous p) (hs : Continuous s)
    (iz : Prepared z l) (hz : Motion 1 K p s l r z)
    (bp : fluence p l r ≤ 1/5) (bs : fluence s l r ≤ 269/50) :
    (1+q^2/400)*(z.y r)^2 ≤ (1/20)^2+6/25*(1/5)+11/20000*(269/50) := by
  let V := fun t => reserve q (z.x t) (z.a t) (z.b t) (z.y t)
  let D := fun t => changeRate (z.x t) (z.a t) (q*z.b t) (q*z.y t) (p t) (s t) -
    (1-q^2)/40*(z.b t)^2
  have hd (t : ℝ) (ht : t ∈ Icc l r) : HasDerivWithinAt V (D t) (Icc l r) t := by
    have ha := hz.first t ht
    have hb := hz.second t ht
    refine ((((((hz.input t ht).sub_const (19/20)).pow 2).add
      ((ha.sub (hb.const_mul (79/2000*q))).pow 2)).add
      ((hb.pow 2).const_mul (1+q^2/400-(79/2000*q)^2))).add
      (((hz.output t ht).pow 2).const_mul (1+q^2/400))).congr_deriv ?_
    unfold D changeRate
    simp only [Pi.sub_apply]
    linear_combination (q/200*z.a t*z.b t-79/1000*((z.a t)^2-(z.b t)^2))*ratio
  have cx : ContinuousOn z.x (Icc l r) := fun t ht => (hz.input t ht).continuousWithinAt
  have cy : ContinuousOn z.y (Icc l r) := fun t ht => (hz.output t ht).continuousWithinAt
  have ca := hz.a_cont
  have cb := hz.b_cont
  have cd : ContinuousOn D (Icc l r) := by unfold D changeRate; fun_prop
  have H := Rigidity.integrate (11/20000) (1/2) hlr cd
    (continuousOn_const (c := (24:ℝ)/25) |>.mul (hp.continuousOn.pow 2))
    (hs.continuousOn.pow 2) hd (by
      intro t ht
      obtain ⟨a,b,c⟩ := endpoints hp hs iz hz bp bs ht
      have y : (q*z.y t)^2 ≤ 1/15 := by
        rw [mul_pow]
        exact (mul_le_of_le_one_left (sq_nonneg _) small).trans c
      have price := rate _ (z.a t) (q*z.b t) _ (p t) (s t) a b y
      simp only [Pi.mul_apply,Pi.pow_apply,D,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
      exact (sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr small) (by norm_num))
        (sq_nonneg _))).trans price)
  have base : V l = (1/20)^2 := by
    simp only [V,reserve,iz.1,iz.2.1,iz.2.2.1,iz.2.2.2]
    norm_num
  have lower : (1+q^2/400)*(z.y r)^2 ≤ V r := by
    unfold V reserve
    linarith only [sq_nonneg (z.x r-19/20),sq_nonneg (z.a r-79/2000*q*z.b r),
      sq_nonneg (z.b r),sq_nonneg (q*z.b r)]
  simp only [Pi.mul_apply,Pi.pow_apply,intervalIntegral.integral_const_mul,base] at H
  unfold fluence at bp bs
  linarith only [H,bp,bs,lower]

theorem comparison (hlr : l ≤ r) (hp : Continuous p) (hs : Continuous s)
    (iz : Prepared z l) (hz : Motion 1 25 p s l r z)
    (bp : fluence p l r ≤ 1/5) (bs : fluence s l r ≤ 269/50) :
    (z.y r)^2 ≤ 4/75 := by
  linarith only [weighted (q := 1) (by norm_num) (by norm_num) hlr hp hs iz hz bp bs]

end
end Chain.Contrast
