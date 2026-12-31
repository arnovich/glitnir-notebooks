import Transfer

/-! # What a pair of finite drives tells us

An experiment supplies integrated occupations A, B and overlap J. Its
two endpoint displacements and its middle overlap obey three independent
integral inequalities. No pulse shape assumption enters these tests. -/

namespace Chain
open Set MeasureTheory
noncomputable section

variable {l r g K P S : ℝ} {a b : ℝ → ℝ}

/-- Integrating a square, with arbitrary real multipliers. -/
theorem integrated_residual (hlr : l ≤ r) (ha : ContinuousOn a (Icc l r))
    (hb : ContinuousOn b (Icc l r)) (u v : ℝ) :
    fluence (fun t => u*a t-v*b t) l r =
      u^2*fluence a l r + v^2*fluence b l r - 2*u*v*cross a b l r := by
  let f := fun t => u^2*(a t)^2
  let q := fun t => v^2*(b t)^2
  let k := fun t => 2*u*v*(a t*b t)
  have hc : ContinuousOn f (Icc l r) := continuousOn_const.mul (ha.pow 2)
  have hd : ContinuousOn q (Icc l r) := continuousOn_const.mul (hb.pow 2)
  have hk : ContinuousOn k (Icc l r) := continuousOn_const.mul (ha.mul hb)
  have eq : fluence (fun t => u*a t-v*b t) l r = ∫ t in l..r, f t+q t-k t := by
    refine intervalIntegral.integral_congr ?_
    intro t _
    unfold f q k
    ring
  have hfq : IntervalIntegrable (fun t => f t+q t) volume l r :=
    (hc.add hd).intervalIntegrable_of_Icc hlr
  rw [eq,intervalIntegral.integral_sub hfq (hk.intervalIntegrable_of_Icc hlr),
    intervalIntegral.integral_add (hc.intervalIntegrable_of_Icc hlr)
      (hd.intervalIntegrable_of_Icc hlr)]
  unfold f q k
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  rfl

theorem square_integral (hlr : l ≤ r) (ha : ContinuousOn a (Icc l r))
    (hb : ContinuousOn b (Icc l r)) (u v : ℝ) :
    2*u*v*cross a b l r ≤ u^2*fluence a l r + v^2*fluence b l r := by
  apply sub_nonneg.mp
  rw [← integrated_residual hlr ha hb u v]
  exact intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _

theorem capped_cross (hlr : l ≤ r) (ha : Continuous a)
    (hb : ContinuousOn b (Icc l r)) (hP : 0 < P) (h : fluence a l r ≤ P) :
    (cross a b l r)^2 ≤ P*fluence b l r := by
  apply le_of_mul_le_mul_left _ hP
  linear_combination square_integral hlr ha.continuousOn hb (cross a b l r) P +
    (cross a b l r)^2 * h

theorem Motion.source {p s : ℝ → ℝ} {z : Amplitudes} (hz : Motion g K p s l r z)
    (hlr : l ≤ r) (hp : Continuous p) : cross p z.a l r = z.x l - z.x r := by
  have hd : ∀ t ∈ Icc l r, HasDerivWithinAt (fun t => -z.x t)
      (p t*z.a t) (Icc l r) t := fun t ht => by
    exact (hz.input t ht).neg.congr_deriv (neg_neg _)
  rw [cross,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr
    (f := fun t => -z.x t) (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    ((hp.continuousOn.mul hz.a_cont).intervalIntegrable_of_Icc hlr)]
  ring

/-- A finite collection of necessary scalar constraints.
Here x is the terminal source amplitude and z is the terminal output population. -/
structure Record (g K P S x z A B J : ℝ) : Prop where
  total : x^2 + z + 2*g*(A+B) ≤ 1
  flow : z + 2*g*B ≤ 2*K*J
  input : (1-x)^2 ≤ P*A
  output : z ≤ S*B
  overlap : 2*(2*K)*(S+2*g)*J ≤ (2*K)^2*A + (S+2*g)^2*B

theorem observations (hP : 0 < P) (hS : 0 < S) {z : ℝ} (hz : z ∈ joint g K P S) :
    ∃ x A B J, Record g K P S x z A B J := by
  obtain ⟨l,r,p,s,w,hlr,hp,hs,⟨hx,ha,hb,hy⟩,hw,bp,bs,rfl⟩ := hz
  have loss := hw.loss hlr
  have flow := hw.flow hlr
  simp only [population,right,hx,ha,hb,hy] at loss flow
  refine ⟨w.x r, fluence w.a l r, fluence w.b l r, cross w.a w.b l r, ?_, ?_, ?_, ?_,
    square_integral hlr hw.a_cont hw.b_cont _ _⟩
  · linarith only [loss,sq_nonneg (w.a r),sq_nonneg (w.b r)]
  · linarith only [flow,sq_nonneg (w.b r)]
  · simpa only [hw.source hlr hp,hx] using capped_cross hlr hp hw.a_cont hP bp
  · simpa only [hw.signal hlr hs,hy,sub_zero] using capped_cross hlr hs hw.b_cont hS bs

end
end Chain
