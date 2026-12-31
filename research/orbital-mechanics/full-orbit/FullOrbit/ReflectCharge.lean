import FullOrbit.BudgetCore

/-! An ordered-pair estimate can be integrated using only the product rule
for absolutely continuous functions. -/

noncomputable section
namespace FullOrbit.Reflect
open Real Set MeasureTheory

variable {q A B S f : ℝ → ℝ} {a b d : ℝ}

def cost (q f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0:ℝ)..s, f t * deriv q t

/-- Cost of the two slack terms integrated up to the later time. -/
def charge (q S : ℝ → ℝ) (s : ℝ) : ℝ := S s * q s + cost q S s

lemma cost_int (hd : 0 ≤ d) (hq : AbsolutelyContinuousOnInterval q 0 d)
    (cf : ContinuousOn f (Icc 0 d)) :
    IntervalIntegrable (fun s => f s * deriv q s) volume 0 d :=
  hq.intervalIntegrable_deriv.continuousOn_mul (by rwa [uIcc_of_le hd])

lemma cost_nonneg (hd : 0 ≤ d) (hq : AbsolutelyContinuousOnInterval q 0 d)
    (hn : ∀ s ∈ Ioo 0 d, 0 ≤ deriv q s) (cf : ContinuousOn f (Icc 0 d))
    (hf : ∀ s ∈ Ioo 0 d, 0 ≤ f s) : 0 ≤ cost q f d := by
  have hh := intervalIntegral.integral_mono_on_of_le_Ioo hd
    (intervalIntegrable_const (c := (0:ℝ))) (cost_int hd hq cf)
    (fun s hs => mul_nonneg (hf s hs) (hn s hs))
  simpa [cost] using hh

lemma charge_cont (hq : AbsolutelyContinuousOnInterval q 0 d) (cs : Continuous S) :
    ContinuousOn (charge q S) (uIcc 0 d) := by
  have hi := hq.intervalIntegrable_deriv.continuousOn_mul cs.continuousOn
  have ac : AbsolutelyContinuousOnInterval (cost q S) 0 d :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  exact (cs.continuousOn.mul hq.continuousOn).add ac.continuousOn

lemma charge_cost (hq : AbsolutelyContinuousOnInterval q 0 d) (cs : Continuous S) :
    cost q (charge q S) d = q d * cost q S d := by
  have hi := hq.intervalIntegrable_deriv.continuousOn_mul cs.continuousOn
  have ac : AbsolutelyContinuousOnInterval (cost q S) 0 d :=
    hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  refine Eq.trans ?_ ((hq.integral_deriv_mul_eq_sub ac).trans (by simp [cost]))
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hi.ae_hasDerivAt_integral] with s hd hs
  have he : deriv (cost q S) s = S s * deriv q s :=
    (hd (uIoc_subset_uIcc hs) 0 (by simp)).deriv
  rw [he,charge]
  ring

lemma charged (hd : 0 ≤ d) (hq : AbsolutelyContinuousOnInterval q 0 d)
    (hn : ∀ s ∈ Ioo 0 d, 0 ≤ deriv q s) (h1 : q d ≤ 1)
    (ca : Continuous A) (cb : Continuous B) (cs : Continuous S)
    (cf : ContinuousOn f (Icc 0 d)) (ha : 0 < a) (hb : 0 ≤ b)
    (wa : cost q A d < 1) (wb : cost q B d ≤ 1)
    (hs : ∀ s ∈ Ioo 0 d, 0 ≤ S s)
    (hf : ∀ s ∈ Ioo 0 d, f s ≤ a*A s + b*B s - S s + charge q S s) :
    cost q f d < a+b := by
  have ia := (cost_int hd hq ca.continuousOn).const_mul a
  have ib := (cost_int hd hq cb.continuousOn).const_mul b
  have is := cost_int hd hq cs.continuousOn
  have ic := hq.intervalIntegrable_deriv.continuousOn_mul (charge_cont hq cs)
  calc
    _ ≤ a*cost q A d + b*cost q B d - cost q S d + cost q (charge q S) d := by
      unfold cost
      rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ia ib,← intervalIntegral.integral_sub (ia.add ib) is,
        ← intervalIntegral.integral_add ((ia.add ib).sub is) ic]
      apply intervalIntegral.integral_mono_on_of_le_Ioo hd (cost_int hd hq cf)
        (((ia.add ib).sub is).add ic)
      intro s hu
      linarith only [mul_le_mul_of_nonneg_right (hf s hu) (hn s hu)]
    _ < a+b := by
      rw [charge_cost hq cs]
      have h := cost_nonneg hd hq hn cs.continuousOn hs
      linarith only [mul_le_mul_of_nonneg_right h1 h,mul_lt_mul_of_pos_left wa ha,
        mul_le_mul_of_nonneg_left wb hb]

end FullOrbit.Reflect
