import Pair.Response

/-! # Integrating the dynamic test

The exponential factor is controlled by the two actual expenditures,
without any dependence on the length of the experiment. -/
namespace Chain.Assist
open Set MeasureTheory
noncomputable section

variable {g K S P H l r : ℝ} {p s : ℝ → ℝ} {z : Amplitudes}

private def growth (H l : ℝ) (p s : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (H*(fluence p l t+fluence s l t))

private theorem cost_d (hp : Continuous p) (l t : ℝ) :
    HasDerivAt (fluence p l) ((p t)^2) t := by
  have hc := hp.pow 2
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable l t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private theorem growth_d (hp : Continuous p) (hs : Continuous s) (H l t : ℝ) :
    HasDerivAt (growth H l p s) (growth H l p s t*(H*((p t)^2+(s t)^2))) t :=
  (((cost_d hp l t).add (cost_d hs l t)).const_mul H).exp

private theorem partial_spending (hp : Continuous p) {t : ℝ} (ht : t ∈ Icc l r) :
    fluence p l t ≤ fluence p l r := by
  have h : ∀ a b, IntervalIntegrable (fun t => (p t)^2) volume a b := (hp.pow 2).intervalIntegrable
  have he : fluence p l t+fluence p t r = fluence p l r :=
    intervalIntegral.integral_add_adjacent_intervals (h l t) (h t r)
  have hn : 0 ≤ fluence p t r := intervalIntegral.integral_nonneg ht.2 fun _ _ => sq_nonneg _
  exact (le_add_of_nonneg_right hn).trans_eq he

namespace Tuning
variable (b : Tuning g K S)

private theorem integrated (hlr : l ≤ r) (hp : Continuous p)
    (hs : Continuous s) (hz : Motion g K p s l r z) (Y : ℝ)
    (bp : fluence p l r ≤ P) (bs : fluence s l r ≤ S) :
    b.test z Y l ≤ Real.exp (b.speed*(P+S)) * (b.test z Y r +
      b.penalty*(fluence (b.first z) l r + fluence (b.last s z Y) l r)) := by
  let B := Real.exp (b.speed*(P+S))
  let W := growth b.speed l p s
  let f := b.test z Y
  let d := fun t => W t*(b.speed*((p t)^2+(s t)^2))*f t+W t*b.rate p s z Y t
  have hB (t : ℝ) (ht : t ∈ Icc l r) : W t ≤ B :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (add_le_add
      ((partial_spending hp ht).trans bp) ((partial_spending hs ht).trans bs)) (b.speed_pos).le)
  have hD (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivWithinAt (fun t => W t*f t) (d t) (Icc l r) t :=
    (growth_d hp hs _ _ t).hasDerivWithinAt.mul (b.test_rate hz Y t ht)
  have hw : ContinuousOn W (Icc l r) :=
    fun t _ => (growth_d hp hs _ _ t).continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Icc l r) := fun t ht => (b.test_rate hz Y t ht).continuousWithinAt
  have ce : ContinuousOn (b.first z) (Icc l r) := hz.a_cont.sub (continuousOn_const.mul hz.b_cont)
  have cv : ContinuousOn (b.last s z Y) (Icc l r) := continuousOn_const.mul
    ((continuousOn_const.mul hs.continuousOn).sub (continuousOn_const.mul hz.b_cont))
  have hd : ContinuousOn d (Icc l r) := by
    have cx : ContinuousOn z.x (Icc l r) := fun t ht => (hz.input t ht).continuousWithinAt
    have cy : ContinuousOn z.y (Icc l r) := fun t ht => (hz.output t ht).continuousWithinAt
    have ca := hz.a_cont
    simp only [d,rate]
    fun_prop
  have hi : -(B*b.penalty)*(fluence (b.first z) l r+fluence (b.last s z Y) l r) ≤
      ∫ t in l..r, d t := by
    have ie : IntervalIntegrable (fun t => (b.first z t)^2) volume l r :=
      (ce.pow 2).intervalIntegrable_of_Icc hlr
    have iv : IntervalIntegrable (fun t => (b.last s z Y t)^2) volume l r :=
      (cv.pow 2).intervalIntegrable_of_Icc hlr
    unfold fluence
    rw [← intervalIntegral.integral_add ie iv,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hlr ((ie.add iv).const_mul _)
      (hd.intervalIntegrable_of_Icc hlr)
    intro t ht
    have hw' : 0 < W t := Real.exp_pos _
    have hs' := b.penalty_pos
    unfold d f
    linear_combination W t * b.lower_rate p s z Y t +
      b.penalty*((b.first z t)^2+(b.last s z Y t)^2) * hB t ht
  have h₀ : W l = 1 := by simp [W,growth,fluence]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlr (f := fun t => W t*f t)
    (hw.mul hf) (fun t ht => (hD t (Ioo_subset_Icc_self ht)).hasDerivAt
      (Icc_mem_nhds ht.1 ht.2)) (hd.intervalIntegrable_of_Icc hlr),h₀,one_mul] at hi
  have ha := b.pos
  have fr : 0 ≤ f r := by unfold f test; positivity
  change f l ≤ B * (f r+_)
  linear_combination hi + f r * hB r (right_mem_Icc.mpr hlr)

def conversion : ℝ := b.end_cost + b.penalty/(2*g) + b.penalty*(b.m*S)^2/b.d

theorem conversion_pos (hg : 0 < g) : 0 < b.conversion := by
  have hc := b.end_cost_pos
  have hd := b.cost
  have hv := b.penalty_pos
  unfold conversion
  positivity

theorem transport (hlr : l ≤ r) (hg : 0 < g) (hS : 0 < S)
    (hp : Continuous p) (hs : Continuous s) (hz : Motion g K p s l r z)
    (iz : Prepared z l) (bp : fluence p l r ≤ P) (bs : fluence s l r ≤ S) :
    b.α ≤ Real.exp (b.speed*(P+S)) * b.conversion *
      (1-(b.u+b.d/S)*(z.y r)^2) := by
  have H := (b.initial iz _).trans (b.integrated hlr hp hs hz (z.y r) bp bs)
  apply H.trans
  rw [mul_assoc (Real.exp _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hc := b.conversion_pos hg
  have h₁ := b.end_cost_pos
  have hv := b.penalty_pos
  have hm := b.mpos
  have hd := b.cost
  have hu := zero_lt_one.trans_le b.high
  have hR : 0 ≤ b.remainder z r := by unfold remainder; positivity
  have hE : 0 ≤ fluence (b.first z) l r :=
    intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _
  have hV : 0 ≤ fluence (b.last s z (z.y r)) l r :=
    intervalIntegral.integral_nonneg hlr fun _ _ => sq_nonneg _
  have a : b.end_cost ≤ b.conversion := by
    unfold conversion
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have d : b.penalty ≤ b.conversion * (2*g) := by
    apply (div_le_iff₀ (by positivity)).mp
    unfold conversion
    exact (le_add_of_nonneg_left h₁.le).trans (le_add_of_nonneg_right (by positivity))
  have f : b.penalty ≤ b.conversion * (b.d/(b.m*S)^2) := by
    apply (div_le_iff₀ (by positivity)).mp
    rw [div_div_eq_mul_div]
    unfold conversion
    exact le_add_of_nonneg_left (by positivity)
  linear_combination b.final z r + b.conversion * b.ledger hlr hS hs hz iz bs +
    b.remainder z r * a + fluence (b.first z) l r * d +
    fluence (b.last s z (z.y r)) l r * f

end Tuning
end
end Chain.Assist
