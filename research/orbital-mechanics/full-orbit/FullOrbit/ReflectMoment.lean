import FullOrbit.ReflectOrder

/-!
Symmetrize an angular moment about π, apply the cross-product inequality
pointwise and integrate twice. The second integration uses only linearity.
-/

noncomputable section
namespace FullOrbit.Reflect
open Real Set MeasureTheory intervalIntegral

def moment (r : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in (0:ℝ)..s, ker (s-x) * r x

variable {s d : ℝ} {r : ℝ → ℝ}

private lemma extend (hs : s ∈ Icc 0 d) (c : ContinuousOn r (Icc 0 d)) :
    ContinuousOn (fun x => K (s-x)*r x) (Icc 0 (2*π)) := by
  have cg : ContinuousOn (fun x => r (min x d)) (Icc 0 (2*π)) := by
    refine c.comp (continuous_id.min continuous_const).continuousOn ?_
    intro x hx
    exact ⟨le_min hx.1 (hs.1.trans hs.2),min_le_right _ _⟩
  have cf : Continuous (fun x => K (s-x)) := by unfold K ker; fun_prop
  refine (cf.continuousOn.mul cg).congr ?_
  intro x hx
  rcases le_total x d with h|h
  · simp [min_eq_left h]
  simp [k_zero (sub_nonpos.mpr (hs.2.trans h))]

private lemma shift (f : ℝ → ℝ) (c : ContinuousOn f (Icc 0 (2*π))) :
    ContinuousOn (fun z => f (π-z) + f (π+z)) (Icc 0 π) ∧
    (∫ z in (0:ℝ)..π, f (π-z)+f (π+z)) = ∫ x in (0:ℝ)..2*π, f x := by
  have p := pi_pos
  have ca : ContinuousOn (fun z => f (π-z)) (Icc 0 π) := by
    refine c.comp (continuous_const.sub continuous_id).continuousOn ?_
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  have cb : ContinuousOn (fun z => f (π+z)) (Icc 0 π) := by
    refine c.comp (continuous_const.add continuous_id).continuousOn ?_
    intro x hx
    constructor <;> linarith [hx.1,hx.2]
  refine ⟨ca.add cb,?_⟩
  rw [integral_add (ca.intervalIntegrable_of_Icc p.le) (cb.intervalIntegrable_of_Icc p.le),
    integral_comp_sub_left, integral_comp_add_left,sub_self,sub_zero,add_zero,← two_mul]
  have i := c.intervalIntegrable_of_Icc (μ := volume) (by linarith : 0 ≤ 2*π)
  apply integral_add_adjacent_intervals
  · exact i.mono_set (by rw [uIcc_of_le p.le,uIcc_of_le (by linarith : 0 ≤ 2*π)]
                         exact Icc_subset_Icc_right (by linarith))
  exact i.mono_set (by rw [uIcc_of_le (by linarith : π ≤ 2*π),uIcc_of_le (by linarith : 0 ≤ 2*π)]
                       exact Icc_subset_Icc_left p.le)

private lemma full (hd : d < 2*π) (hs : s ∈ Icc 0 d) (c : ContinuousOn r (Icc 0 d)) :
    (∫ x in (0:ℝ)..2*π, K (s-x)*r x) = moment r s := by
  have h := hs.2.trans hd.le
  have i := extend hs c
  have a := (i.mono (Icc_subset_Icc_right h)).intervalIntegrable_of_Icc (μ := volume) hs.1
  have b := (i.mono (Icc_subset_Icc_left hs.1)).intervalIntegrable_of_Icc (μ := volume) h
  have z : (∫ x in s..2*π, K (s-x)*r x) = 0 := by
    refine Eq.trans (integral_congr (g := fun _ => 0) ?_) (by simp)
    rw [uIcc_of_le h]
    intro x hx
    simp [k_zero (sub_nonpos.mpr hx.1)]
  rw [← integral_add_adjacent_intervals a b,z,add_zero,moment]
  apply integral_congr
  rw [uIcc_of_le hs.1]
  intro x hx
  dsimp
  rw [k_eq (sub_nonneg.mpr hx.2)]

lemma weighted_moment (hd : d < 2*π) (hs : s ∈ Icc 0 d) (c : ContinuousOn r (Icc 0 d)) :
    IntervalIntegrable (weighted r s) volume 0 π ∧
    (∫ z in (0:ℝ)..π, weighted r s z) = moment r s := by
  obtain ⟨ci,hi⟩ := shift _ (extend hs c)
  have he : weighted r s = fun z =>
      K (s-(π-z))*r (π-z)+K (s-(π+z))*r (π+z) := by
    ext z
    rw [weighted,sub_sub_eq_add_sub,sub_add_eq_sub_sub]
    ring_nf
  rw [he]
  exact ⟨ci.intervalIntegrable_of_Icc pi_pos.le,hi.trans (full hd hs c)⟩

lemma reference_moment (hd : d < 2*π) (hs : s ∈ Icc 0 d) :
    IntervalIntegrable (reference s) volume 0 π ∧
    (∫ z in (0:ℝ)..π, reference s z) = moment ker s := by
  have he : reference s = weighted ker s := by
    ext z
    simp only [reference,pair,weighted,ker,cos_pi_sub,cos_add,cos_pi,sin_pi,zero_mul,sub_zero,neg_one_mul,add_mul]
  rw [he]
  exact weighted_moment hd hs (by unfold ker; fun_prop)

private lemma mean_order {a b c e : ℝ → ℝ}
    (ia : IntervalIntegrable a volume 0 π) (ib : IntervalIntegrable b volume 0 π)
    (ic : IntervalIntegrable c volume 0 π) (ie : IntervalIntegrable e volume 0 π)
    (h : ∀ x ∈ Icc 0 π, ∀ y ∈ Icc 0 π, a x*b y+a y*b x ≤ c x*e y+c y*e x) :
    (∫ x in (0:ℝ)..π, a x)*(∫ x in (0:ℝ)..π, b x) ≤
    (∫ x in (0:ℝ)..π, c x)*(∫ x in (0:ℝ)..π, e x) := by
  let I := fun f : ℝ → ℝ => ∫ x in (0:ℝ)..π, f x
  have first (x : ℝ) (hx : x ∈ Icc 0 π) : a x*I b+I a*b x ≤ c x*I e+I c*e x := by
    have hh := integral_mono_on pi_pos.le
      ((ib.const_mul (a x)).add (ia.mul_const (b x)))
      ((ie.const_mul (c x)).add (ic.mul_const (e x))) (h x hx)
    rw [integral_add (ib.const_mul _) (ia.mul_const _),
      integral_add (ie.const_mul _) (ic.mul_const _),intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const] at hh
    exact hh
  have hh := integral_mono_on pi_pos.le
    ((ia.mul_const (I b)).add (ib.const_mul (I a)))
    ((ic.mul_const (I e)).add (ie.const_mul (I c))) first
  rw [integral_add (ia.mul_const _) (ib.const_mul _),
    integral_add (ic.mul_const _) (ie.const_mul _),intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul] at hh
  unfold I at hh
  linarith only [hh]

theorem transfer (R : Shape d r) (hd : d < 2*π) (hs : s ∈ Icc 0 d) :
    moment r s * moment ker d ≤ moment r d * moment ker s := by
  have hp := right_mem_Icc.mpr (hs.1.trans hs.2)
  obtain ⟨ia,ha⟩ := weighted_moment hd hs R.cont
  obtain ⟨ib,hb⟩ := reference_moment hd hp
  obtain ⟨ic,hc⟩ := weighted_moment hd hp R.cont
  obtain ⟨ie,he⟩ := reference_moment hd hs
  rw [← ha,← hb,← hc,← he]
  exact mean_order ia ib ic ie (fun _ hz _ hy => weighted_order R hd hs hz hy)

end FullOrbit.Reflect
