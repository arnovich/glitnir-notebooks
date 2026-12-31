import FullOrbit.FilterSlope

/-! The maximum along a line of fixed total angle. -/

noncomputable section
namespace FullOrbit.Lag
open Real Set

def C (t : ℝ) : ℝ := 2*π*t/(1+t^2)
def G (t : ℝ) : ℝ := 2*(1-t^2)/(1+t^2)^2
def B (t : ℝ) : ℝ := (1-t^2)/(π*t*(1+t^2))
def U (t : ℝ) : ℝ := π - 2*arctan (B t)
def H (t : ℝ) : ℝ := 1 - cos t
def E (t : ℝ) : ℝ := U t + π*t - sin (U t + π*t) - C t * H (U t)

lemma half (x : ℝ) : H x = 2*sin (x/2)^2 := by
  rw [H,sin_sq_eq_half_sub,show 2*(x/2)=x by ring]
  ring

lemma dC (t : ℝ) : HasDerivAt C (π*G t) t := by
  have x := hasDerivAt_id' t
  convert (x.const_mul (2*π)).div ((x.pow 2).const_add 1) (by dsimp; positivity) using 1
  · rfl
  unfold G
  dsimp
  field_simp
  ring

lemma factor (t : ℝ) (h : 0 < t) : C t * B t = G t := by
  unfold C G B
  field_simp

lemma angle (t : ℝ) : cos (U t/2) = B t * sin (U t/2) := by
  rw [U,show (π-2*arctan (B t))/2 = π/2-arctan (B t) by ring,
    cos_pi_div_two_sub,sin_pi_div_two_sub]
  exact (div_eq_iff (cos_arctan_pos (B t)).ne').mp
    (by rw [← tan_eq_sin_div_cos,tan_arctan])

private lemma transfer (t : ℝ) (ht : 0 < t) :
    C t * sin (U t) = G t * H (U t) := by
  have a : sin (U t) = 2*sin (U t/2)*cos (U t/2) := by
    rw [← sin_two_mul,show 2*(U t/2)=U t by ring]
  rw [a,angle,half,← factor t ht]
  ring

private lemma dU (t : ℝ) (h : t ∈ Ioc (0:ℝ) 1) :
    ∃ a : ℝ, HasDerivAt U a t ∧ 0 ≤ a := by
  have ht := h.1
  have h1 := h.2
  have hp : 0 ≤ 1-t^2 := by nlinarith
  have x := hasDerivAt_id' t
  have q := ((x.pow 2).const_sub 1).div
    ((x.const_mul π).mul ((x.pow 2).const_add 1)) (by dsimp; positivity)
  refine ⟨_,(q.arctan.const_mul 2).const_sub π,?_⟩
  dsimp
  simp only [pow_one,mul_one]
  apply neg_nonneg.mpr
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact sub_nonpos.mpr (le_trans (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by positivity)) (by positivity)) (by positivity))

private lemma dE (t : ℝ) (h : t ∈ Ioc (0:ℝ) 1) :
    ∃ c : ℝ, 0 < c ∧ HasDerivAt E (c*(H (U t+π*t) - G t * H (U t))) t := by
  obtain ⟨a,da,ha⟩ := dU t h
  have d := da.add ((hasDerivAt_id' t).const_mul π)
  refine ⟨a+π,by positivity,?_⟩
  convert (d.sub d.sin).sub ((dC t).mul (da.cos.const_sub 1)) using 1
  · rfl
  have tr := transfer t h.1
  unfold H at tr ⊢
  dsimp
  linarith only [congrArg (fun z : ℝ => z*a) tr]

private lemma sign_eq (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) :
    H (U t+π*t) - G t*H (U t) =
       H (U t)*(1-t^2)/(1+t^2)^2*(slope t-2) := by
  have ht := h.1
  have h1 := h.2
  have hp : 0 < 1-t^2 := by nlinarith
  rw [half,half,add_div,sin_add,angle]
  unfold B G slope N
  field_simp

private lemma derivative (t : ℝ) (h : t ∈ Ioo (0:ℝ) 1) :
    ∃ c : ℝ, 0 ≤ c ∧ HasDerivAt E (c*(slope t-2)) t := by
  obtain ⟨p,hp,d⟩ := dE t (Ioo_subset_Ioc_self h)
  rw [sign_eq t h,← mul_assoc] at d
  refine ⟨_,?_,d⟩
  have ht := h.1
  have h1 := h.2
  have hm : 0 < 1-t^2 := by nlinarith
  rw [half]
  positivity

private lemma continuous : ContinuousOn E (Ioc (0:ℝ) 1) := by
  intro t ht
  obtain ⟨_,_,h⟩ := dE t ht
  exact h.continuousAt.continuousWithinAt

private lemma lower (t : ℝ) (ht : 0 < t) : -(4*π*t) ≤ E t := by
  have p := arctan_lt_pi_div_two (B t)
  have ha : 0 ≤ U t := by unfold U; linarith
  have hz : C t ≤ 2*π*t := by
    exact div_le_self (by positivity) (by linarith [sq_nonneg t])
  have hc : 0 ≤ C t := by unfold C; positivity
  have hm : H (U t) ≤ 2 := by unfold H; linarith [neg_one_le_cos (U t)]
  have hs := sin_le (show 0 ≤ U t + π*t by positivity)
  unfold E
  linarith [mul_le_mul_of_nonneg_left hm hc]

lemma endpoint : E 1 = 0 := by
  norm_num [E,C,H,U,B]
  ring

lemma curve_nonneg (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) : 0 ≤ E t := by
  rcases ht.2.eq_or_lt with he|hu
  · rw [he,endpoint]
  have h := ht.1
  rcases le_total 2 (slope t) with ha|ha
  · by_contra! hneg
    let x := min t (-E t/(8*π))
    have hx : 0 < x := lt_min h (div_pos (neg_pos.mpr hneg) (by positivity))
    have hxt : x ≤ t := min_le_left _ _
    have hb : x*(8*π) ≤ -E t := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hm : MonotoneOn E (Icc x t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc x t)
        (continuous.mono (Icc_subset_Ioc hx ht.2))
      · intro y hy
        obtain ⟨_,_,d⟩ := dE y (Icc_subset_Ioc hx ht.2 (interior_subset hy))
        exact d.differentiableAt.differentiableWithinAt
      intro y hy
      rw [interior_Icc] at hy
      have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hx.trans hy.1,hy.2.trans hu⟩
      obtain ⟨_,hc,d⟩ := derivative y hy'
      rw [d.deriv]
      exact mul_nonneg hc (sub_nonneg.mpr (ha.trans (slope_antitone hy' ⟨h,hu⟩ hy.2.le)))
    linarith [lower x hx,hm (left_mem_Icc.mpr hxt) (right_mem_Icc.mpr hxt) hxt]
  · have hm : AntitoneOn E (Icc t 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t 1)
        (continuous.mono (Icc_subset_Ioc h le_rfl))
      · intro y hy
        obtain ⟨_,_,d⟩ := dE y (Icc_subset_Ioc h le_rfl (interior_subset hy))
        exact d.differentiableAt.differentiableWithinAt
      intro y hy
      rw [interior_Icc] at hy
      have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨h.trans hy.1,hy.2⟩
      obtain ⟨_,hc,d⟩ := derivative y hy'
      rw [d.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos hc
        (sub_nonpos.mpr ((slope_antitone ⟨h,hu⟩ hy' hy.1.le).trans ha))
    simpa [endpoint] using hm (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) ht.2

end FullOrbit.Lag
