import FullOrbit.LambdaWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! No filtered derivative is necessary on the shortest prefixes. -/
noncomputable section
namespace FullOrbit.Lambda
open Set Real MeasureTheory

variable {L t s : ℝ} {X Y : Arc L}

lemma ker_upper (s : ℝ) : ker s ≤ s^2 / 2 := by
  rw [ker_sq]
  have h := pow_le_pow_left₀ (abs_nonneg (sin (s/2))) abs_sin_le_abs 2
  rw [sq_abs,sq_abs] at h
  linarith

lemma ker_lower (hs : 0 ≤ s) (ht : s ≤ 7/5) : 2*s^2/5 ≤ ker s := by
  have hh : 9*s/20 ≤ sin (s/2) := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs ht 2) hs
    linarith only [h, hs, sin_ge_sub_cube (show 0 ≤ s/2 by positivity)]
  rw [ker_sq]
  linarith only [pow_le_pow_left₀ (by positivity) hh 2,sq_nonneg s]

lemma rho_lower (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hs : s ∈ Icc 0 L) : 1-s^2/2 ≤ rho X Y s := by
  have i := hm.intervalIntegrable_deriv.mono_set (show uIcc 0 s ⊆ uIcc 0 L by
    rw [uIcc_of_le X.ht,uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hs.1
    (i.continuousOn_mul (ker_cont s).continuousOn) (i.const_mul (s^2/2))
    (fun z hz => mul_le_mul_of_nonneg_right
      ((ker_upper _).trans (show (s-z)^2/2 ≤ s^2/2 by nlinarith [hz.1,hz.2]))
      (Budget.nonneg X Y z ⟨hz.1,hz.2.trans_le hs.2⟩))
  rw [intervalIntegral.integral_const_mul,← Budget.mean hm hs] at he
  linarith only [he, mul_le_mul_of_nonneg_left (Budget.total hm hs).le (sq_nonneg s)]

private lemma poly (hs : s ∈ Icc 0 t) (ht : t ≤ 7/5) :
    (t-s)^2*s^2/2 ≤ (2*t^2/5)*(1-s^2/2) := by
  have u := hs.1
  have v := hs.2
  rcases le_total s 1 with h|h
  · have h₀ : (t-s)*s ≤ t*7/20 := by
      nlinarith [sq_nonneg (t-2*s)]
    have h₁ := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr v) u) h₀ 2
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u h 2) (sq_nonneg t)
    linarith only [h₁,h₂,sq_nonneg t]
  have h₀ : (t-s)^2 ≤ (4/5)*(1-s^2/2) := by
    have he := pow_le_pow_left₀ (sub_nonneg.mpr v) (show t-s ≤ 7/5-s by linarith) 2
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (v.trans ht))]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u v 2) (sq_nonneg (t-s))
  linarith only [h₁,mul_le_mul_of_nonneg_right h₀ (sq_nonneg t)]

lemma short_kernel (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Ioc 0 L) (small : t ≤ 7/5) (hs : s ∈ Icc 0 t) :
    2*ker (t-s)*ker s ≤ ker t * rho X Y s := by
  have h₁ := mul_le_mul (ker_upper (t-s)) (ker_upper s) (ker_nn s) (by positivity)
  have h₂ := mul_le_mul (ker_lower ht.1.le small)
    (rho_lower hm (show s ∈ Icc 0 L from ⟨hs.1,hs.2.trans ht.2⟩))
    (show 0 ≤ 1 - s^2/2 by nlinarith [pow_le_pow_left₀ hs.1 (hs.2.trans small) 2])
    (ker_nn t)
  linarith only [h₁,h₂,poly hs small]

lemma short_strict (h : L < 2*π) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (ht : t ∈ Ioc 0 L) (small : t ≤ 7/5) :
    feedback X Y 0 t t ker < ker t := by
  have hh := Ioc_subset_Icc_self ht
  have i := hm.intervalIntegrable_deriv.mono_set (show uIcc 0 t ⊆ uIcc 0 L by
    rw [uIcc_of_le X.ht,uIcc_of_le ht.1.le]; exact Icc_subset_Icc_right ht.2)
  have he : feedback X Y 0 t t ker ≤ ∫ s in (0:ℝ)..t, ker t * deriv (m X Y) s := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1.le
      (fb_int hm (left_mem_Icc.mpr X.ht) hh t cker.continuousOn) (i.const_mul _) ?_
    intro s hs
    have hc : s ∈ Icc 0 L := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    have hr : 0 ≤ R X Y s := by
      have := X.pos s hc
      have := Y.pos s hc
      unfold R
      positivity
    have h₁ := mul_le_mul_of_nonneg_right
      (short_kernel hm ht small (Ioo_subset_Icc_self hs)) hr
    have h₂ := mul_le_mul_of_nonneg_left (radial X Y hc) (ker_nn t)
    have h₃ : ker (t-s)*R X Y s*ker s ≤ ker t := by linarith only [h₁,h₂]
    dsimp only [gain]
    linarith only [mul_le_mul_of_nonneg_right h₃
      (Budget.nonneg X Y s ⟨hs.1,hs.2.trans_le ht.2⟩)]
  rw [intervalIntegral.integral_const_mul] at he
  exact he.trans_lt ((mul_lt_mul_of_pos_left (Budget.total hm hh)
    (ker_pos ht.1 (ht.2.trans_lt h))).trans_eq (mul_one _))

lemma small_no_clamp (h : L < 2*π) (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (p : TripleBound X Y) (T : Test (field X Y)) (ht : t ∈ Ioc 0 L)
    (small : t ≤ 7/5) (k : T.k 0 = 0) (v : T.v 0 = 0) (j : 0 < T.j 0)
    (kt : T.k t = 0) (vt : T.v t = 0) (nn : ∀ s ∈ Ioc 0 t, 0 ≤ T.k s) : False := by
  have hb := param_nonneg T h hm ht k v kt vt nn
  have hh := Ioc_subset_Icc_self ht
  have he := feedback_order hm le_rfl ht.1.le ht.2 t T.ck
    (((cker.continuousOn (s := Icc (0:ℝ) L)).const_mul (T.j 0)).add
      ((response_cont X Y).const_mul T.b)) (fun s hs => by
        dsimp only [Pi.add_apply]
        rw [mul_comm (T.j 0)]
        exact test_le T hm ht k v nn hs)
  change feedback X Y 0 t t T.k ≤ feedback X Y 0 t t
    (fun s => T.j 0*ker s+T.b*response X Y s) at he
  rw [feedback_sum hm (left_mem_Icc.mpr X.ht) hh _ cker.continuousOn
    (response_cont X Y)] at he
  linarith only [he,T.forward hh hm k v,kt,
    mul_lt_mul_of_pos_left (short_strict h hm ht small) j,
    mul_le_mul_of_nonneg_left (p t ht).le hb]

end FullOrbit.Lambda
