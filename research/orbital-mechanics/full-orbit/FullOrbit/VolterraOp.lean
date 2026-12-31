import FullOrbit.Volterra

/-! Order and comparison estimates for signed angular increments. -/

noncomputable section
namespace FullOrbit
open Set Real MeasureTheory

variable {L p x : ℝ} {X Y : Arc L} {f g : ℝ → ℝ} {a b : ℝ}

/-- The circular Green kernel and the response to the positive source. -/
def ker (s : ℝ) : ℝ := 1 - cos s
def response (X Y : Arc L) (x : ℝ) : ℝ := ∫ s in (0:ℝ)..x, ker (x-s)*D X Y s

def feedback (X Y : Arc L) (p x t : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ s in p..x, ker (t-s)*(gain X Y s*f s)

lemma ker_sq (s : ℝ) : ker s = 2*sin (s/2)^2 := by
  rw [ker, sin_sq_eq_half_sub, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  ring

lemma ker_nn (s : ℝ) : 0 ≤ ker s := sub_nonneg.mpr (cos_le_one _)
lemma ker_le (s : ℝ) : ker s ≤ 2 := by unfold ker; linarith [neg_one_le_cos s]

lemma ker_pos {s : ℝ} (hs : 0 < s) (h : s < 2*π) : 0 < ker s := by
  have hp := sin_pos_of_pos_of_lt_pi (show 0 < s/2 by linarith) (by linarith)
  rw [ker_sq]
  positivity

lemma ker_cont (x : ℝ) : Continuous (fun s => ker (x-s)) := by unfold ker; fun_prop

lemma Dpos (X Y : Arc L) (s : ℝ) (h : s ∈ Icc 0 L) : 0 < D X Y s :=
  (field X Y).pos s h

lemma resp_int (X Y : Arc L) (hx : x ∈ Icc 0 L) :
    IntervalIntegrable (fun s => ker (x-s)*D X Y s) volume 0 x :=
  ((ker_cont x).continuousOn.mul ((cD X Y).mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1

lemma response_pos (X Y : Arc L) (h : L < 2*π) (hx : x ∈ Ioc 0 L) :
    0 < response X Y x := by
  refine intervalIntegral.integral_pos hx.1
    ((ker_cont x).continuousOn.mul ((cD X Y).mono (Icc_subset_Icc_right hx.2)))
    (fun s hs => mul_nonneg (ker_nn _) (Dpos X Y s ⟨hs.1.le,hs.2.trans hx.2⟩).le)
    ⟨0,left_mem_Icc.mpr hx.1.le,?_⟩
  rw [sub_zero]
  exact mul_pos (ker_pos hx.1 (hx.2.trans_lt h)) (Dpos X Y _ (left_mem_Icc.mpr X.ht))

lemma fb_int (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hp : p ∈ Icc 0 L) (hx : x ∈ Icc 0 L) (t : ℝ) (cf : ContinuousOn f (Icc 0 L)) :
    IntervalIntegrable (fun s => ker (t-s)*(gain X Y s*f s)) volume p x := by
  have sub := uIcc_subset_Icc hp hx
  have iu : uIcc p x ⊆ uIcc 0 L := by rwa [uIcc_of_le X.ht]
  exact (((gain_integrable hm).mono_set iu).mul_continuousOn (cf.mono sub)).continuousOn_mul
    (ker_cont t).continuousOn

lemma feedback_order (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hp : 0 ≤ p) (hpx : p ≤ x) (hx : x ≤ L) (t : ℝ)
    (cf : ContinuousOn f (Icc 0 L)) (cg : ContinuousOn g (Icc 0 L))
    (hfg : ∀ s ∈ Icc p x, f s ≤ g s) :
    feedback X Y p x t f ≤ feedback X Y p x t g := by
  have h₁ : p ∈ Icc 0 L := ⟨hp,hpx.trans hx⟩
  have h₂ : x ∈ Icc 0 L := ⟨hp.trans hpx,hx⟩
  apply intervalIntegral.integral_mono_on_of_le_Ioo hpx (fb_int hm h₁ h₂ t cf)
    (fb_int hm h₁ h₂ t cg)
  intro s hs
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hfg s (Ioo_subset_Icc_self hs)) (gain_nonneg X Y s
      ⟨hp.trans_lt hs.1,hs.2.trans_le hx⟩)) (ker_nn _)

lemma feedback_sum (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hp : p ∈ Icc 0 L) (hx : x ∈ Icc 0 L) (t : ℝ)
    (cf : ContinuousOn f (Icc 0 L)) (cg : ContinuousOn g (Icc 0 L)) (a b : ℝ) :
    feedback X Y p x t (fun s => a*f s + b*g s) =
      a*feedback X Y p x t f + b*feedback X Y p x t g := by
  unfold feedback
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((fb_int hm hp hx t cf).const_mul a)
      ((fb_int hm hp hx t cg).const_mul b)]
  exact intervalIntegral.integral_congr (fun _ _ => by ring)

lemma feedback_scale (X Y : Arc L) (p x t : ℝ) (f : ℝ → ℝ) (b : ℝ) :
    feedback X Y p x t (fun s => b*f s) = b*feedback X Y p x t f := by
  unfold feedback
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun _ _ => by ring)

lemma fb_barrier {back : Bool} (B : Barrier X Y back)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (hp : 0 ≤ p) (hpx : p ≤ x) (hx : x ≤ L) (t : ℝ) :
    feedback X Y p x t B.S < (if back then B.S p else B.S x) := by
  have h₁ : p ∈ Icc 0 L := ⟨hp,hpx.trans hx⟩
  have h₂ : x ∈ Icc 0 L := ⟨hp.trans hpx,hx⟩
  have sub := uIcc_subset_Icc h₁ h₂
  have iu : uIcc p x ⊆ uIcc 0 L := by rwa [uIcc_of_le X.ht]
  apply lt_of_le_of_lt _ (B.bound p x hp hpx hx)
  apply intervalIntegral.integral_mono_on_of_le_Ioo hpx (fb_int hm h₁ h₂ t B.cont)
    ((((gain_integrable hm).mono_set iu).const_mul 2).mul_continuousOn (B.cont.mono sub))
  intro s hs
  have hi : s ∈ Ioo 0 L := ⟨hp.trans_lt hs.1,hs.2.trans_le hx⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (ker_le _) (mul_nonneg (gain_nonneg X Y s hi)
    (B.pos _ (Ioo_subset_Icc_self hi)).le)

lemma response_cont (X Y : Arc L) : ContinuousOn (response X Y) (Icc 0 L) := by
  have primitive (f : ℝ → ℝ) (cf : ContinuousOn f (Icc 0 L)) :
      ContinuousOn (fun x => ∫ s in (0:ℝ)..x, f s) (Icc 0 L) := by
    have i : IntervalIntegrable f volume 0 L := cf.intervalIntegrable_of_Icc X.ht
    simpa only [uIcc_of_le X.ht] using
      (i.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)).continuousOn
  have c := continuous_cos.continuousOn.mul (cD X Y)
  have s := continuous_sin.continuousOn.mul (cD X Y)
  apply ((primitive _ (cD X Y)).sub ((continuous_cos.continuousOn.mul (primitive _ c)).add
    (continuous_sin.continuousOn.mul (primitive _ s)))).congr
  intro x hx
  have sub : Icc 0 x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2
  have i := (c.mono sub).intervalIntegrable_of_Icc (μ := volume) hx.1
  have j := (s.mono sub).intervalIntegrable_of_Icc (μ := volume) hx.1
  rw [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.mul_apply]

  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (i.const_mul _) (j.const_mul _),
    ← intervalIntegral.integral_sub (((cD X Y).mono sub).intervalIntegrable_of_Icc hx.1)
      ((i.const_mul _).add (j.const_mul _))]
  exact intervalIntegral.integral_congr (fun _ _ => by simp only [ker, cos_sub,Pi.mul_apply]; ring)

variable (T : Test (field X Y))

lemma Test.forward (hx : x ∈ Icc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (k : T.k 0 = 0) (v : T.v 0 = 0) :
    T.k x = ker x*T.j 0 + (T.b * response X Y x - feedback X Y 0 x x T.k) := by
  rw [T.recover_k hx hm k v]
  congr 1
  unfold response feedback
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((resp_int X Y hx).const_mul _)
      (fb_int hm (left_mem_Icc.mpr X.ht) hx x T.ck)]
  exact intervalIntegral.integral_congr (fun _ _ => by unfold ker; ring)

def reverseResponse (X Y : Arc L) (p x : ℝ) : ℝ := ∫ s in p..x, ker (p-s)*D X Y s

lemma reverse_nonneg (X Y : Arc L) (hp : 0 ≤ p) (hpx : p ≤ x) (hx : x ≤ L) :
    0 ≤ reverseResponse X Y p x :=
  intervalIntegral.integral_nonneg hpx (fun s hs =>
    mul_nonneg (ker_nn _) (Dpos X Y s ⟨hp.trans hs.1, hs.2.trans hx⟩).le)

lemma reverse_pos (X Y : Arc L) (h : L < 2*π) (hx : x ∈ Ioc 0 L) :
    0 < reverseResponse X Y 0 x := by
  refine intervalIntegral.integral_pos hx.1
    ((ker_cont 0).continuousOn.mul ((cD X Y).mono (Icc_subset_Icc_right hx.2)))
    (fun s hs => mul_nonneg (ker_nn _) (Dpos X Y s ⟨hs.1.le,hs.2.trans hx.2⟩).le)
    ⟨x,right_mem_Icc.mpr hx.1.le,?_⟩
  rw [zero_sub,show ker (-x) = ker x by simp [ker]]
  exact mul_pos (ker_pos hx.1 (hx.2.trans_lt h)) (Dpos X Y x ⟨hx.1.le,hx.2⟩)

lemma Test.backward (hp : p ∈ Icc 0 L) (hx : x ∈ Icc 0 L)
    (hm : AbsolutelyContinuousOnInterval (m X Y) 0 L)
    (k : T.k x = 0) (v : T.v x = 0) (j : T.j x = 0) :
    T.k p = feedback X Y p x p T.k - T.b * reverseResponse X Y p x := by
  rw [T.recover_back hx hp hm k v j]
  have i : IntervalIntegrable (fun s => ker (p-s)*D X Y s) volume p x :=
    ((ker_cont p).continuousOn.mul ((cD X Y).mono (uIcc_subset_Icc hp hx))).intervalIntegrable
  unfold reverseResponse feedback
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (fb_int hm hp hx p T.ck) (i.const_mul _)]
  exact intervalIntegral.integral_congr (fun _ _ => by unfold ker; ring)

end FullOrbit
