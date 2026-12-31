import FullOrbit.LambdaKernel
import FullOrbit.VolterraMoment

/-! Compare the source with its constant part before charging feedback.
The same nonnegative integral occurs on both sides. -/

noncomputable section
namespace FullOrbit.Lambda
open Set Real Chord MeasureTheory

variable {L t s u w : ℝ} {X Y : Arc L}

def pressure (X Y : Arc L) (u t : ℝ) :=
  ∫ z in (0:ℝ)..t, plus u (t-z) * (D X Y z - 2)

def margin (u w t : ℝ) := u*area t - ker t - w*loss u

lemma excess_nn (X Y : Arc L) (s : ℝ) (hs : s ∈ Icc 0 L) : 0 ≤ D X Y s - 2 := by
  have x := X.pos s hs
  have y := Y.pos s hs
  apply sub_nonneg.mpr
  unfold D
  rw [le_div_iff₀ (by positivity)]
  have l : X.x s^2*Y.x s^2 ≤ X.x s := by
    have h := mul_le_mul_of_nonneg_left
      (pow_le_one₀ y.le (Y.one s hs) (n := 2)) (sq_nonneg (X.x s))
    nlinarith [X.one s hs]
  have r : X.x s^2*Y.x s^2 ≤ Y.x s := by
    have h := mul_le_mul_of_nonneg_right
      (pow_le_one₀ x.le (X.one s hs) (n := 2)) (sq_nonneg (Y.x s))
    nlinarith [Y.one s hs]
  linarith

lemma press_nn (X Y : Arc L) (u : ℝ) (ht : t ∈ Icc 0 L) :
    0 ≤ pressure X Y u t :=
  intervalIntegral.integral_nonneg ht.1 (fun z hz =>
    mul_nonneg (plus_nn _ _) (excess_nn X Y z ⟨hz.1,hz.2.trans ht.2⟩))

lemma kernel_area (t : ℝ) : (∫ z in (0:ℝ)..t, ker (t-z)) = area t := by
  have hd (z : ℝ) : HasDerivAt (fun v => v+sin (t-v)) (ker (t-z)) z := by
    have h := hasDerivAt_id' z
    convert h.add (h.const_sub t).sin using 1
    unfold ker
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
    (ker_cont t).continuousOn.intervalIntegrable]
  simp [area]

lemma wave_area (t u : ℝ) :
    (∫ z in (0:ℝ)..t, wave u (t-z)) = u*area t - ker t := by
  have h (z : ℝ) : HasDerivAt (fun v => cos (t-v)) (sin (t-z)) z := by
    simpa using ((hasDerivAt_id' z).const_sub t).cos
  have c : Continuous (fun z => sin (t-z)) := by fun_prop
  unfold wave
  rw [intervalIntegral.integral_sub ((ker_cont t).continuousOn.intervalIntegrable.const_mul u)
    c.continuousOn.intervalIntegrable,intervalIntegral.integral_const_mul,kernel_area,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => h z) c.continuousOn.intervalIntegrable]
  simp [ker]

lemma press_int (X Y : Arc L) (u t : ℝ) (hs : s ∈ Icc 0 L) :
    IntervalIntegrable (fun z => plus u (t-z) * (D X Y z - 2)) volume 0 s := by
  have c : Continuous (fun z => plus u (t-z)) := (cplus _).comp (by fun_prop)
  exact (c.continuousOn.mul (((cD X Y).mono (Icc_subset_Icc_right hs.2)).sub
    continuousOn_const)).intervalIntegrable_of_Icc hs.1

lemma upper (hl : L < 2*π) (ht : t ∈ Ioc 0 L) (hs : s ∈ Icc 0 t)
    (hu : 0 < wave u t) (he : 0 < wave u (t-s)) :
    response X Y s ≤ 2*area s + ker s*(pressure X Y u t / wave u t) := by
  have hi : s ∈ Icc 0 L := ⟨hs.1,hs.2.trans ht.2⟩
  have hh := press_int X Y u t (Ioc_subset_Icc_self ht)
  let F := fun z => plus u (t-z) * (D X Y z - 2)
  have heq : (∫ z in (0:ℝ)..s, F z) ≤ pressure X Y u t := by
    refine intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2 ?_ hh
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    exact mul_nonneg (plus_nn _ _) (excess_nn X Y z ⟨hz.1.le,hz.2.trans ht.2⟩)
  have e : response X Y s - 2*area s ≤ ker s / wave u t * (∫ z in (0:ℝ)..s, F z) := by
    unfold response
    rw [← kernel_area, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (resp_int X Y hi)
        ((ker_cont s).continuousOn.intervalIntegrable.const_mul 2), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs.1
      ((resp_int X Y hi).sub ((ker_cont s).continuousOn.intervalIntegrable.const_mul 2))
      ((press_int X Y u t hi).const_mul _) ?_
    intro z hz
    have key : ker (s-z) ≤ ker s / wave u t * plus u (t-z) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hu]
      exact wave_bound (ht.2.trans_lt hl) hs hz hu he
    have le := mul_le_mul_of_nonneg_right key (excess_nn X Y z ⟨hz.1,hz.2.trans hi.2⟩)
    dsimp only [F]
    linarith only [le]
  have h := e.trans (mul_le_mul_of_nonneg_left heq (div_nonneg (ker_nn _) hu.le))
  rw [div_mul_eq_mul_div, mul_div_assoc] at h
  linarith only [h]

lemma lower (ht : t ∈ Ioc 0 L) (u : ℝ)
    (hw : (∫ z in (0:ℝ)..t, D X Y z - 2) ≤ 2*w) :
    2*margin u w t + pressure X Y u t ≤ moment t (fun z => wave u (t-z)) (D X Y) := by
  let f := fun z => wave u (t-z)
  let g := fun z => D X Y z - 2
  have cf : Continuous f := (cwave u).comp (by fun_prop)
  have ig : IntervalIntegrable g volume 0 t :=
    (((cD X Y).mono (Icc_subset_Icc_right ht.2)).sub
      continuousOn_const).intervalIntegrable_of_Icc ht.1.le
  have iD : IntervalIntegrable (D X Y) volume 0 t :=
    ((cD X Y).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1.le
  have h : 2*(∫ z in (0:ℝ)..t, f z) + pressure X Y u t -
      loss u * (∫ z in (0:ℝ)..t, g z) ≤ moment t f (D X Y) := by
    have ip := press_int X Y u t (Ioc_subset_Icc_self ht)
    have j := cf.intervalIntegrable (μ := volume) 0 t
    unfold pressure
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (j.const_mul 2) ip,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((j.const_mul 2).add ip) (ig.const_mul _)]
    refine intervalIntegral.integral_mono_on ht.1.le
      (((j.const_mul 2).add ip).sub (ig.const_mul _))
      (iD.continuousOn_mul cf.continuousOn) ?_
    intro z hz
    dsimp only [f,g]
    linarith only [mul_le_mul_of_nonneg_right (wave_floor u (t-z))
      (excess_nn X Y z ⟨hz.1,hz.2.trans ht.2⟩)]
  unfold f g at h
  rw [wave_area] at h
  unfold margin
  linarith only [h, mul_le_mul_of_nonneg_left hw (loss_nn u)]

end FullOrbit.Lambda
