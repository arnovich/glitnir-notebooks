import Reversal.Model

/-!
# An angular checkpoint before the second pulse

Let z denote the swept angle and v = 3(1 − cos z)/20. Before the
second pulse, the first pulse gives 1/r ≥ 1 − v. Until z = 2.155,
v ≤ 1/4. The upper bound 1 + 2v + 40v²/9 on (1 − v)⁻² has an
elementary primitive in z. Its value at 2.155 is less than the time
available, so this angle must have been reached.
-/

noncomputable section
namespace Reversal
open Set Real OrbitLoss

def checkpoint : ℝ := 431/200

private def clock (z : ℝ) :=
  29/20*z - 1/2*sin z + 1/20*(sin z*cos z)

private def weight (z : ℝ) :=
  7/5 - 1/2*cos z + 1/10*(cos z)^2

private lemma weight_pos (z : ℝ) : 0 ≤ weight z := by
  unfold weight
  linarith [cos_le_one z, sq_nonneg (cos z)]

private lemma clock_deriv (z : ℝ) : HasDerivAt clock (weight z) z := by
  have t := hasDerivAt_id' z
  convert ((t.const_mul (29/20)).sub (t.sin.const_mul (1/2))).add
    ((t.sin.mul t.cos).const_mul (1/20)) using 1
  · rfl
  unfold weight
  linear_combination 1/20 * sin_sq_add_cos_sq z

private lemma clock_mono : MonotoneOn clock (Icc 0 checkpoint) :=
  rising (fun t _ => (clock_deriv t).continuousAt.continuousWithinAt)
    (fun t _ => clock_deriv t) (fun t _ => weight_pos t)

private lemma checkpoint_bounds :
    -(2:ℝ)/3 ≤ cos checkpoint ∧ cos checkpoint ≤ -54/100 ∧
    828/1000 ≤ sin checkpoint := by
  let d := checkpoint - π/2
  have hd : 584/1000 ≤ d := by unfold d checkpoint; linarith [pi_lt_d4]
  have hu : d ≤ 585/1000 := by unfold d checkpoint; linarith [pi_gt_d4]
  have hp : 0 ≤ d := by linarith
  have hs : 54/100 ≤ sin d := by
    linarith [pow_le_pow_left₀ hp hu 3,sin_ge_sub_cube hp]
  have hc : 828/1000 ≤ cos d := by
    have hl := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ d/2 by linarith)
      (by linarith [pi_gt_d2])
    have hh := pow_le_pow_left₀ hl (sin_le (by linarith : 0 ≤ d/2)) 2
    have he := cos_two_mul' (d/2)
    rw [show 2*(d/2) = d by ring] at he
    linarith [sin_sq_add_cos_sq (d/2),pow_le_pow_left₀ hp hu 2]
  rw [show checkpoint = d+π/2 by unfold d; ring,cos_add_pi_div_two,sin_add_pi_div_two]
  exact ⟨by linarith [sin_le hp],by linarith,hc⟩

private lemma clock_bound : clock checkpoint < resumeAt (3/20) := by
  obtain ⟨_,hc,hs⟩ := checkpoint_bounds
  have hh := mul_le_mul hs (neg_le_neg hc) (by norm_num) (by linarith)
  unfold clock resumeAt
  have he : checkpoint = 431/200 := rfl
  linarith [pi_gt_d2]

private lemma clock_speed {z x : ℝ} (hz : z ∈ Icc 0 checkpoint)
    (hx : 1 - 3/20*(1 - cos z) ≤ x) : 1 ≤ weight z*x^2 := by
  let v := 3/20*(1 - cos z)
  have hc := cos_le_cos_of_nonneg_of_le_pi hz.1 (by unfold checkpoint; linarith [pi_gt_d2]) hz.2
  have hv : v ≤ 1/4 := by unfold v; linarith [checkpoint_bounds.1]
  have he : weight z = 1 + 2*v + 40/9*v^2 := by unfold weight v; ring
  have hh : weight z*(1-v)^2 - 1 = v^2*(1-4*v)*(13-10*v)/9 := by rw [he]; ring
  have h₁ := mul_nonneg (sq_nonneg v) (show 0 ≤ 1-4*v by linarith)
  have h₂ := mul_nonneg h₁ (show 0 ≤ 13-10*v by linarith)
  have h₃ := pow_le_pow_left₀ (by change 0 ≤ 1-v; linarith) hx 2
  exact le_trans (by linarith : 1 ≤ weight z*(1-v)^2) (mul_le_mul_of_nonneg_left h₃ (weight_pos z))

variable {θ r p : ℝ → ℝ}

private lemma radius_floor (n : Newton π θ (wind (3/20)) r p)
    {t : ℝ} (ht : t ∈ Icc 0 (resumeAt (3/20))) :
    1 - 3/20*(1 - cos (θ t)) ≤ (r t)⁻¹ := by
  have ha : (3:ℝ)/20 ∈ Icc 0 (3/5) := by norm_num
  have hb := times ha
  have hu := ht.2.trans hb.2.2
  have hθ := (slow n ha ⟨ht.1,hu⟩).trans hu
  have hm := n.turn.restrict hu
  have hd (s : ℝ) (hs : s ∈ Ioo 0 t) :
      0 ≤ (wind (3/20) s - 3/20) * sin (θ s - θ t) := by
    have hq := (schedule ha).2.2.2.1 _ (right_mem_Icc.mpr hb.2.1)
    have h := (schedule ha).1.change hs.1.le (hs.2.le.trans ht.2) hb.2.2
    obtain ⟨hl,hr⟩ := hm.range (Ioo_subset_Icc_self hs)
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h.1])
      (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))
  have hh := (n.motion.restrict hu).component_floor hm ht.1 hd
  simp [component] at hh
  linarith

theorem reached (n : Newton π θ (wind (3/20)) r p) :
    checkpoint ≤ θ (resumeAt (3/20)) := by
  have ha : (3:ℝ)/20 ∈ Icc 0 (3/5) := by norm_num
  obtain ⟨h₀,h₁,h₂⟩ := times ha
  have hb := h₀.trans h₁
  have h := n.turn.restrict h₂
  by_contra! hsmall
  have range (t : ℝ) (ht : t ∈ Icc 0 (resumeAt (3/20))) : θ t ∈ Icc 0 checkpoint :=
    ⟨(h.range ht).1,(h.range ht).2.trans hsmall.le⟩
  let f := fun t => clock (θ t) - t
  have hc : ContinuousOn f (Icc 0 (resumeAt (3/20))) :=
    (show Continuous clock from continuous_iff_continuousAt.mpr
      fun t => (clock_deriv t).continuousAt).comp_continuousOn h.cont |>.sub continuousOn_id
  have hd (t : ℝ) (ht : t ∈ Ioo 0 (resumeAt (3/20))) :
      HasDerivAt f (weight (θ t)*(r t)⁻¹ ^ 2 - 1) t :=
    ((clock_deriv (θ t)).comp t (h.speed t ht)).sub (hasDerivAt_id' t)
  have hp (t : ℝ) (ht : t ∈ Ioo 0 (resumeAt (3/20))) :
      0 ≤ weight (θ t)*(r t)⁻¹ ^ 2 - 1 :=
    sub_nonneg.mpr (clock_speed (range t (Ioo_subset_Icc_self ht))
      (radius_floor n (Ioo_subset_Icc_self ht)))
  have hh := rising hc hd hp (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  have hstart : f 0 = 0 := by simp [f,clock,h.start]
  rw [hstart] at hh
  unfold f at hh
  have hr := range _ (right_mem_Icc.mpr hb)
  linarith [clock_mono hr (right_mem_Icc.mpr (hr.1.trans hr.2)) hr.2,clock_bound]

end Reversal
