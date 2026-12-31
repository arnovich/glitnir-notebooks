import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import HalfOrbit.SpacingPhase

/-!
# Spacing of adjacent zeros

The phase has endpoint values ±(π/4 + π/(3√3)). During a positive arch
its rate of decrease is at most 1 + v/2 where A ≤ 1 + v and 0 ≤ v ≤ 2.
Consequently the integral budget for v gives a lower bound for the arch length.
-/

noncomputable section
namespace HalfOrbit
open Set Real Filter

namespace Phase

def height : ℝ := π / 2 + correction

def along (z p : ℝ) : ℝ :=
  if z = 0 then (if 0 < p then height else -height) else angle (p / z)

private lemma above {z p : ℝ} (hz : 0 ≤ z) (hp : z < p) :
    along z p = height - arctan (z / p) := by
  rcases hz.eq_or_lt with rfl|h
  · simp [along,hp]
  have h₁ : 1 < p / z := (one_lt_div h).mpr hp
  have ha := arctan_inv_of_pos (show 0 < p / z by linarith)
  rw [inv_div] at ha
  rw [along,ite_eq_right h.ne',angle,ite_eq_right (by linarith : ¬p / z ≤ -1),
    ite_eq_right h₁.not_ge,ha,height]
  ring

private lemma below {z p : ℝ} (hz : 0 ≤ z) (hp : z < -p) :
    along z p = -height - arctan (z / p) := by
  rcases hz.eq_or_lt with rfl|h
  · simp [along,show ¬0 < p by linarith]
  have h₁ : p / z ≤ -1 := (div_le_iff₀ h).mpr (by linarith)
  have ha := arctan_inv_of_neg (show p / z < 0 by linarith)
  rw [inv_div] at ha
  rw [along,ite_eq_right h.ne',angle,ite_eq_left h₁,ha,height]
  ring

variable {a b : ℝ} {H p A : ℝ → ℝ}

private lemma trace {t : ℝ} (pos : 0 < H t)
    (dh : HasDerivAt H (p t) t) (dp : HasDerivAt p (-(A t) * H t) t) :
    HasDerivAt (fun s => along (H s) (p s))
      (slope (p t / H t) * (-(A t + (p t / H t)^2))) t := by
  have ratio : HasDerivAt (fun s => p s / H s) (-(A t + (p t / H t)^2)) t := by
    convert dp.div dh pos.ne' using 1
    field_simp
    ring
  apply ((derivative _).comp t ratio).congr_of_eventuallyEq
  filter_upwards [dh.continuousAt.eventually_ne pos.ne'] with s hs
  exact ite_eq_right hs

private lemma continuous
    (cH : ContinuousOn H (Icc a b)) (cp : ContinuousOn p (Icc a b))
    (za : H a = 0) (zb : H b = 0)
    (pa : 0 < p a) (pb : p b < 0) (pos : ∀ t ∈ Ioo a b, 0 < H t) :
    ContinuousOn (fun s => along (H s) (p s)) (Icc a b) := by
  have nn (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ H t := by
    rcases ht.1.eq_or_lt with rfl|ha
    · exact za.ge
    rcases ht.2.eq_or_lt with rfl|hb
    · exact zb.ge
    exact (pos t ⟨ha,hb⟩).le
  intro t ht
  rcases ht.1.eq_or_lt with rfl|ha
  · have h : H a < p a := za ▸ pa
    have hc : ContinuousWithinAt (fun s => height - arctan (H s / p s)) (Icc a b) a :=
      continuousWithinAt_const.sub
        (continuous_arctan.continuousAt.comp_continuousWithinAt ((cH a ht).div (cp a ht) pa.ne'))
    refine hc.congr_of_eventuallyEq ?_ (above za.ge h)
    filter_upwards [self_mem_nhdsWithin,
      (cH a ht).tendsto.eventually_lt (cp a ht).tendsto h] with s hs hp
    exact above (nn s hs) hp
  rcases ht.2.eq_or_lt with rfl|hb
  · have h : H t < -p t := by linarith
    have hc : ContinuousWithinAt (fun s => -height - arctan (H s / p s)) (Icc a t) t :=
      continuousWithinAt_const.sub
        (continuous_arctan.continuousAt.comp_continuousWithinAt ((cH t ht).div (cp t ht) pb.ne))
    refine hc.congr_of_eventuallyEq ?_ (below zb.ge h)
    filter_upwards [self_mem_nhdsWithin,
      (cH t ht).tendsto.eventually_lt (cp t ht).tendsto.neg h] with s hs hp
    exact below (nn s hs) hp
  have h := pos t ⟨ha,hb⟩
  have hc : ContinuousWithinAt (fun s => angle (p s / H s)) (Icc a b) t :=
    (derivative _).continuousAt.comp_continuousWithinAt ((cp t ht).div (cH t ht) h.ne')
  refine hc.congr_of_eventuallyEq ?_ (ite_eq_right h.ne')
  filter_upwards [tendsto_const_nhds.eventually_lt (cH t ht).tendsto h] with s hs
  exact ite_eq_right (ne_of_gt hs)

lemma height_bound : (11 : ℝ) / 5 + 1 / √3 < 2 * height := by
  have hs : √3 < (1733 : ℝ) / 1000 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have he : 63 / 100 < (2*π/3 - 1) / √3 := by
    rw [lt_div_iff₀ (by positivity)]
    linarith [pi_gt_d2]
  unfold height correction
  rw [show 2 / √3 = (2:ℝ) * (1 / √3) by ring]
  rw [sub_div, div_eq_mul_one_div (2*π/3)] at he
  linarith [pi_gt_d2]

end Phase

/-- A positive arch starts with positive slope and ends with negative slope.
Its endpoints are more than 11/5 apart under the integrated coefficient bound. -/
theorem zero_spacing {H p A v : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (cH : ContinuousOn H (Icc a b)) (cp : ContinuousOn p (Icc a b))
    (cv : ContinuousOn v (Icc a b))
    (dH : ∀ t ∈ Ioo a b, HasDerivAt H (p t) t)
    (dp : ∀ t ∈ Ioo a b, HasDerivAt p (-(A t) * H t) t)
    (ma : ∀ t ∈ Ioo a b, A t ≤ 1 + v t)
    (mv : ∀ t ∈ Ioo a b, v t ∈ Icc 0 2)
    (iv : (∫ t in a..b, v t) ≤ 2 / √3)
    (za : H a = 0) (zb : H b = 0)
    (pa : 0 < p a) (pb : p b < 0) (pos : ∀ t ∈ Ioo a b, 0 < H t) :
    (11 : ℝ) / 5 < b - a := by
  let g := fun t => Phase.slope (p t / H t) * (-(A t + (p t / H t)^2))
  have c : ContinuousOn (fun t => -(1 + v t / 2)) (Icc a b) :=
    (continuousOn_const.add (cv.div_const 2)).neg
  have bound := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g' := g)
    hab.le (Phase.continuous cH cp za zb pa pb pos)
    (fun t ht => (Phase.trace (pos t ht) (dH t ht) (dp t ht)).hasDerivWithinAt)
    c.integrableOn_Icc (fun t ht => Phase.speed (ma t ht) (mv t ht) (p t / H t))
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_add intervalIntegrable_const
    ((cv.div_const 2).intervalIntegrable_of_Icc hab.le), intervalIntegral.integral_const,
    smul_eq_mul, intervalIntegral.integral_div] at bound
  simp only [Phase.along,za,zb,ite_true,ite_eq_left pa,ite_eq_right pb.not_gt] at bound
  rw [show 2 / √3 = (2:ℝ) * (1 / √3) by ring] at iv
  linarith only [Phase.height_bound, bound, iv]

end HalfOrbit
