import FullOrbit.VolterraChord

/-!
The causal kernel paired at the two points equidistant from π.
The ratio of responses at two deadlines increases with this distance.
-/

noncomputable section
namespace FullOrbit.Reflect
open Real Set

def K (u : ℝ) : ℝ := ker (max u 0)
def J (u : ℝ) : ℝ := sin (max u 0)
def pair (s z : ℝ) : ℝ := K (s-π+z) + K (s-π-z)
def speed (s z : ℝ) : ℝ := J (s-π+z) + J (s-π-z)

lemma k_nn (u : ℝ) : 0 ≤ K u := ker_nn _
lemma k_zero {u : ℝ} (h : u ≤ 0) : K u = 0 := by simp [K,max_eq_right h,ker]
lemma k_eq {u : ℝ} (h : 0 ≤ u) : K u = ker u := by rw [K,max_eq_left h]

private lemma dK (u : ℝ) : HasDerivAt K (J u) u := by
  have der : HasDerivAt ker (sin u) u := by
    rw [← neg_neg (sin u)]
    exact (hasDerivAt_cos u).const_sub 1
  rcases lt_trichotomy u 0 with h|rfl|h
  · rw [J,max_eq_right h.le,sin_zero]
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx using k_zero hx.le
  · rw [J,max_self,← hasDerivWithinAt_univ,← Ici_union_Iic (a := (0:ℝ))]
    apply HasDerivWithinAt.union
    · exact der.hasDerivWithinAt.congr (fun _ hx => k_eq hx) (k_eq le_rfl)
    rw [sin_zero]
    exact (hasDerivAt_const 0 (0:ℝ)).hasDerivWithinAt.congr
      (fun _ hx => k_zero hx) (k_zero le_rfl)
  rw [J,max_eq_left h.le]
  apply der.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds h] with x hx using k_eq hx.le

lemma dPair (s z : ℝ) : HasDerivAt (fun t => pair t z) (speed s z) s := by
  have x := (hasDerivAt_id' s).sub_const π
  have hh := ((dK _).comp s (x.add_const z)).add ((dK _).comp s (x.sub_const z))
  simp only [mul_one] at hh
  exact hh

lemma pair_nn (s z : ℝ) : 0 ≤ pair s z := add_nonneg (k_nn _) (k_nn _)

private lemma zero {s z : ℝ} (h : s-π+z ≤ 0) (hz : 0 ≤ z) :
    pair s z = 0 ∧ speed s z = 0 := by
  have hh : s-π-z ≤ 0 := by linarith
  simp [pair,speed,k_zero h,k_zero hh,J,max_eq_right h,max_eq_right hh]

private lemma single {s z : ℝ} (h : 0 ≤ s-π+z) (hz : s-π ≤ z) :
    pair s z = ker (s-π+z) ∧ speed s z = sin (s-π+z) := by
  have hh : s-π-z ≤ 0 := by linarith
  simp [pair,speed,k_eq h,k_zero hh,J,max_eq_left h,max_eq_right hh]

private lemma both {s z : ℝ} (h : z ≤ s-π) (hz : 0 ≤ z) :
    pair s z = 2*(1-cos (s-π)*cos z) ∧ speed s z = 2*sin (s-π)*cos z := by
  have ha : 0 ≤ s-π+z := by linarith
  have hb : 0 ≤ s-π-z := by linarith
  simp only [pair,speed,k_eq ha,k_eq hb,ker,J,max_eq_left ha,max_eq_left hb,
    cos_add,cos_sub,sin_add,sin_sub]
  constructor <;> ring

private lemma ordinary {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 2*π) (huv : u ≤ v) :
    sin u * ker v - ker u * sin v ≥ 0 := by
  have a : sin u = 2*sin (u/2)*cos (u/2) := by
    rw [← sin_two_mul,show 2*(u/2)=u by ring]
  have b : sin v = 2*sin (v/2)*cos (v/2) := by
    rw [← sin_two_mul,show 2*(v/2)=v by ring]
  have nn := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ v/2-u/2 by linarith) (by linarith)
  have x := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ u/2 by linarith) (by linarith)
  have y := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ v/2 by linarith) (by linarith)
  rw [a,b,ker_sq,ker_sq]
  rw [sin_sub] at nn
  linarith only [mul_nonneg (mul_nonneg x y) nn]

lemma wronskian {s z w : ℝ} (hs : s ≤ 2*π) (hz : z ∈ Icc 0 π) (hw : w ∈ Icc z π) :
    0 ≤ speed s z*pair s w - pair s z*speed s w := by
  have hz0 := hz.1
  have hzw := hw.1
  have hw1 := hw.2
  have hw0 := hz0.trans hzw
  have hcos := cos_le_cos_of_nonneg_of_le_pi hz0 hw1 hzw
  by_cases a : s-π+z ≤ 0
  · rw [(zero a hz0).1,(zero a hz0).2]
    simp
  have b : 0 ≤ s-π+w := by linarith
  by_cases c : s-π ≤ z
  · obtain ⟨p,q⟩ := single (le_of_not_ge a) c
    obtain ⟨r,t⟩ := single b (c.trans hzw)
    rw [p,q,r,t]
    exact ordinary (by linarith) (by linarith) (by linarith)
  obtain ⟨p,q⟩ := both (le_of_not_ge c) hz0
  have x := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ s-π by linarith) (by linarith)
  rw [p,q]
  rcases le_total (s-π) w with c'|c'
  · obtain ⟨r,t⟩ := single b c'
    have hw' := sin_nonneg_of_nonneg_of_le_pi hw0 hw1
    have hc := cos_le_cos_of_nonneg_of_le_pi hz0 (show s-π ≤ π by linarith)
      (show z ≤ s-π by linarith)
    rw [r,t,ker,cos_add,sin_add]
    linarith only [mul_nonneg x (sub_nonneg.mpr hcos),
      mul_nonneg hw' (sub_nonneg.mpr hc),
      congrArg (fun r : ℝ => r*cos z*sin w) (sin_sq_add_cos_sq (s-π))]
  obtain ⟨r,t⟩ := both c' hw0
  rw [r,t]
  linarith only [mul_nonneg x (sub_nonneg.mpr hcos)]

lemma pair_order {d s z w : ℝ} (hd : d < 2*π) (hs : s ∈ Icc 0 d)
    (hz : z ∈ Icc 0 π) (hw : w ∈ Icc z π) :
    pair s z * pair d w ≤ pair d z * pair s w := by
  have hsd := hs.2
  rcases hsd.eq_or_lt with he|hlt
  · rw [he]
  by_cases a : s-π+z ≤ 0
  · rw [(zero a hz.1).1, zero_mul]
    exact mul_nonneg (pair_nn _ _) (pair_nn _ _)
  have hp (x : ℝ) (hx : x ∈ Icc s d) : 0 < pair x w := by
    have v : 0 < x-π+w := by linarith [hw.1,hx.1]
    have hl : x-π+w < 2*π := by linarith [hw.2,hx.2]
    rw [pair,k_eq v.le]
    exact add_pos_of_pos_of_nonneg (ker_pos v hl) (k_nn _)
  have dr (x : ℝ) (hx : x ∈ Icc s d) := (dPair x z).div (dPair x w) (hp x hx).ne'
  have mono : MonotoneOn (fun x => pair x z / pair x w) (Icc s d) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s d)
    · exact fun x hx => (dr x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (dr x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    have h : x ∈ Icc s d := interior_subset hx
    change 0 ≤ deriv ((fun t => pair t z) / (fun t => pair t w)) x
    rw [(dr x h).deriv]
    exact div_nonneg (wronskian (h.2.trans hd.le) hz hw) (sq_nonneg _)
  exact (div_le_div_iff₀ (hp s (left_mem_Icc.mpr hsd))
    (hp d (right_mem_Icc.mpr hsd))).mp
      (mono (left_mem_Icc.mpr hsd) (right_mem_Icc.mpr hsd) hsd)

end FullOrbit.Reflect
