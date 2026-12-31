module

public import Bridge.Numerics

/-! A smooth upper bound used only in the low-stock part of the proof.
The squared positive part makes this bound inactive beyond 892 µM. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set Filter Topology

def baseCurve (w : ℝ) :=
  144 + 890 * (0.52 * (w/890) - 0.353 * (w/890)^2 + 0.062 * (w/890)^3) + 0.0001 * w

def curve (w : ℝ) := baseCurve w + (max (w-890) 0)^2

def curveRate (w : ℝ) :=
  (1-w/890) * (0.52-0.186*(w/890)) + 0.0001 + 2 * max (w-890) 0

theorem factor_deriv (w : ℝ) (hw : 0 ≤ w) :
    HasDerivAt factor (factorRate w) w := by
  have h := hasDerivAt_id' w
  apply ((((h.const_mul 0.36).add_const 7.35).div (h.const_add 2560)
    (by change 2560 + w ≠ 0; positivity))).congr_deriv
  unfold factorRate
  ring

theorem slope_deriv (w : ℝ) (hw : 0 ≤ w) :
    HasDerivAt slopeAt (-2 * factorRate w) w := by
  have h := hasDerivAt_id' w
  apply (((h.const_sub 890).const_mul 0.53).div (h.const_add 2560)
    (by change 2560 + w ≠ 0; positivity)).congr_deriv
  unfold factorRate
  ring

theorem square_pos_deriv (w : ℝ) :
    HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max w 0) w := by
  have hh (t : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
    apply ((hasDerivAt_id' t).pow 2).congr_deriv
    norm_num
  rcases lt_trichotomy w 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with z hz
    simp [max_eq_right (le_of_lt hz)]
  · simp only [max_self, mul_zero]
    have hl : HasDerivWithinAt (fun x : ℝ => max x 0 ^ 2) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const 0 _ (0 : ℝ)).congr
        (fun _ hz => by simp [max_eq_right (mem_Iic.mp hz)]) (by norm_num)
    have hr : HasDerivWithinAt (fun x : ℝ => max x 0 ^ 2) 0 (Ici 0) 0 := by
      have h := hh 0
      rw [mul_zero] at h
      exact h.hasDerivWithinAt.congr
        (fun _ hz => by simp [max_eq_left (mem_Ici.mp hz)]) (by norm_num)
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [max_eq_left h.le]
    apply (hh w).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with z hz
    exact congrArg (· ^ 2) (max_eq_left (le_of_lt hz))

theorem curve_deriv (w : ℝ) : HasDerivAt curve (curveRate w) w := by
  have h := hasDerivAt_id' w
  have hv := h.div_const 890
  have hc := (((hv.const_mul 0.52).sub ((hv.pow 2).const_mul 0.353)).add
    ((hv.pow 3).const_mul 0.062)).const_mul 890
  have hs := (square_pos_deriv (w-890)).comp w (h.sub_const 890)
  apply (((hc.const_add 144).add (h.const_mul 0.0001)).add hs).congr_deriv
  unfold curveRate
  ring

theorem curve_low {w : ℝ} (hw : 0 ≤ w) (hu : w ≤ 890) :
    144 ≤ curve w ∧ curve w < 348 := by
  rw [curve, max_eq_right (by linarith only [hu] : w-890 ≤ 0)]
  refine over_interval (fun x => 144 ≤ baseCurve x + 0^2 ∧ baseCurve x + 0^2 < 348)
    (by norm_num [baseCurve]) ?_ hw hu
  intro y hy
  unfold baseCurve
  constructor
  · apply sub_nonneg.mp
    field_simp
    ring_nf
    positivity
  · apply sub_pos.mp
    field_simp
    ring_nf
    positivity

theorem curve_high {w : ℝ} (hw : 892 ≤ w) : 350 < curve w := by
  rw [curve, max_eq_left (by linarith only [hw] : 0 ≤ w-890)]
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ w = 892+y :=
    ⟨w-892, sub_nonneg.mpr hw, by ring⟩
  unfold baseCurve
  apply sub_pos.mp
  ring_nf
  positivity

theorem curve_middle {w : ℝ} (hw : 890 ≤ w) (_hu : w ≤ 892) :
    347 < curve w ∧ 0 < curveRate w := by
  rw [curve, curveRate, max_eq_left (by linarith only [hw] : 0 ≤ w-890)]
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 ≤ y ∧ w = 890+y :=
    ⟨w-890, sub_nonneg.mpr hw, by ring⟩
  unfold baseCurve
  constructor
  · apply sub_pos.mp
    ring_nf
    positivity
  · ring_nf
    positivity

end Bridge
