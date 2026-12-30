import OneBit.Envelopes
import OneBit.Exp

/-! # A family of sufficient timing conditions

Choose the pulse start s and the tracking deadline H. The observation
can be made at any real time T in [a,b]. The interval refers to the
choice of one observation time, with exact timing of the commands.
-/

namespace OneBit
open MissingBit Set
noncomputable section

/-- Timing conditions common to the two histories. -/
structure Window (s a b H : ℝ) : Prop where
  start : 0 ≤ s
  step : 2 ≤ a
  order : a ≤ b
  build : 1.2 ≤ a - s
  gap : 1.53 ≤ H - s
  wait : 0.24 ≤ H - b
  pause : H - a ≤ 0.9
  deadline : H ∈ Icc 3 4

/-- Underestimate the lower envelope and overestimate the upper envelope
by selecting the less favorable endpoint in each exponential. -/
def lowAt (s a b : ℝ) : ℝ :=
  0.737 * lo (1.056 * b) + 0.14 * 14.4 / 1.056 * (1 - hi (1.056 * (a - s)))

def highAt (s a b : ℝ) : ℝ :=
  1.549 * hi (0.99 * a) + 0.14575 * 14.4 / 0.99 * (1 - lo (0.99 * (b - s)))

/-- Sufficient inequalities for safety after the pause. -/
structure Timing (s a b H : ℝ) : Prop extends Window s a b H where
  positive : 0 ≤ lowAt s a b
  floor : 0.96 ≤ lowAt s a b * lo (1.056 * (H - a))
  ceiling : highAt s a b * hi (0.99 * (H - b)) -
    0.14575 * (1.765 * lo (8.132 * (H - a))) ≤ 1.2

variable {s a b T H : ℝ}

theorem Window.times (w : Window s a b H) (ht : T ∈ Icc a b) :
    s ∈ horizon ∧ T ∈ horizon ∧ H ∈ horizon ∧ 1.2 ≤ T - s ∧ 0.24 ≤ H - T := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h⟩ := w
  exact ⟨⟨by linarith, by linarith [h.2]⟩, ⟨by linarith [ht.1], by linarith [h.2, ht.2]⟩,
    ⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩

theorem exp_floor {x y : ℝ} (h : x ≤ y) (hy : y ∈ Icc 0 8) :
    lo y ≤ Real.exp (-x) :=
  (lo_le hy).trans (Real.exp_le_exp.mpr (neg_le_neg h))

theorem exp_ceiling {x y : ℝ} (h : x ≤ y) (hx : x ∈ Icc 0 8) :
    Real.exp (-y) ≤ hi x :=
  (Real.exp_le_exp.mpr (neg_le_neg h)).trans (le_hi hx)

theorem low_valid (w : Window s a b H) (ht : T ∈ Icc a b) :
    lowAt s a b ≤ lower s T := by
  have hn := w.start
  have ha := w.step
  have hs := w.build
  have hab := w.order
  have hb : b ≤ 4 := by linarith [w.wait, w.deadline.2]
  have first : lo (1.056 * b) ≤ Real.exp (-(1.056 * T)) :=
    exp_floor (by linarith [ht.2]) (by constructor <;> linarith)
  have last : Real.exp (-(1.056 * (T - s))) ≤ hi (1.056 * (a - s)) :=
    exp_ceiling (by linarith [ht.1]) (by constructor <;> linarith)
  unfold lowAt lower
  linarith only [first, last]

theorem high_valid (hs : 0 ≤ s) (hsa : s ≤ a) (ht : T ∈ Icc a b) (hb : b ≤ 4) :
    upper s T ≤ highAt s a b := by
  have first : Real.exp (-(0.99 * T)) ≤ hi (0.99 * a) :=
    exp_ceiling (by linarith [ht.1]) (by constructor <;> linarith [ht.1, ht.2])
  have last : lo (0.99 * (b - s)) ≤ Real.exp (-(0.99 * (T - s))) :=
    exp_floor (by linarith [ht.2]) (by constructor <;> linarith [ht.1, ht.2])
  unfold highAt upper
  linarith only [first, last]

theorem upper_pos (s T : ℝ) (hst : s ≤ T) : 0 ≤ upper s T := by
  have h : Real.exp (-(0.99 * (T - s))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  unfold upper
  exact add_nonneg (by positivity) (mul_nonneg (by norm_num) (sub_nonneg.mpr h))

theorem Timing.after_pause (w : Timing s a b H) (ht : T ∈ Icc a b) :
    0.96 ≤ lower s T * Real.exp (-(1.056 * (H - T))) ∧
      upper s T * Real.exp (-(0.99 * (H - T))) -
      0.14575 * (1.765 * Real.exp (-(8.132 * (H - T)))) ≤ 1.2 := by
  have hab := w.order
  have hwa := w.wait
  have hp := w.pause
  have hst : s ≤ a := by linarith [w.build]
  have sub := high_valid w.start hst ht (by linarith [w.deadline.2])
  have floor : lo (1.056 * (H - a)) ≤ Real.exp (-(1.056 * (H - T))) :=
    exp_floor (by linarith [ht.1]) (by constructor <;> linarith)
  have carry : lo (8.132 * (H - a)) ≤ Real.exp (-(8.132 * (H - T))) :=
    exp_floor (by linarith [ht.1]) (by constructor <;> linarith)
  have top : Real.exp (-(0.99 * (H - T))) ≤ hi (0.99 * (H - b)) :=
    exp_ceiling (by linarith [ht.2]) (by constructor <;> linarith)
  have high := mul_le_mul sub top (Real.exp_nonneg _)
    ((upper_pos s T (hst.trans ht.1)).trans sub)
  exact ⟨w.floor.trans (mul_le_mul (low_valid w.toWindow ht) floor (lo_nonneg _)
    (w.positive.trans (low_valid w.toWindow ht))), by linarith only [w.ceiling, high, carry]⟩

/-- A lower bound on the reading if demand stays at zero. -/
theorem unloaded_reading {p : Plant} {x₀ : State} {α τ : ℝ} {x : ℝ → State}
    (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (w : Window s a b H) (ht : T ∈ Icc a b)
    (hx : Run p (load α τ false) (fixed (pulse s)) x₀ x) :
    lowAt s a b - 0.14 * (20 / 11) ≤ x T 3 := by
  obtain ⟨hs, hT, _, hgap, _⟩ := w.times ht
  have ep := enzyme_cap h0 (demand_load ha τ false) (pulse_schedule s) hx T hT
  have bound := (low_valid w ht).trans (pulse_lower h0 ha hx hs hT (by linarith))
  unfold weight at bound
  linarith

end
end OneBit
