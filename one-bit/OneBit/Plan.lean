import MissingBit

/-! # Two continuations with a common prefix

Start production at time s. A low reading at T keeps production at its
ceiling. A high reading stops production until H, then restarts it at 9.
The rule assigns equality to the second branch.
-/

namespace OneBit
open MissingBit Set MeasureTheory
noncomputable section

/-- Production starts at s. -/
def pulse (s t : ℝ) : ℝ := if t < s then 0 else 72 / 5

/-- Production for the high-reading branch. -/
def rest (s T H t : ℝ) : ℝ :=
  if t < T then pulse s t else if t < H then 0 else 9

/-- The selected schedule depends on the reading only through this Boolean. -/
def branch (s T H : ℝ) (low : Bool) : ℝ → ℝ :=
  if low then pulse s else rest s T H

def readLow (θ m e : ℝ) : Bool := decide (m + e < θ)

theorem pulse_schedule (s : ℝ) : Schedule (pulse s) := by
  constructor
  · have hm : Measurable (pulse s) := Measurable.ite measurableSet_Iio
      measurable_const measurable_const
    exact hm.aestronglyMeasurable
  · intro t _
    unfold pulse
    split <;> norm_num

theorem rest_schedule (s T H : ℝ) : Schedule (rest s T H) := by
  constructor
  · have hm : Measurable (pulse s) := Measurable.ite measurableSet_Iio
      measurable_const measurable_const
    have hr : Measurable (rest s T H) := Measurable.ite measurableSet_Iio hm
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    exact hr.aestronglyMeasurable
  · intro t ht
    unfold rest
    split
    · exact (pulse_schedule s).2 t ht
    · split <;> norm_num

theorem branch_schedule (s T H : ℝ) (b : Bool) : Schedule (branch s T H b) := by
  cases b
  · exact rest_schedule s T H
  · exact pulse_schedule s

variable {p : Plant} {x₀ : State} {x : ℝ → State} {d v : ℝ → ℝ}

theorem enzyme_cap (hi : Initial x₀) (hd : Demand d) (hv : Schedule v)
    (hx : Run p d (fixed v) x₀ x) : ∀ t ∈ horizon, x t 2 ≤ 20 / 11 := by
  apply (hx.toIntegralSolution.coord 2).le_const
  · intro t ht h
    change v t - (p.decay + growth p (x t)) * x t 2 ≤ 0
    have hg := (growth_bounds p (hx.bounds hd hv.policy hi t ht)).1
    linarith [(hv.2 t ht).2, mul_le_mul_of_nonneg_right
      (add_le_add p.hdecay.1 hg) (hx.enzyme t ht)]
  · rw [hx.toIntegralSolution.start]
    linarith [hi.e.2]

/-- Substrate never increases. Its initial ceiling improves the growth bound. -/
theorem growth_cap (hi : Initial x₀) (hd : Demand d) (hv : Schedule v)
    (hx : Run p d (fixed v) x₀ x) {t : ℝ} (ht : t ∈ horizon) : growth p (x t) ≤ 0.046 := by
  have hp := hx.bounds hd hv.policy hi
  have hs : ∀ u ∈ horizon, x u 0 ≤ 0.901 := by
    apply (hx.toIntegralSolution.coord 0).le_const
    · intro u hu _
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (growth_bounds p (hp u hu)).1) (hp u hu 1).1
    · rw [hx.toIntegralSolution.start]
      linarith [hi.s.2]
  have hr := Real.rpow_nonneg (hx.enzyme t ht) p.power
  have hc := Real.rpow_nonneg (by linarith [p.hscale.1] : 0 ≤ p.scale) p.power
  have hf := div_nonneg (mul_nonneg (by linarith [p.hburden.1] : 0 ≤ p.burden) hr)
    (add_nonneg hc hr)
  have hn := mul_nonneg (by linarith [p.hrate.1] : 0 ≤ p.rate) (hp t ht 0).1
  exact (mul_le_of_le_one_right hn (sub_le_self _ hf)).trans
    ((mul_le_mul p.hrate.2 (hs t ht) (hp t ht 0).1 (by norm_num)).trans (by norm_num))

theorem m_cap (hi : Initial x₀) (hd : Demand d) (hv : Schedule v)
    (hx : Run p d (fixed v) x₀ x) : ∀ t ∈ horizon, x t 3 ≤ 1.86 := by
  apply (hx.toIntegralSolution.coord 3).le_const
  · intro t ht h
    change p.a * x t 2 - (p.b + growth p (x t)) * x t 3 - removal p (d t) (x t 3) ≤ 0
    have hp := hx.bounds hd hv.policy hi t ht
    have hg := (growth_bounds p hp).1
    linarith [mul_le_mul_of_nonneg_right p.ha.2 (hp 2).1, enzyme_cap hi hd hv hx t ht,
      mul_le_mul_of_nonneg_right (add_le_add p.hb.1 hg) (hp 3).1,
      (removal_bounds p (hd.2 t ht) (hp 3).1).1]
  · rw [hx.toIntegralSolution.start]
    linarith [hi.m.2]

theorem stepped_loss (p : Plant) {α m : ℝ} (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (hm : m ∈ Icc 0 (1.86)) : 0.86 * m ≤ removal p α m := by
  have hk := mul_nonneg p.hk.1 hm.1
  apply (le_div_iff₀ (show 0 < 1 + p.k * m by linarith)).mpr
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hm.1
  linarith [mul_le_mul p.hk.2 hm.2 hm.1 (by norm_num), ha.1]

end
end OneBit
