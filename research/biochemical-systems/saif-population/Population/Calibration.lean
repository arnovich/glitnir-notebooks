import Population.Signal

/-! # A calibrated continuous statistic with a clearance guarantee

The transformation is applied to individual readings before taking
a population mean. Its argument is calibrated threshold minus measured
signal. Account for error in either quantity by a combined tolerance e.
-/

namespace Population
open Set
noncomputable section

def ramp (h x : ℝ) := max 0 (min 1 (x/h))

theorem ramp_continuous (h : ℝ) : Continuous (ramp h) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const h))

theorem ramp_range (h x : ℝ) : ramp h x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem ramp_low {h x : ℝ} (hp : 0 < h) (xn : x ≤ 0) : ramp h x = 0 :=
  max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg xn hp.le))

theorem ramp_high {h x : ℝ} (hp : 0 < h) (large : h ≤ x) : ramp h x = 1 := by
  unfold ramp
  rw [min_eq_left ((le_div_iff₀ hp).mpr (by simpa only [one_mul] using large)),
    max_eq_right zero_le_one]

namespace Crossing
variable {l c T k e h d : ℝ} (w : Crossing l c T)
include w

/-- At fixed contrast, the ideal calibrated statistic itself is continuous. -/
theorem continuous_ramp (k h shift : ℝ) :
    ContinuousOn (fun a => ramp h (score k c T a + shift)) (Icc l T) := by
  have signal : ContinuousOn (score k c T) (Icc l T) :=
    continuousOn_const.sub (w.reading (1+k) w.endpt)
  exact (ramp_continuous h).comp_continuousOn (signal.add continuousOn_const)

/-- Without a margin, two averages of shifted ramps bracket the
fraction. This includes the case of mass exactly at the lower edge. -/
theorem ramp_bounds (kn : 0 ≤ k) (hp : 0 < h) {p : Mix} (off : p.Supported (Icc l T))
    (measured : Probe) (err : ∀ i, |measured (p.time i) - score k c T (p.time i)| ≤ e) :
    p.mean (fun a => ramp h (measured a-e)) ≤ p.mean (tracking T) ∧
    p.mean (tracking T) ≤ p.mean (fun a => ramp h (measured a+e+h)) := by
  constructor
  · apply p.mono
    intro i
    rw [w.score_label kn (off i)]
    split
    · exact (ramp_range _ _).2
    next negative =>
      exact (ramp_low hp (by linarith only [negative, (abs_le.mp (err i)).2])).le
  apply p.mono
  intro i
  rw [w.score_label kn (off i)]
  split
  next positive =>
    exact (ramp_high hp (by linarith only [positive, (abs_le.mp (err i)).1])).ge
  exact (ramp_range _ _).1

/-- A separation in signal units suffices. -/
theorem ramp_signal (kn : 0 ≤ k) (hp : 0 < h) {p : Mix}
    (off : p.Supported (Icc l T)) (gap : ∀ i, h + e ≤ |score k c T (p.time i)|)
    (measured : Probe) (err : ∀ i, |measured (p.time i) - score k c T (p.time i)| ≤ e) :
    p.mean (fun a => ramp h (measured a)) = p.mean (tracking T) := by
  apply p.congr
  intro i
  have gap := gap i
  rw [w.score_label kn (off i)]
  split
  next positive =>
    rw [abs_of_nonneg positive] at gap
    exact ramp_high hp (by linarith only [gap, (abs_le.mp (err i)).1])
  next negative =>
    rw [abs_of_neg (not_le.mp negative)] at gap
    exact ramp_low hp (by linarith only [gap, (abs_le.mp (err i)).2, hp])

/-- With enough clearance one such mean gives the exact fraction.
The clearance is stated for the underlying free level. -/
theorem ramp_exact (kn : 0 ≤ k) (hp : 0 < h)
    (dn : 0 ≤ d) (width : h + e ≤ cost k d) {p : Mix}
    (off : p.Supported (Icc l T)) (margin : ∀ i, d ≤ |free T (p.time i) - 9/5|)
    (measured : Probe) (err : ∀ i, |measured (p.time i) - score k c T (p.time i)| ≤ e) :
    p.mean (fun a => ramp h (measured a)) = p.mean (tracking T) :=
  w.ramp_signal kn hp off (fun i => width.trans ((cost_mono kn dn (margin i)).trans
    (w.score_distance kn (off i)).1)) measured err

end Crossing
end
end Population
