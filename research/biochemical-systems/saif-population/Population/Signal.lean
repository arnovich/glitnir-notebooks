import Population.Counts

/-! # The reporter threshold associated with the free threshold

For a fixed response ratio at least one, earlier loading strictly
increases the reading at T and strictly decreases the free level.
The separation estimates here will be used in both directions.
-/

namespace Population
open SAIF Sampling Set
noncomputable section

/-- At response ratio 1+k, this is a lower bound for the signal gap
when the free gap is x. At k=0 the bound is quadratic. -/
def cost (k x : ℝ) := x^2/14 + k*x

theorem cost_mono {k x y : ℝ} (kn : 0 ≤ k) (xn : 0 ≤ x) (le : x ≤ y) :
    cost k x ≤ cost k y := by
  unfold cost
  linarith only [pow_le_pow_left₀ xn le 2, mul_le_mul_of_nonneg_left le kn]

theorem Window.compare {l T a b k : ℝ} (w : Window l T)
    (ha : a ∈ Icc l T) (hb : b ∈ Icc l T) (ab : a ≤ b) (kn : 0 ≤ k) :
    report (1+k) T a - report (1+k) T b ∈
      Icc (cost k (free T b-free T a)) ((1+5*k)/4 * (free T b-free T a)) := by
  have pair := w.pair ha hb ab
  have last := right_mem_Icc.mpr ha.2
  have eq : report (1+k) T a - report (1+k) T b =
      Q (path a) (path b) T + k*C (path a) (path b) T := by
    unfold report free occupied Q Readout.total C
    ring
  rw [eq]
  unfold cost free
  have diff := free_gap (path a) (path b) T
  have low := pair.qPos last
  have hi := pair.orderRatio last
  exact ⟨by linarith only [diff, pair.square last, mul_le_mul_of_nonneg_left diff.ge kn,
      mul_nonneg kn low],
    by linarith only [diff, hi, mul_le_mul_of_nonneg_left diff.le kn,
      mul_le_mul_of_nonneg_left hi kn]⟩

/-- A positive centered score means a reading below the threshold
reading associated with the trajectory at c. -/
def score (k c T a : ℝ) := report (1+k) T c - report (1+k) T a

namespace Crossing
variable {l c T a k : ℝ} (w : Crossing l c T)
include w

theorem score_order (kn : 0 ≤ k) : StrictMonoOn (score k c T) (Icc l T) := by
  intro u hu v hv uv
  have d := sub_pos.mpr (w.strict hu hv uv)
  have pos : 0 < cost k (free T v-free T u) := by unfold cost; positivity
  unfold score
  linarith only [pos, (w.compare hu hv uv.le kn).1]

omit w in
theorem score_zero (k : ℝ) : score k c T c = 0 := by simp [score]

theorem score_label (kn : 0 ≤ k) (ha : a ∈ Icc l T) :
    tracking T a = if 0 ≤ score k c T a then 1 else 0 := by
  rcases le_or_gt c a with later | earlier
  · have sign := (w.score_order kn).monotoneOn w.cut ha later
    rw [score_zero] at sign
    have low := w.strict.monotoneOn w.cut ha later
    rw [w.boundary] at low
    have inside : free T a ∈ Icc (9/5 : ℝ) (11/5) := ⟨low, w.cap ha⟩
    simp [tracking, inBand, sign, inside]
  have sign := (w.score_order kn) ha w.cut earlier
  rw [score_zero] at sign
  have low := w.strict ha w.cut earlier
  rw [w.boundary] at low
  have out : free T a ∉ Icc (9/5 : ℝ) (11/5) := fun h => low.not_ge h.1
  simp [tracking, inBand, out, sign.not_ge]

theorem score_distance (kn : 0 ≤ k) (ha : a ∈ Icc l T) :
    |score k c T a| ∈ Icc (cost k |free T a - 9/5|) ((1+5*k)/4 * |free T a - 9/5|) := by
  rw [← w.boundary]
  rcases le_total c a with later | earlier
  · have sign := (w.score_order kn).monotoneOn w.cut ha later
    rw [score_zero] at sign
    rw [abs_of_nonneg sign, abs_of_nonneg (sub_nonneg.mpr (w.strict.monotoneOn w.cut ha later))]
    exact w.compare w.cut ha later kn
  have sign := (w.score_order kn).monotoneOn ha w.cut earlier
  rw [score_zero] at sign
  rw [abs_of_nonpos sign, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (w.strict.monotoneOn ha w.cut earlier))]
  unfold score
  rw [neg_sub]
  exact w.compare ha w.cut earlier kn

theorem score_span (kn : 0 ≤ k) {x : ℝ} (bound : |x| ≤ cost k (7/200)) :
    ∃ a ∈ Icc l T, score k c T a = x := by
  have lt := (w.left.trans w.right).le
  have ha := left_mem_Icc.mpr lt
  have hb := right_mem_Icc.mpr lt
  have ra := (w.compare ha w.cut w.left.le kn).1
  have rb := (w.compare w.cut hb w.right.le kn).1
  have low := cost_mono (x := 7/200) (y := free T c - free T l) kn (by norm_num)
    (by linarith only [w.first, w.boundary])
  have high := cost_mono (x := 7/200) (y := free T T - free T c) kn (by norm_num)
    (by linarith only [w.last.1, w.boundary])
  have cont : ContinuousOn (score k c T) (Icc l T) :=
    continuousOn_const.sub (w.reading (1+k) w.endpt)
  apply intermediate_value_Icc lt cont
  unfold score
  exact ⟨by linarith only [ra, low, (abs_le.mp bound).1],
    by linarith only [rb, high, (abs_le.mp bound).2]⟩

end Crossing
end
end Population
