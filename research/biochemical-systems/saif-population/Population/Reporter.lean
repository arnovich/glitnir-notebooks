import Population.Signal

/-! # Exact reporter moments with opposite fractions in the band

The mean is the calibrated signal at the threshold. In this example a
reporter clearance d and an upper distance 7d are also known. The two
fractions are the sharp extremes even if variance is supplied too.
-/

namespace Population
open Set
noncomputable section

structure ReporterData (k c T d : ℝ) (p : Mix) : Prop where
  range : ∀ i, |score k c T (p.time i)| ∈ Icc d (7*d)
  avg : p.mean (report (1+k) T) = report (1+k) T c
  var : p.variance (report (1+k) T) = 7*d^2

namespace Crossing
variable {l c T k d : ℝ} (w : Crossing l c T)
include w

private theorem bracket (kn : 0 ≤ k) {a : ℝ}
    (ha : a ∈ Icc l T) (range : |score k c T a| ∈ Icc d (7*d)) :
    8*d*tracking T a - 7*d ≤ score k c T a ∧
    score k c T a ≤ 8*d*tracking T a - d := by
  rw [w.score_label kn ha]
  split
  next h =>
    rw [abs_of_nonneg h] at range
    constructor <;> linarith only [range.1, range.2]
  next h =>
    rw [abs_of_neg (not_le.mp h)] at range
    constructor <;> linarith only [range.1, range.2]

theorem reporter_bounds (kn : 0 ≤ k) (dp : 0 < d) {p : Mix}
    (off : p.Supported (Icc l T)) (data : ReporterData k c T d p) :
    p.mean (tracking T) ∈ Icc (1/8 : ℝ) (7/8) := by
  have zero : p.mean (score k c T) = 0 := by
    calc
      _ = p.mean (fun t => -1 * report (1+k) T t + report (1+k) T c) :=
        p.congr fun i => by unfold score; ring
      _ = _ := by rw [p.affine, data.avg]; ring
  have left := p.mono (f := fun t => 8*d*tracking T t + -(7*d)) (g := score k c T)
    fun i => (w.bracket kn (off i) (data.range i)).1
  have right := p.mono (f := score k c T) (g := fun t => 8*d*tracking T t + -d)
    fun i => (w.bracket kn (off i) (data.range i)).2
  rw [p.affine, zero] at left right
  exact ⟨le_of_mul_le_mul_left (by linarith only [right]) dp,
    le_of_mul_le_mul_left (by linarith only [left]) dp⟩

private theorem sample (kn : 0 ≤ k) (dp : 0 < d) (span : 7*d ≤ cost k (7/200))
    (i j : ℕ) (count : i+j = 8) (ip : 1 ≤ i) (jp : 1 ≤ j) (prod : (i:ℝ)*j = 7) :
    ∃ p : Mix, Empirical 8 p ∧ p.Supported (Icc l T) ∧ ReporterData k c T d p ∧
      p.mean (tracking T) = j/8 := by
  have n : (i:ℝ)+j = 8 := by exact_mod_cast count
  have ip' : (1:ℝ) ≤ i := by exact_mod_cast ip
  have jp' : (1:ℝ) ≤ j := by exact_mod_cast jp
  have x : (i:ℝ)*d ∈ Icc d (7*d) :=
    ⟨by linarith only [mul_le_mul_of_nonneg_right ip' dp.le],
      mul_le_mul_of_nonneg_right (by linarith only [n,jp']) dp.le⟩
  have y : (j:ℝ)*d ∈ Icc d (7*d) :=
    ⟨by linarith only [mul_le_mul_of_nonneg_right jp' dp.le],
      mul_le_mul_of_nonneg_right (by linarith only [n,ip']) dp.le⟩
  obtain ⟨a, ha, ax⟩ := w.score_span kn (x := -(j*d))
    (by rw [abs_neg, abs_of_nonneg (dp.le.trans y.1)]; exact y.2.trans span)
  obtain ⟨b, hb, by'⟩ := w.score_span kn (x := i*d)
    (by rw [abs_of_nonneg (dp.le.trans x.1)]; exact x.2.trans span)
  have pos : 0 < i+j := by omega
  let p := grouped a b i j pos
  have atTimes := grouped_times a b i j pos
  let S := report (1+k) T
  have sa : S a = S c + j*d := by unfold score at ax; unfold S; linarith only [ax]
  have sb : S b = S c - i*d := by unfold score at by'; unfold S; linarith only [by']
  have mean : p.mean S = S c := by
    unfold p
    rw [grouped_mean, sa, sb, count]
    norm_num
    linarith only [congrArg (fun z => z*S c) n]
  refine ⟨p, count ▸ grouped_equal a b i j pos, ?_, ⟨?_, mean, ?_⟩, ?_⟩
  · intro u
    exact (atTimes u).elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
  · intro u
    unfold p
    rcases atTimes u with h | h
    · rw [h, ax, abs_neg, abs_of_nonneg (dp.le.trans y.1)]; exact y
    · rw [h, by', abs_of_nonneg (dp.le.trans x.1)]; exact x
  · change p.variance S = _
    rw [Mix.variance, mean]
    unfold p
    rw [grouped_mean, sa, sb, count]
    norm_num
    have eq := congrArg (fun z : ℝ => z*d^2/8) (congrArg₂ (· * ·) prod n)
    linarith only [eq]
  · have low : ¬0 ≤ -(j*d) := by linarith only [dp, y.1]
    unfold p
    rw [grouped_mean, w.score_label kn ha, w.score_label kn hb, ax, by', count]
    simp [low, dp.le.trans x.1]

/-- Every atom in the examples stays at a guaranteed distance from
the free threshold, using only the assumed reporter clearance. -/
theorem clearance (kn : 0 ≤ k) {p : Mix} (off : p.Supported (Icc l T))
    (data : ReporterData k c T d p) (i : Fin p.size) :
    d ≤ (1+5*k)/4 * |free T (p.time i)-9/5| :=
  (data.range i).1.trans (w.score_distance kn (off i)).2

theorem exact_reporter (kn : 0 ≤ k) (dp : 0 < d) (span : 7*d ≤ cost k (7/200)) :
    (∀ p : Mix, p.Supported (Icc l T) → ReporterData k c T d p →
      p.mean (tracking T) ∈ Icc (1/8 : ℝ) (7/8)) ∧
    (∃ p : Mix, Empirical 8 p ∧ p.Supported (Icc l T) ∧ ReporterData k c T d p ∧
      p.mean (tracking T) = 1/8) ∧
    (∃ p : Mix, Empirical 8 p ∧ p.Supported (Icc l T) ∧ ReporterData k c T d p ∧
      p.mean (tracking T) = 7/8) := by
  refine ⟨fun _ h data => w.reporter_bounds kn dp h data, ?_, ?_⟩
  · simpa only [Nat.cast_one] using
      w.sample kn dp span 7 1 rfl (by decide) (by decide) (by norm_num)
  simpa only [Nat.cast_ofNat] using
    w.sample kn dp span 1 7 rfl (by decide) (by decide) (by norm_num)

end Crossing
end
end Population
