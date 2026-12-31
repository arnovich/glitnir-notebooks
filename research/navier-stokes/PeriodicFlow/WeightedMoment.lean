import PeriodicFlow.PeakCost
import PeriodicFlow.PeakProjection

/-! A fourth velocity moment costs at most an exponential in the integrated
squared Fourier mass. The constant depends only on the common initial datum. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def weightedInitial (Z : Spectrum) :=
  1 + mass Z + 2 * peakMoment 5 (inverseWeight Z) + peakFactor 5 * mass Z ^ 5

theorem weighted_initial_one (Z : Spectrum) : 1 ≤ weightedInitial Z := by
  have a := peak_moment_nonneg 5 (inverseWeight Z)
  have b := mass_nonneg Z
  unfold weightedInitial peakFactor
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (le_add_of_nonneg_right b) (by positivity)) (by positivity)

variable {N T t Y : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}

theorem weighted_budget_mono (cut : LogCut N T Z u f) (ht : t ∈ Icc (0:ℝ) T) :
    logBudget u t ≤ logBudget u T :=
  intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    ((cut.path.vel.total.pow 2).intervalIntegrable_of_Icc (ht.1.trans ht.2))

private theorem weighted_size (cut : LogCut N T Z u f) (data : PhysicalData Z)
    (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) T) (hy : 0 ≤ Y) (cap : logBudget u T ≤ Y) :
    logSize u t ≤ mass Z * Real.exp Y := by
  have init : logSize u 0 ≤ mass Z := (div_le_div_iff_of_pos_right hn).mp
    ((le_add_of_nonneg_left (mass_nonneg _)).trans (cut.initial data hn))
  refine (peak_growth (cut.shorten ht.2) hn ht.1).trans
    (mul_le_mul init (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (mass_nonneg _))
  linarith only [weighted_budget_mono cut ht,hy,cap]

/-- Simultaneous control of all coefficients at powers two and four,
together with a bound on the full mass. -/
theorem weighted_moment (cut : LogCut N T Z u f) (data : PhysicalData Z)
    (hn : 0 < N) (ht : t ∈ Icc (0:ℝ) T) (hy : 0 ≤ Y) (cap : logBudget u T ≤ Y) :
    logSize u t ≤ weightedInitial Z * Real.exp (6*Y) ∧
    ∀ k : RefGrid, ∀ p : ℕ, p = 2 ∨ p = 4 →
      frequency k ^ p * ‖velocity frequency (u t) k‖ ≤ weightedInitial Z * Real.exp (6*Y) := by
  let L := mass Z * Real.exp Y
  have sz (s : ℝ) (mem : s ∈ Icc (0:ℝ) t) : logSize u s ≤ L :=
    weighted_size cut data hn ⟨mem.1,mem.2.trans ht.2⟩ hy cap
  have seed := peak_retained (cut.shorten ht.2) data 5 hn le_rfl ht.1 sz
  have a := peak_moment_nonneg 5 (inverseWeight Z)
  have b := mass_nonneg Z
  have ce : 0 ≤ peakFactor 5 * L^5 := by unfold peakFactor L; positivity
  have add := mul_le_mul_of_nonneg_left
    ((weighted_budget_mono cut ht).trans (cap.trans
      (show Y ≤ Real.exp Y by linarith only [Real.add_one_le_exp Y]))) ce
  have eq : peakFactor 5 * L^5 * Real.exp Y =
      peakFactor 5 * mass Z ^ 5 * Real.exp (6*Y) := by
    unfold L
    rw [show 6 * Y = (6:ℕ) * Y by norm_num,Real.exp_nat_mul,mul_pow]
    ring
  rw [eq] at add
  have first := mul_le_mul_of_nonneg_left
    (Real.one_le_exp_iff.mpr (show 0 ≤ 6*Y by positivity)) (show 0 ≤ 2 * peakMoment 5 (inverseWeight Z) by positivity)
  have base := (sz t (right_mem_Icc.mpr ht.1)).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (show Y ≤ 6 * Y by linarith only [hy])) b)
  have total : logSize u t + peakMoment 5 (u t) ≤ weightedInitial Z * Real.exp (6*Y) := by
    have pos := mul_nonneg (pow_nonneg hn.le 5) (band_seed_nonneg N N Z u ht.1)
    unfold weightedInitial
    linarith only [base,seed,first,add,pos,Real.exp_pos (6*Y)]
  refine ⟨(le_add_of_nonneg_right (peak_moment_nonneg 5 _)).trans total,?_⟩
  intro k p hp
  have mm : ‖velocity frequency (u t) k‖ ≤ logSize u t :=
    (cut.path.vel.series t ht).le_tsum k (fun _ _ => norm_nonneg _)
  have sum : Summable (fun k => frequency k ^ 5 * ‖u t k‖) := by
    apply summable_of_ne_finset_zero (s := (log_finite N).toFinset)
    intro k hk
    simp [cut.support t ht k (lt_of_not_ge (fun h => hk ((log_finite N).mem_toFinset.mpr h)))]
  have fifth : frequency k ^ 5 * ‖u t k‖ ≤ peakMoment 5 (u t) :=
    sum.le_tsum k (fun j _ => mul_nonneg (pow_nonneg (frequency_nonneg _) _) (norm_nonneg _))
  have fourth : frequency k ^ 4 * ‖velocity frequency (u t) k‖ ≤ peakMoment 5 (u t) := by
    rw [velocity,norm_smul,Real.norm_of_nonneg (frequency_nonneg _),← mul_assoc,← pow_succ]
    exact fifth
  refine le_trans ?_ ((add_le_add mm fourth).trans total)
  rw [← one_mul ‖velocity frequency (u t) k‖,← mul_assoc,← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases hp with rfl | rfl
  · linarith only [sq_nonneg (frequency k ^ 2 - 1),sq_nonneg (frequency k)]
  exact le_add_of_nonneg_left zero_le_one

end PeriodicFlow
