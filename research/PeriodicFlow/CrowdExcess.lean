import PeriodicFlow.CrowdLog
import PeriodicFlow.CrowdRate

/-! Separate the logarithmic allowance from the positive excess at each
source. The contributing pairs can enter and leave at zeros of their work. -/
noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

/-- Number of selected outputs from this source in the cutoff. -/
def crowdDegree (N : ℝ) (A : Fan) (q : RefGrid) : ℝ :=
  ((log_finite N).toFinset.filter fun k => A k q).card

/-- Each extra output is charged the kinetic energy of its source. -/
def crowdExcess (N B : ℝ) (A : Fan) (V : Spectrum) : ℝ :=
  ∑ q ∈ (log_finite N).toFinset,
    max 0 (crowdDegree N A q - B * (frequency q^2 * Real.log (1 + frequency q^2))) * ‖V q‖^2

theorem crowd_excess_nonneg (N B : ℝ) (A : Fan) (V : Spectrum) :
    0 ≤ crowdExcess N B A V :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (le_max_left _ _) (sq_nonneg _)

theorem crowd_load_excess (N B : ℝ) (A : Fan) (u : ℝ → Spectrum) (t : ℝ) :
    crowdLoad N A (velocity frequency (u t)) ≤
      B * crowdLog N u t + crowdExcess N B A (velocity frequency (u t)) := by
  unfold crowdLoad crowdLog crowdExcess
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mp (le_max_right _ _)) (sq_nonneg _)

theorem crowd_excess_zero (N B : ℝ) (A : Fan) (V : Spectrum)
    (few : ∀ q ∈ (log_finite N).toFinset,
      crowdDegree N A q ≤ B * (frequency q^2 * Real.log (1 + frequency q^2))) :
    crowdExcess N B A V = 0 := by
  refine Finset.sum_eq_zero fun q hq => ?_
  rw [max_eq_left (sub_nonpos.mpr (few q hq)),zero_mul]

theorem crowd_excess_base (N : ℝ) (A : Fan) (V : Spectrum) :
    crowdExcess N 0 A V = crowdLoad N A V := by
  unfold crowdExcess crowdLoad
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [zero_mul,sub_zero,max_eq_right (by unfold crowdDegree; positivity)]
  rfl

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T : ℝ}

/-- Selected exchanges whose work exceeds a threshold measured at the target. -/
def crowdStrong (C : Fan) (α : ℝ) (V : Spectrum) : Fan :=
  fun k q => C k q ∧ α * frequency k * ‖V k‖^2 < fanWork V k q

theorem crowd_strong_zero (V : Spectrum) :
    crowdStrong (fun k q => frequency q < frequency k) 0 V = crowdPositive V := by
  funext k q
  simp [crowdStrong,crowdPositive]

private theorem crowd_degree_measurable (cut : LogCut (2^n) T Z u f) (C : Fan) (α : ℝ)
    (q : RefGrid) :
    AEMeasurable (fun t => crowdDegree (2^n) (crowdStrong C α (velocity frequency (u t))) q)
      (volume.restrict (Icc 0 T)) := by
  let V := fun t => velocity frequency (u t)
  let W := fun k => {t | crowdStrong C α (V t) k q}
  have eq : (fun t => crowdDegree (2^n) (crowdStrong C α (V t)) q) = fun t =>
      ∑ k ∈ (log_finite ((2:ℝ)^n)).toFinset, (W k).indicator (fun _ => (1:ℝ)) t := by
    funext t
    have one (k : RefGrid) : (W k).indicator (fun _ => (1:ℝ)) t =
        if crowdStrong C α (V t) k q then 1 else 0 := by
      by_cases h : crowdStrong C α (V t) k q <;> simp [W,indicator,h]
    simp only [one,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,crowdDegree]
  rw [eq]
  refine Finset.aemeasurable_fun_sum _ fun k _ => ?_
  by_cases sel : C k q
  · have cont (p : RefGrid) : ContinuousOn (fun t => V t p) (Icc 0 T) := cut.path.vel.cont p
    have work : ContinuousOn (fun t => Complex.I * ⟪refVector k, V t (k-q)⟫_ℂ *
        ⟪V t k, V t q⟫_ℂ) (Icc 0 T) :=
      (continuousOn_const.mul (continuousOn_const.inner (cont (k-q)))).mul ((cont k).inner (cont q))
    have pair : ContinuousOn (fun t => fanWork (V t) k q) (Icc 0 T) :=
      continuousOn_const.mul (Complex.continuous_re.comp_continuousOn work).neg
    have threshold : ContinuousOn (fun t => α * frequency k * ‖V t k‖^2) (Icc 0 T) :=
      continuousOn_const.mul ((cont k).norm.pow 2)
    have same : W k = {t | α * frequency k * ‖V t k‖^2 < fanWork (V t) k q} := by
      ext t
      simp [W,crowdStrong,sel]
    rw [same]
    exact aemeasurable_const.indicator₀
      (nullMeasurableSet_lt (threshold.aemeasurable measurableSet_Icc)
        (pair.aemeasurable measurableSet_Icc))
  have empty : W k = ∅ := by ext t; simp [W,crowdStrong,sel]
  simp [empty]

/-- Pairs above the moving threshold give a measurable count, bounded by the
cutoff cardinality. A fixed finite weighted energy controls the integral. -/
theorem crowd_strong_int (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (B : ℝ) (C : Fan) (α : ℝ) :
    IntervalIntegrable (fun t => crowdExcess (2^n) B (crowdStrong C α (velocity frequency (u t)))
      (velocity frequency (u t))) volume 0 T := by
  let S := (log_finite ((2:ℝ)^n)).toFinset
  let V := fun t => velocity frequency (u t)
  let cap := fun q => max 0 ((S.card : ℝ) - B * (frequency q^2 * Real.log (1 + frequency q^2)))
  have cont : ContinuousOn (fun t => ∑ q ∈ S, cap q * ‖V t q‖^2) (Icc 0 T) :=
    continuousOn_finsetSum _ fun q _ => continuousOn_const.mul ((cut.path.vel.cont q).norm.pow 2)
  have meas : AEMeasurable (fun t => crowdExcess (2^n) B (crowdStrong C α (V t)) (V t))
      (volume.restrict (Icc 0 T)) := by
    refine Finset.aemeasurable_fun_sum _ fun q _ => ?_
    exact (aemeasurable_const.max ((crowd_degree_measurable cut C α q).sub aemeasurable_const)).mul
      (((cut.path.vel.cont q).norm.pow 2).aemeasurable measurableSet_Icc)
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  refine Integrable.mono' cont.integrableOn_Icc meas.aestronglyMeasurable ?_
  refine Eventually.of_forall fun t => ?_
  rw [Real.norm_of_nonneg (crowd_excess_nonneg _ _ _ _)]
  refine Finset.sum_le_sum fun q _ => ?_
  refine mul_le_mul_of_nonneg_right (max_le_max le_rfl (sub_le_sub_right ?_ _)) (sq_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_filter_le S _)

theorem crowd_excess_int (cut : LogCut (2^n) T Z u f) (ht : 0 ≤ T) (B : ℝ) :
    IntervalIntegrable (fun t => crowdExcess (2^n) B (crowdPositive (velocity frequency (u t)))
      (velocity frequency (u t))) volume 0 T := by
  simpa only [crowd_strong_zero] using
    crowd_strong_int cut ht B (fun k q => frequency q < frequency k) 0

end PeriodicFlow
