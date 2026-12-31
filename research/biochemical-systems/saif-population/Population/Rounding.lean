import Population.Density

/-! # A matching obstruction with a density bound

Delete a short interval of switch times from one side of the
classification boundary or the other. The same deterministic
rounding rule conceals the difference, even if the whole measured
terminal score distribution is known.
-/

namespace Population
open Filter MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- Uniform law on the timing window with one interval deleted. -/
private def gapLaw (l T r : ℝ) (s : Set ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/(1/20-r)) • (volume : Measure ℝ).restrict (Icc l T \ s)

variable {l c T k r : ℝ} {s U : Set ℝ}

private theorem gap_value (small : r ≤ 3/500) (sub : s ⊆ Icc l T)
    (ms : MeasurableSet s) (hu : MeasurableSet U) :
    (gapLaw l T r s).real U =
      1/(1/20-r) * (volume.real (U ∩ Icc l T) - volume.real (U ∩ s)) := by
  have pos : 0 < 1/20-r := by linarith only [small]
  have eq : U ∩ (Icc l T \ s) = (U ∩ Icc l T) \ (U ∩ s) := by
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  unfold gapLaw
  rw [measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity),
    measureReal_restrict_apply hu,eq,measureReal_sdiff (inter_subset_inter_right U sub)
      (hu.inter ms) (measure_ne_top_of_subset inter_subset_right (by
        rw [Real.volume_Icc]
        exact ENNReal.ofReal_ne_top))]

private theorem gap_info (width : T-l = 1/20) (small : r ≤ 3/500) (sub : s ⊆ Icc l T)
    (ms : MeasurableSet s) (len : volume.real s = r) :
    IsProbabilityMeasure (gapLaw l T r s) ∧ Capped (gapLaw l T r s) 40 ∧
      ∀ᵐ a ∂gapLaw l T r s, a ∈ Icc l T := by
  have pos : 0 < 1/20-r := by linarith only [small]
  refine ⟨⟨?_⟩,?_,?_⟩
  · have eq := gap_value small sub ms MeasurableSet.univ
    rw [univ_inter,univ_inter,Real.volume_real_Icc_of_le (by linarith only [width] : l ≤ T),
      width,len,one_div, inv_mul_cancel₀ pos.ne'] at eq
    have fin : gapLaw l T r s univ ≠ ∞ := by
      intro inf
      simp [measureReal_def,inf] at eq
    have mass := ofReal_measureReal fin
    rw [eq,ENNReal.ofReal_one] at mass
    exact mass.symm
  · intro V
    have le : 1/(1/20-r) ≤ 40 := (div_le_iff₀ pos).mpr (by linarith only [small])
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal le) (Measure.restrict_le_self V)
  apply Measure.ae_smul_measure
  filter_upwards [ae_restrict_mem (measurableSet_Icc.diff ms)] with a ha using ha.1

/-- Scores at distance at most e from zero are recorded as zero. -/
def roundScore (e x : ℝ) := if |x| ≤ e then 0 else x

theorem round_error {e : ℝ} (en : 0 ≤ e) (x : ℝ) : |roundScore e x - x| ≤ e := by
  unfold roundScore
  split
  next h => simpa only [zero_sub,abs_neg] using h
  simpa only [sub_self,abs_zero] using en

private theorem lost {Z : Probe} {V : Set ℝ} [Decidable (0 ∈ V)] (zero : ∀ a ∈ s, Z a = 0)
    (len : volume.real s = r) :
    volume.real ((Z ⁻¹' V) ∩ s) = if 0 ∈ V then r else 0 := by
  split
  next has =>
    have subset : s ⊆ Z ⁻¹' V := fun a ha => by
      change Z a ∈ V
      rwa [zero a ha]
    rwa [inter_eq_self_of_subset_right subset]
  next missing =>
    have eq : (Z ⁻¹' V) ∩ s = ∅ := by
      ext a
      exact iff_false_intro fun ha => missing (zero a ha.2 ▸ (show Z a ∈ V from ha.1))
    rw [eq,measureReal_empty]

namespace Crossing
variable (w : Crossing l c T)
include w

/-- Even the entire terminal measured score law can agree. For
each positive r up to 0.006, the same rounding rule at tolerance
e = (k+0.2)·5.2·r gives a fraction discrepancy r/(0.05-r)
between laws whose densities are bounded by 40. -/
theorem indistinguishable (kn : 0 ≤ k) (rp : 0 < r) (small : r ≤ 3/500) :
    ∃ (μ ν : Measure ℝ) (Z : Probe),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Capped μ 40 ∧ Capped ν 40 ∧
      (∀ᵐ a ∂μ, a ∈ Icc l T) ∧ (∀ᵐ a ∂ν, a ∈ Icc l T) ∧
      Measurable Z ∧ (∀ a ∈ Icc l T, Z a =
        roundScore ((k+1/5)*(26/5)*r) (score k c T a)) ∧
      μ.map Z = ν.map Z ∧ fraction ν T - fraction μ T = r/(1/20-r) := by
  classical
  let L := Ioo (c-r) c
  let R := Ioo c (c+r)
  have left : L ⊆ Icc l T := fun a ha =>
    ⟨by linarith only [ha.1,small,w.interior_margin.1],ha.2.le.trans w.right.le⟩
  have right : R ⊆ Icc l T := fun a ha =>
    ⟨w.left.le.trans ha.1.le,by linarith only [ha.2,small,w.interior_margin.2]⟩
  have lenL : volume.real L = r := by
    unfold L
    rw [Real.volume_real_Ioo_of_le (by linarith only [rp] : c-r ≤ c)]
    ring
  have lenR : volume.real R = r := by
    unfold R
    rw [Real.volume_real_Ioo_of_le (by linarith only [rp] : c ≤ c+r)]
    ring
  have width : T-l = 1/20 := by linarith only [w.width]
  obtain ⟨pμ,capμ,offμ⟩ := gap_info width small right measurableSet_Ioo lenR
  obtain ⟨pν,capν,offν⟩ := gap_info width small left measurableSet_Ioo lenL
  let e := (k+1/5)*(26/5)*r
  let signal := (Icc l T).piecewise (score k c T) (fun _ => 0)
  have cont : ContinuousOn (score k c T) (Icc l T) :=
    continuousOn_const.sub (w.reading (1+k) w.endpt)
  have meas : Measurable signal := cont.measurable_piecewise continuousOn_const measurableSet_Icc
  let Z : Probe := fun a => roundScore e (signal a)
  have mz : Measurable Z :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable.comp meas) measurable_const) measurable_const meas
  have expr (a : ℝ) (ha : a ∈ Icc l T) : Z a = roundScore e (score k c T a) := by
    simp [Z,signal,ha]
  have zero (a : ℝ) (ha : a ∈ Icc l T) (h : |a-c| ≤ r) : Z a = 0 := by
    have bound : |score k c T a| ≤ e :=
      (w.score_timing kn ha).2.trans (mul_le_mul_of_nonneg_left h (by positivity))
    rw [expr a ha]
    exact ite_eq_left bound
  have zeroL (a : ℝ) (ha : a ∈ L) : Z a = 0 :=
    zero a (left ha) (abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2,rp]⟩)
  have zeroR (a : ℝ) (ha : a ∈ R) : Z a = 0 :=
    zero a (right ha) (abs_le.mpr ⟨by linarith only [ha.1,rp],by linarith only [ha.2]⟩)
  refine ⟨_,_,Z,pμ,pν,capμ,capν,offμ,offν,mz,expr,?_,?_⟩
  · ext V hv
    rw [Measure.map_apply mz hv,Measure.map_apply mz hv]
    apply (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp
    rw [gap_value small right measurableSet_Ioo (mz hv),
      gap_value small left measurableSet_Ioo (mz hv),lost zeroL lenL,lost zeroR lenR]
  rw [w.fraction_eq offν,w.fraction_eq offμ,
    gap_value small left measurableSet_Ioo measurableSet_Ici,
    gap_value small right measurableSet_Ioo measurableSet_Ici]
  have empty : Ici c ∩ L = ∅ := by
    ext a
    exact iff_false_intro fun ha => ha.2.2.not_ge ha.1
  have sub : R ⊆ Ici c := fun _ h => h.1.le
  rw [empty,measureReal_empty,inter_eq_self_of_subset_right sub,lenR]
  ring

/-- The same tolerances as noisy_example allow population laws
with identical measured distributions but different true fractions. -/
theorem noisy_pair :
    ∃ (μ ν : Measure ℝ) (Z : Probe),
      IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      Capped μ 40 ∧ Capped ν 40 ∧
      (∀ᵐ a ∂μ, a ∈ Icc l T) ∧ (∀ᵐ a ∂ν, a ∈ Icc l T) ∧
      Measurable Z ∧ (∀ a ∈ Icc l T, |Z a-score (1/2) c T a| ≤ 1/5000) ∧
      μ.map Z = ν.map Z ∧ fraction ν T - fraction μ T = 1/909 ∧
      ∀ estimate : Measure ℝ → ℝ,
        1/1818 ≤ |estimate (μ.map Z)-fraction μ T| ∨
        1/1818 ≤ |estimate (ν.map Z)-fraction ν T| := by
  obtain ⟨μ,ν,Z,pm,pn,cm,cn,om,on',meas,read,same,gap⟩ :=
    w.indistinguishable (k := 1/2) (r := 1/18200) (by norm_num) (by norm_num) (by norm_num)
  have size : fraction ν T - fraction μ T = 1/909 := by norm_num at gap; exact gap
  refine ⟨μ,ν,Z,pm,pn,cm,cn,om,on',meas,?_,same,size,?_⟩
  · intro a ha
    rw [read a ha,show ((1/2 : ℝ)+1/5)*(26/5)*(1/18200) = 1/5000 by norm_num]
    exact round_error (by norm_num) _
  intro estimate
  rw [same]
  by_contra! h
  linarith only [size,(abs_lt.mp h.1).2,(abs_lt.mp h.2).1]

end Crossing
end
end Population
