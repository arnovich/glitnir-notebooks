import MissingBit.Model

/-!
# Regularity of the clipped plant

Treat demand and production as two additional coordinates. The instantaneous
field is continuously differentiable on the resulting compact box, including
the face where the enzyme vanishes. This gives one Lipschitz bound for the
whole time interval without imposing time continuity on either signal.
-/

open MeasureTheory Set
open scoped NNReal

namespace MissingBit
noncomputable section

private abbrev Inputs := State × ℝ × ℝ

private def box : Set Inputs :=
  Icc 0 cap ×ˢ Icc 0 (101 / 100) ×ˢ Icc 0 (72 / 5)

private theorem compact_box : IsCompact box :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

private def rates (p : Plant) (z : Inputs) : State :=
  field p z.2.1 z.2.2 z.1

/-- At zero enzyme the power term is still C¹ because the exponent exceeds one. -/
private theorem rates_smooth (p : Plant) : ContDiffOn ℝ 1 (rates p) box := by
  have coord (i : Fin 4) : ContDiffOn ℝ 1 (fun z : Inputs => z.1 i) box :=
    ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).comp contDiff_fst).contDiffOn
  have demand : ContDiffOn ℝ 1 (fun z : Inputs => z.2.1) box :=
    (contDiff_fst.comp contDiff_snd).contDiffOn
  have production : ContDiffOn ℝ 1 (fun z : Inputs => z.2.2) box :=
    (contDiff_snd.comp contDiff_snd).contDiffOn
  have power : ContDiffOn ℝ 1 (fun z : Inputs => (z.1 2) ^ p.power) box :=
    (coord 2).rpow_const_of_le (m := 1) (by norm_num; linarith [p.hpower.1])
  have constant (c : ℝ) : ContDiffOn ℝ 1 (fun _ : Inputs => c) box := contDiffOn_const
  have hg : ContDiffOn ℝ 1 (fun z : Inputs => growth p z.1) box := by
    have hden (z : Inputs) (hz : z ∈ box) : p.scale ^ p.power + (z.1 2) ^ p.power ≠ 0 := by
      have hs : 0 < p.scale := by linarith [p.hscale.1]
      have he : 0 ≤ z.1 2 := hz.1.1 2
      positivity
    exact ((constant p.rate).mul (coord 0)).mul ((constant 1).sub
      (((constant p.burden).mul power).fun_div ((constant (p.scale ^ p.power)).add power) hden))
  have hr : ContDiffOn ℝ 1 (fun z : Inputs => removal p z.2.1 (z.1 3)) box := by
    have hden (z : Inputs) (hz : z ∈ box) : 1 + p.k * z.1 3 ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (mul_nonneg p.hk.1 (hz.1.1 3)))
    exact (demand.mul (coord 3)).fun_div ((constant 1).add ((constant p.k).mul (coord 3))) hden
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  · exact hg.neg.mul (coord 1)
  · exact (hg.sub (constant p.loss)).mul (coord 1)
  · exact production.sub (((constant p.decay).add hg).mul (coord 2))
  · exact (((constant p.a).mul (coord 2)).sub (((constant p.b).add hg).mul (coord 3))).sub hr

/-- Coordinatewise clipping is nonexpanding for the supremum distance. -/
private theorem clip_lip : LipschitzWith 1 clip := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro i
  have he : LipschitzWith 1 (fun z : State => z i) := LipschitzWith.eval i
  simpa only [clip, NNReal.coe_one, one_mul] using
    (((he.const_min (cap i)).const_max 0).dist_le_mul x y)

variable {d : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

private def inputs (d : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) (x : State) : Inputs :=
  (clip x, d t, u t (clip x 3))

private theorem clipped_eq_rates (p : Plant) (d : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    clipped p d u t = rates p ∘ inputs d u t := rfl

private theorem inputs_mem (hd : Demand d) (hu : Policy u) {t : ℝ} (ht : t ∈ horizon)
    (x : State) : inputs d u t x ∈ box :=
  ⟨⟨fun i => (clip_physical x i).1, fun i => (clip_physical x i).2⟩,
    hd.2 t ht, hu.bound t ht _⟩

/-- A uniform Lipschitz constant for every time and every state. -/
theorem clipped_lipschitz (p : Plant) (hd : Demand d) (hu : Policy u) :
    ∃ L : ℝ≥0, ∀ t ∈ horizon, LipschitzWith L (clipped p d u t) := by
  have convex_box : Convex ℝ box :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  obtain ⟨K, hK⟩ := (rates_smooth p).exists_lipschitzOnWith one_ne_zero convex_box compact_box
  obtain ⟨L, hL⟩ := hu.lip
  refine ⟨K * max 1 L, fun t ht => ?_⟩
  have he : LipschitzWith 1 (fun z : State => z 3) := LipschitzWith.eval 3
  have hi : LipschitzWith (max 1 L) (inputs d u t) := by
    have h := clip_lip.prodMk
      ((LipschitzWith.const (d t)).prodMk ((hL t ht).comp (he.comp clip_lip)))
    rw [mul_one, mul_one, max_eq_right (show 0 ≤ L from zero_le)] at h
    exact h
  rw [clipped_eq_rates]
  exact lipschitzOnWith_univ.mp (hK.comp hi.lipschitzOnWith (fun x _ => inputs_mem hd hu ht x))

/-- The box gives a common bound for the rates along every continuous path. -/
theorem clipped_integrable (p : Plant) (hd : Demand d) (hu : Policy u) :
    ∀ x : ℝ → State, ContinuousOn x horizon →
      IntervalIntegrable (fun t => clipped p d u t (x t)) volume 0 25 := by
  classical
  intro x hx
  simp only [clipped_eq_rates, Function.comp_apply]
  have hc := clip_lip.continuous.comp_continuousOn hx
  have hm := (continuous_apply (3 : Fin 4)).comp_continuousOn hc
  have hi : AEStronglyMeasurable (fun t => inputs d u t (x t)) (volume.restrict horizon) :=
    (hc.aestronglyMeasurable measurableSet_Icc).prodMk (hd.1.prodMk (hu.meas _ hm))
  have hcont := (rates_smooth p).continuousOn
  obtain ⟨C, hC⟩ := compact_box.exists_bound_of_continuousOn hcont
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 25)).mpr
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top ?_ C ?_
  · have hmeas := hcont.measurable_piecewise
      (continuousOn_const (c := (0 : State))) compact_box.measurableSet
    refine (hmeas.comp_aemeasurable hi.aemeasurable).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact piecewise_eq_of_mem box _ _ (inputs_mem hd hu ht (x t))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hC (inputs d u t (x t)) (inputs_mem hd hu ht (x t))

end
end MissingBit
