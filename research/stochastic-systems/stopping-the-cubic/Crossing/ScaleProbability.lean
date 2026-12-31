/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.ScaleCrossing

/-!
# Exact crossing probability in continuous time

The split chain converges uniformly on the grid along almost every path.
Both discrete bounds pass to the limit. Send the horizon to infinity and
the outer level down to b. The probability of ever reaching b > 1 from one
is the ratio of the scale function at one and at b.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace GimleLean.Probability

open Stepped

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {b : ℝ}

/-- The Brownian increments of the grid with n steps up to T. -/
private noncomputable def gridInput (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) (i : ℕ) : ℝ :=
  B ((i + 1) • (T / (n : ℝ≥0))) ω - B (i • (T / (n : ℝ≥0))) ω

/-- The split chain along those increments. -/
private noncomputable def gridSplit (B : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℕ → ℝ :=
  run (splitStep (fun x => x ^ 3) (T / (n : ℝ≥0))) 1 (gridInput B T n ω)

/-- The one-step error of the scale function summed over the grid. -/
private theorem grid_error_tendsto (C : ℝ) (T : ℝ≥0) :
    Tendsto (fun n : ℕ => (n : ℝ) * (C * (((T / (n : ℝ≥0) : ℝ≥0) : ℝ) *
      √((T / (n : ℝ≥0) : ℝ≥0) : ℝ)))) atTop (𝓝 0) := by
  have ht := tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)
  have hs := (Real.continuous_sqrt.tendsto 0).comp ht
  rw [Real.sqrt_zero] at hs
  have hm := hs.const_mul (C * (T : ℝ))
  rw [mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, NNReal.coe_div, NNReal.coe_natCast]
  field_simp

private theorem grid_small (T : ℝ≥0) (r : ℝ) : ∀ᶠ n : ℕ in atTop,
    ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) ≤ 1 ∧ 2 * ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) * r ^ 2 ≤ 1 := by
  have ht := tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)
  have hh := (ht.const_mul 2).mul_const (r ^ 2)
  rw [mul_zero, zero_mul] at hh
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),
    hh.eventually (ge_mem_nhds zero_lt_one)] with n h₁ h₂
  simpa only [NNReal.coe_div, NNReal.coe_natCast] using And.intro h₁ h₂

private theorem splitStep_measurable (h : ℝ≥0) :
    Measurable (fun q : ℝ × ℝ => splitStep (fun x => x ^ 3) h q.1 q.2) := by
  unfold splitStep dampedFactor geometricFactor
  fun_prop

private theorem hit_measurable (r : ℝ) (h : ℝ≥0) (n : ℕ) :
    MeasurableSet {d | ∃ k ≤ n, r ≤ run (splitStep (fun x => x ^ 3) h) 1 d k} := by
  have he : {d | ∃ k ≤ n, r ≤ run (splitStep (fun x => x ^ 3) h) 1 d k} =
      ⋃ k ∈ Finset.range (n + 1), {d | r ≤ run (splitStep (fun x => x ^ 3) h) 1 d k} := by
    ext d; simp
  rw [he]
  exact Finset.measurableSet_biUnion _ fun k _ =>
    measurableSet_le measurable_const (measurable_run (splitStep_measurable h) 1 k)

private theorem grid_prob (hB : IsBrownianReal B P) (T : ℝ≥0) (r : ℝ) (n : ℕ) :
    P.real {ω | ∃ k ≤ n, r ≤ gridSplit B T n ω k} =
      (pathMeasure (gaussianReal 0 (T / (n : ℝ≥0)))).real
        {d | ∃ k ≤ n, r ≤ run (splitStep (fun x => x ^ 3) (T / (n : ℝ≥0))) 1 d k} :=
  (brownian_increment_law hB (T / (n : ℝ≥0))).measureReal_eq (hit_measurable r _ n)

/-- Chebyshev's inequality for the total Brownian input. -/
private theorem grid_tail (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0 < T) {n : ℕ} (hn : 0 < n) :
    (pathMeasure (gaussianReal 0 (T / (n : ℝ≥0)))).real
      {d | n * ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) / 2 ≤ ∑ k ∈ Finset.range n, d k} ≤ 4 / T := by
  have := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hT' : (0 : ℝ) < T := hT
  have hn' : (n : ℝ≥0) ≠ 0 := by positivity
  have hnT : n • (T / (n : ℝ≥0)) = T := by rw [nsmul_eq_mul, mul_div_cancel₀ _ hn']
  have hnT' : n * ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) = T := by
    rw [← NNReal.coe_natCast, ← NNReal.coe_mul, mul_div_cancel₀ _ hn']
  rw [← (brownian_increment_law hB (T / (n : ℝ≥0))).measureReal_eq
    (p := fun d => n * ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) / 2 ≤ ∑ k ∈ Finset.range n, d k)
    (measurableSet_le measurable_const (by fun_prop))]
  have hsum (ω : Ω) : ∑ k ∈ Finset.range n, (B ((k + 1) • (T / (n : ℝ≥0))) ω -
      B (k • (T / (n : ℝ≥0))) ω) = (B T - B 0) ω := by
    rw [Finset.sum_range_sub (fun k => B (k • (T / (n : ℝ≥0))) ω), hnT, zero_nsmul]
    rfl
  simp only [hsum, hnT']
  have hlaw := hB.toIsPreBrownianReal.hasLaw_sub T 0
  have hv : nndist (T : ℝ) ((0 : ℝ≥0) : ℝ) = T := by
    apply NNReal.eq
    simp
  rw [hlaw.measureReal_eq (p := fun x => (T : ℝ) / 2 ≤ x) measurableSet_Ici]
  have hg : gaussianReal 0 (nndist T.1 (0 : ℝ≥0).1) = gaussianReal 0 T := congrArg _ hv
  rw [hg]
  have hm := gaussian_twoMoment T
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := gaussianReal 0 T)
    (ae_of_all _ fun d : ℝ => sq_nonneg d) hm.integrable_sq ((T : ℝ) ^ 2 / 4)
  rw [hm.second] at hmk
  have hsub : (gaussianReal 0 T).real {x : ℝ | (T : ℝ) / 2 ≤ x} ≤
      (gaussianReal 0 T).real {x : ℝ | (T : ℝ) ^ 2 / 4 ≤ x ^ 2} := by
    refine measureReal_mono fun x (hx : (T : ℝ) / 2 ≤ x) => ?_
    change (T : ℝ) ^ 2 / 4 ≤ x ^ 2
    nlinarith
  refine hsub.trans ?_
  rw [le_div_iff₀ hT']
  have : (T : ℝ) * (T * (gaussianReal 0 T).real {x : ℝ | (T : ℝ) ^ 2 / 4 ≤ x ^ 2}) ≤ T * 4 := by
    linarith
  linarith [le_of_mul_le_mul_left this hT']

/-- Upper bound on a finite horizon. -/
theorem cubic_hit_le (hB : IsBrownianReal B P) (T : ℝ≥0) (hb : 1 < b) :
    P {ω | ∃ t ≤ T, b ≤ cubicNoise B t ω} ≤ ENNReal.ofReal (cubicScale 1 / cubicScale b) := by
  have := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hb₀ : 0 < b := zero_lt_one.trans hb
  refine grid_transfer_of_approximation (Y := cubicNoise B) (T := T)
    (q := fun r => cubicScale 1 / cubicScale r) hb₀ (cubicNoise_continuous hB)
    (continuousAt_const.div cubicScale_continuous.continuousAt (cubicScale_pos hb₀).ne')
    (gridSplit B T) (fun _ _ => ∅) ?_ ?_
  · intro r hr hrb
    filter_upwards [cubic_noise_approx hB T (half_pos (sub_pos.mpr hrb))] with ω hω
    filter_upwards [hω] with n hn _ _ k hk
    have h := (le_abs_self _).trans (hn k hk)
    change cubicNoise B (k • (T / (n : ℝ≥0))) ω ≤ gridSplit B T n ω k + (b - r) / 2
    unfold gridSplit gridInput
    linarith
  · intro r hr hrb ε hε
    simp only [measure_empty, add_zero]
    have hSr := cubicScale_pos hr
    rcases le_or_gt r 1 with hr₁ | hr₁
    · refine Frequently.of_forall fun n => prob_le_one.trans (ENNReal.one_le_ofReal.mpr ?_)
      have := (one_le_div hSr).mpr (cubicScale_mono hr.le hr₁)
      linarith
    obtain ⟨C, hC, hcross⟩ := split_crossing hr₁ hrb
    apply Eventually.frequently
    filter_upwards [grid_small T r,
      (grid_error_tendsto C T).eventually_lt_const (mul_pos hε hSr)] with n hn he
    have h := (hcross _ n hn.1 hn.2).1
    rw [← grid_prob hB] at h
    rw [← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    have : P.real {ω | ∃ k ≤ n, r ≤ gridSplit B T n ω k} ≤
        (cubicScale 1 + ε * cubicScale r) / cubicScale r := by
      rw [le_div_iff₀ hSr]
      linarith
    rwa [add_div, mul_div_cancel_right₀ _ hSr.ne'] at this

private theorem cubic_hit_nullMeasurable (hB : IsBrownianReal B P) (T : ℝ≥0) (b : ℝ) :
    NullMeasurableSet {ω | ∃ t ≤ T, b ≤ cubicNoise B t ω} P := by
  refine nullMeasurableSet_hit (cubicNoise_continuous hB) fun t => ?_
  -- the value at t is an almost sure limit of measurable grid values
  have hm (n : ℕ) : AEMeasurable (fun ω => gridSplit B t n ω n) P :=
    (measurable_run (splitStep_measurable _) 1 n).comp_aemeasurable
      (brownian_increment_law hB (t / (n : ℝ≥0))).aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae atTop hm ?_
  have ha (i : ℕ) := cubic_noise_approx hB t (δ := 1 / ((i : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.mpr ha] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hω i).and (eventually_gt_atTop 0))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨h, hn₀⟩ := hN n hn
  have hn' : (n : ℝ≥0) ≠ 0 := by positivity
  have hnT : n • (t / (n : ℝ≥0)) = t := by rw [nsmul_eq_mul, mul_div_cancel₀ _ hn']
  have h := h n le_rfl
  rw [hnT, abs_sub_comm] at h
  exact lt_of_le_of_lt h hi

/-- Lower bound on a finite horizon, with an explicit remainder that
vanishes as the horizon grows. -/
theorem cubic_hit_ge (hB : IsBrownianReal B P) {T : ℝ≥0} (hT : 0 < T) (hb : 1 < b) {R : ℝ}
    (hR : b < R) :
    cubicScale 1 - cubicScale (Real.exp (-(T : ℝ))) - cubicScale R * (4 / T) ≤
      cubicScale R * P.real {ω | ∃ t ≤ T, b ≤ cubicNoise B t ω} := by
  have := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let r := (b + R) / 2
  have hbr : b < r := by unfold r; linarith
  have hrR : r < R := by unfold r; linarith
  have hSR := cubicScale_pos (zero_lt_one.trans (hb.trans hR))
  obtain ⟨C, hC, hcross⟩ := split_crossing (hb.trans hbr) hrR
  let H := {ω | ∃ t ≤ T, b ≤ cubicNoise B t ω}
  let A := fun n : ℕ => {ω | ∃ k ≤ n, r ≤ gridSplit B T n ω k}
  let miss := fun m : ℕ => {ω | ∀ n ≥ m, ω ∉ A n}
  have hmono : Monotone miss := fun _ _ h _ hw n hn => hw n (h.trans hn)
  have hAm (n : ℕ) : NullMeasurableSet (A n) P :=
    (brownian_increment_law hB (T / (n : ℝ≥0))).aemeasurable.nullMeasurableSet_preimage
      (hit_measurable r _ n)
  have hsub : (Hᶜ : Set Ω) ≤ᵐ[P] ⋃ m, miss m := by
    filter_upwards [cubic_noise_approx hB T (sub_pos.mpr hbr)] with ω hω hno
    apply Set.mem_iUnion.mpr
    apply eventually_atTop.mp
    filter_upwards [hω] with n hn
    rintro ⟨k, hk, hhit⟩
    refine hno ⟨k • (T / (n : ℝ≥0)), ?_, ?_⟩
    · by_cases hn₀ : n = 0
      · simp [hn₀]
      have hn' : (n : ℝ≥0) ≠ 0 := by positivity
      calc k • (T / (n : ℝ≥0)) ≤ n • (T / (n : ℝ≥0)) := nsmul_le_nsmul_left zero_le hk
        _ = T := by rw [nsmul_eq_mul, mul_div_cancel₀ _ hn']
    · have h := (abs_le.mp (hn k hk)).1
      have hh : r ≤ run (splitStep (fun x => x ^ 3) (T / (n : ℝ≥0))) 1
        (fun i : ℕ => B ((i + 1) • (T / (n : ℝ≥0))) ω - B (i • (T / (n : ℝ≥0))) ω) k := hhit
      linarith
  let c := (cubicScale 1 - cubicScale (Real.exp (-(T : ℝ))) - cubicScale R * (4 / T)) / cubicScale R
  have hbound : P Hᶜ ≤ ENNReal.ofReal (1 - c) := by
    refine (measure_mono_ae hsub).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun m => ?_
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨n, hn, herr, hsm, hn₀⟩ := ((eventually_ge_atTop m).and
      (((grid_error_tendsto C T).eventually_lt_const (mul_pos hε' hSR)).and
      ((grid_small T r).and (eventually_gt_atTop 0)))).exists
    have h := (hcross _ n hsm.1 hsm.2).2
    rw [← grid_prob hB] at h
    have ht := mul_le_mul_of_nonneg_left (grid_tail hB hT hn₀) hSR.le
    have hnT : n * ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) = T := by
      rw [← NNReal.coe_natCast, ← NNReal.coe_mul, mul_div_cancel₀ _ (by positivity)]
    rw [hnT] at h ht
    have hp : c - ε ≤ P.real (A n) := by
      have : cubicScale R * (c - ε) ≤ cubicScale R * P.real (A n) := by
        have hc : cubicScale R * c = cubicScale 1 - cubicScale (Real.exp (-(T : ℝ))) -
          cubicScale R * (4 / T) := mul_div_cancel₀ _ hSR.ne'
        rw [mul_sub, hc]
        linarith
      exact le_of_mul_le_mul_left this hSR
    calc P (miss m) ≤ P (A n)ᶜ := measure_mono fun _ hw => hw n hn
      _ = ENNReal.ofReal (P.real (A n)ᶜ) := (ofReal_measureReal).symm
      _ ≤ ENNReal.ofReal (1 - c + ε) := by
        apply ENNReal.ofReal_le_ofReal
        rw [probReal_compl_eq_one_sub₀ (hAm n)]
        linarith
      _ ≤ _ := ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal])
  have hH := cubic_hit_nullMeasurable hB T b
  have hle : c ≤ P.real H := by
    by_contra hlt
    have h1 : P.real Hᶜ = 1 - P.real H := probReal_compl_eq_one_sub₀ hH
    rw [← ofReal_measureReal, h1] at hbound
    have hp1 : P.real H ≤ 1 := measureReal_le_one
    rcases lt_or_ge 0 (1 - c) with hc | hc
    · have := (ENNReal.ofReal_le_ofReal_iff hc.le).mp hbound
      linarith [not_le.mp hlt]
    · rw [ENNReal.ofReal_eq_zero.mpr hc] at hbound
      have := ENNReal.ofReal_eq_zero.mp (le_zero_iff.mp hbound)
      linarith [cubicScale_mono zero_le_one hb.le, cubicScale_pos (Real.exp_pos (-(T : ℝ))),
        (div_lt_one hSR).mpr (show cubicScale 1 - cubicScale (Real.exp (-(T : ℝ))) -
          cubicScale R * (4 / T) < cubicScale R by
          have := cubicScale_mono zero_le_one (hb.trans hR).le
          have := cubicScale_pos (Real.exp_pos (-(T : ℝ)))
          have : 0 ≤ cubicScale R * (4 / T) := by positivity
          linarith)]
  calc _ = cubicScale R * c := (mul_div_cancel₀ _ hSR.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hSR.le

/-- The solution started at one ever reaches b > 1 with probability S(1)/S(b). -/
theorem cubic_hit_probability (hB : IsBrownianReal B P) (hb : 1 < b) :
    NullMeasurableSet {ω | ∃ t, b ≤ cubicNoise B t ω} P ∧
      P {ω | ∃ t, b ≤ cubicNoise B t ω} = ENNReal.ofReal (cubicScale 1 / cubicScale b) := by
  have := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hm, hle⟩ := hit_ever_of_uniform_bound (Y := cubicNoise B)
    (fun T => cubic_hit_nullMeasurable hB T b) (fun T => cubic_hit_le hB T hb)
  refine ⟨hm, le_antisymm hle ?_⟩
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  have hSb := cubicScale_pos (zero_lt_one.trans hb)
  rw [div_le_iff₀ hSb, mul_comm]
  set p := P.real {ω | ∃ t, b ≤ cubicNoise B t ω}
  have hR (R : ℝ) (hR : b < R) : cubicScale 1 ≤ cubicScale R * p := by
    have hSR := cubicScale_pos (zero_lt_one.trans (hb.trans hR))
    have h₁ : Tendsto (fun n : ℕ => cubicScale (Real.exp (-(n : ℝ)))) atTop (𝓝 0) := by
      have := (cubicScale_continuous.tendsto 0).comp
        ((Real.tendsto_exp_neg_atTop_nhds_zero).comp tendsto_natCast_atTop_atTop)
      rwa [cubicScale_zero] at this
    have h₂ := ((tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ)).const_mul (cubicScale R))
    have hl := (h₁.const_sub (cubicScale 1)).sub h₂
    rw [mul_zero, sub_zero, sub_zero] at hl
    refine le_of_tendsto hl ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have h := cubic_hit_ge hB (T := (n : ℝ≥0)) (by positivity) hb hR
    rw [NNReal.coe_natCast] at h
    refine h.trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) hSR.le)
    rintro ω ⟨t, _, ht⟩
    exact ⟨t, ht⟩
  have hlim : Tendsto (fun R => cubicScale R * p) (𝓝[>] b) (𝓝 (cubicScale b * p)) :=
    (cubicScale_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul_const p
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hR)

/-- The complementary event: staying strictly between zero and b forever. -/
theorem cubic_stay_probability (hB : IsBrownianReal B P) (hb : 1 < b) :
    P {ω | ∀ t, 0 < cubicNoise B t ω ∧ cubicNoise B t ω < b} =
      ENNReal.ofReal (1 - cubicScale 1 / cubicScale b) := by
  have := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hm, hp⟩ := cubic_hit_probability hB hb
  have he : {ω | ∀ t, 0 < cubicNoise B t ω ∧ cubicNoise B t ω < b} =
      {ω | ∃ t, b ≤ cubicNoise B t ω}ᶜ := by
    ext ω
    simp [cubicNoise_pos]
  rw [he, prob_compl_eq_one_sub₀ hm, hp, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub]
  exact div_nonneg (cubicScale_pos zero_lt_one).le (cubicScale_pos (zero_lt_one.trans hb)).le

end GimleLean.Probability
