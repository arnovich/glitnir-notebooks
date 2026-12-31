/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.ContinuousItoSums
public import Crossing.GeometricEuler

/-!
# The exponential Brownian path solves a multiplicative Itô equation

The grid error theorem for the reference left sums proves convergence in
probability to the explicit path. An almost-sure subsequence converges to
Atlas's stochastic integral. This identifies the two at each fixed time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GimleLean.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- The exponential path is continuous almost surely. -/
theorem geometric_continuous (hB : IsBrownianReal B P) (σ : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t => geometricPath σ B t ω) := by
  filter_upwards [hB.cont] with ω hw
  unfold geometricPath geometricFactor
  fun_prop

/-- The multiplicative integrand has finite energy on each bounded time interval. -/
theorem geometric_energy (hB : IsPreBrownianReal B P) (σ : ℝ)
    (hm : Measurable fun p : ℝ≥0 × Ω => σ * geometricPath σ B p.1 p.2) (t : ℝ≥0) :
    (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖σ * geometricPath σ B u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞ := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hmoment (s : ℝ≥0) : (∫⁻ ω, ‖geometricPath σ B s ω‖ₑ ^ 2 ∂P) =
      ENNReal.ofReal (Real.exp (σ ^ 2 * s)) := by
    obtain ⟨_, hi, _, hv⟩ := geometricFactor_moments σ s
    have hm' : Measurable (fun d => ‖geometricFactor σ s d‖ₑ ^ 2) := by
      unfold geometricFactor
      fun_prop
    unfold geometricPath
    rw [(hB.hasLaw_eval s).lintegral_comp hm'.aemeasurable, ← hv,
      ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
    simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hm' : Measurable (fun p : Ω × ℝ => ‖σ * geometricPath σ B p.2.toNNReal p.1‖ₑ ^ 2) :=
    (hm.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)).eNorm.pow_const 2
  rw [lintegral_lintegral_swap hm'.aemeasurable]
  refine ne_top_of_le_ne_top (b := ∫⁻ _u in Set.Ioc (0 : ℝ) t,
    ‖σ‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (σ ^ 2 * t))) ?_ ?_
  · rw [setLIntegral_const, Real.volume_Ioc]
    finiteness
  · apply setLIntegral_mono' measurableSet_Ioc
    intro u hu
    simp only [eNorm_mul, mul_pow]
    rw [lintegral_const_mul' _ _ (by finiteness), hmoment]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (Real.toNNReal_le_iff_le_coe.mpr hu.2))
        (sq_nonneg _)))) _

/-- For each fixed time the exponential equals one plus the stochastic
integral of its own value times σ, with the given driver and filtration. -/
theorem geometric_ito (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (F s) P)
    (hBm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2) (σ : ℝ) (T : ℝ≥0) :
    geometricPath σ B T =ᵐ[P]
      fun ω => 1 + itoIntegral P F B (fun t w => σ * geometricPath σ B t w) T ω := by
  let H := fun t ω => σ * geometricPath σ B t ω
  have ha : Adapted F H := by
    intro t
    have hm := hBF t
    unfold H geometricPath geometricFactor
    fun_prop
  have hm : Measurable (fun p : ℝ≥0 × Ω => H p.1 p.2) := by
    unfold H geometricPath geometricFactor
    fun_prop
  have hc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω) :=
    (geometric_continuous hB σ).mono fun _ h => continuous_const.mul h
  obtain ⟨m, hm_top, hlim⟩ := exists_tendsto_ito_sums hB.toIsPreBrownianReal hBF hInd
    ha hm hc T (geometric_energy hB.toIsPreBrownianReal σ hm T)
  let A (n : ℕ) (ω : Ω) :=
    let h := T / (n : ℝ≥0)
    1 + ∑ k ∈ Finset.range n, H (k • h) ω * (B ((k + 1) • h) ω - B (k • h) ω)
  have he : TendstoInMeasure P A atTop (geometricPath σ B T) := by
    apply tendstoInMeasure_iff_norm.mpr
    intro δ hδ
    have hu := ENNReal.tendsto_ofReal
      (tendsto_const_div_atTop_nhds_zero_nat (geometricCost σ T / δ ^ 2))
    rw [ENNReal.ofReal_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp only [Real.norm_eq_abs, abs_sub_comm (A n _) (geometricPath σ B T _)]
    exact geometric_sum_error hB σ T hδ n hn
  obtain ⟨i, hi, hi_lim⟩ := (he.comp hm_top).exists_seq_tendsto_ae
  filter_upwards [hi_lim, hlim] with ω hiω hω
  exact tendsto_nhds_unique hiω (tendsto_const_nhds.add (hω.comp hi.tendsto_atTop))

end GimleLean.Probability
