/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.ContinuousItoSums

/-!
# Identifying a drift and an Itô integral from Euler sums

For each fixed terminal time, the deterministic drift sums converge by path
continuity. For the noise term a single deterministic subsequence suffices to
identify any limit in probability of the full sums.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GimleLean.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {B H A : ℝ≥0 → Ω → ℝ}
    {Y : Ω → ℝ} {x : ℝ} {T : ℝ≥0}

/-- Uniform left sums in the nonnegative time convention of the Itô integral. -/
private theorem tendsto_drift_sums {a : ℝ≥0 → ℝ} (ha : Continuous a) (T : ℝ≥0) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n,
      a (k • (T / (n : ℝ≥0))) * ((T / (n : ℝ≥0) : ℝ≥0) : ℝ)) atTop
      (𝓝 (∫ u in Set.Ioc (0 : ℝ) (T : ℝ), a u.toNNReal)) := by
  have hd := tendsto_sum_riemann_uniform (ha.comp continuous_real_toNNReal) T.coe_nonneg
  rw [intervalIntegral.integral_of_le T.coe_nonneg] at hd
  refine hd.congr fun n => Finset.sum_congr rfl fun k _ => ?_
  have he : (T : ℝ) * k / n = ((k • (T / (n : ℝ≥0))) : ℝ≥0) := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  simp only [Function.comp_apply, he, Real.toNNReal_coe, NNReal.coe_div, NNReal.coe_natCast]

/-- At each fixed time a limit in probability of the coupled uniform sums equals
the initial value plus the drift integral and the Itô integral almost surely. -/
theorem ito_of_euler_sums (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (F s) P)
    (hH : Adapted F H) (hHm : Measurable fun p : ℝ≥0 × Ω => H p.1 p.2)
    (hc : ∀ᵐ ω ∂P, Continuous fun u => H u ω)
    (hE : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) T, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞)
    (hA : ∀ᵐ ω ∂P, Continuous fun u => A u ω)
    (hlim : TendstoInMeasure P (fun (n : ℕ) ω =>
      let h := T / (n : ℝ≥0)
      x + ∑ k ∈ Finset.range n, (A (k • h) ω * (h : ℝ) +
        H (k • h) ω * (B ((k + 1) • h) ω - B (k • h) ω))) atTop Y) :
    ∀ᵐ ω ∂P, Y ω = x + (∫ u in Set.Ioc (0 : ℝ) (T : ℝ), A u.toNNReal ω) +
      itoIntegral P F B H T ω := by
  obtain ⟨m, hm, hsum⟩ := exists_tendsto_ito_sums hB hBF hInd hH hHm hc T hE
  obtain ⟨i, hi, hY⟩ := (hlim.comp hm).exists_seq_tendsto_ae
  filter_upwards [hY, hA, hsum] with ω hy ha hs
  have hd := (tendsto_drift_sums ha T).comp (hm.comp hi.tendsto_atTop)
  have he := (hd.const_add x).add (hs.comp hi.tendsto_atTop)
  refine tendsto_nhds_unique hy (he.congr fun n => ?_)
  simp only [Function.comp_apply, Finset.sum_add_distrib, add_assoc]

end GimleLean.Probability
