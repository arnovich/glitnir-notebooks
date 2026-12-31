/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.DampedEuler
public import Crossing.DriftDiffusionDefect
public import Crossing.EulerItoSums
public import Crossing.GeometricIto

/-!
# Safety for dX = −X dt + X dB

Identify the exponential trajectory by its left sums. The same coupling
also bounds the discrepancy from Euler, whose squared register has
nonpositive drift on sufficiently fine grids.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GimleLean.Probability

open Stepped

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {b : ℝ}

/-- The exact trajectory is almost surely continuous. -/
theorem damped_continuous (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (fun t => dampedPath B t ω) := by
  filter_upwards [hB.cont] with ω hw
  unfold dampedPath dampedFactor geometricFactor
  fun_prop

/-- Exponential damping preserves finite energy on bounded intervals. -/
theorem damped_energy (hB : IsPreBrownianReal B P)
    (hBm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2) (t : ℝ≥0) :
    (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖dampedPath B u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞ := by
  have hm : Measurable fun p : ℝ≥0 × Ω => (1 : ℝ) * geometricPath 1 B p.1 p.2 := by
    unfold geometricPath geometricFactor
    fun_prop
  refine ne_top_of_le_ne_top (geometric_energy hB 1 hm t) ?_
  refine lintegral_mono fun ω => lintegral_mono fun u => pow_le_pow_left₀ zero_le ?_ 2
  rw [one_mul]
  change ‖Real.exp (-(u.toNNReal : ℝ)) * geometricPath 1 B u.toNNReal ω‖ₑ ≤ _
  rw [eNorm_mul]
  exact mul_le_of_le_one_left zero_le (by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]
    exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr u.toNNReal.coe_nonneg)))

/-- The left sums converge in probability to the damped exponential. -/
private theorem damped_limit (hB : IsBrownianReal B P) (T : ℝ≥0) :
    TendstoInMeasure P (fun (n : ℕ) ω =>
      let h := T / (n : ℝ≥0)
      1 + ∑ k ∈ Finset.range n, (-dampedPath B (k • h) ω * (h : ℝ) +
        dampedPath B (k • h) ω * (B ((k + 1) • h) ω - B (k • h) ω)))
      atTop (dampedPath B T) := by
  apply tendstoInMeasure_iff_norm.mpr
  intro δ hδ
  have hu := ENNReal.tendsto_ofReal
    (tendsto_const_div_atTop_nhds_zero_nat (dampedGridCost T / δ ^ 2))
  rw [ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Real.norm_eq_abs, abs_sub_comm _ (dampedPath B T _)]
  exact damped_sum_error hB T hδ n hn

private theorem damped_adapted (hBF : Adapted F B) : Adapted F (dampedPath B) := by
  intro t
  have hm := hBF t
  unfold dampedPath dampedFactor geometricFactor
  fun_prop

/-- The damped exponential from one satisfies the integral equation
almost surely at each fixed time. -/
theorem damped_ito (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (F s) P)
    (hBm : Measurable fun p : ℝ≥0 × Ω => B p.1 p.2) (T : ℝ≥0) :
    dampedPath B T =ᵐ[P] fun ω =>
      1 + (∫ u in Set.Ioc (0 : ℝ) T, -dampedPath B u.toNNReal ω) +
        itoIntegral P F B (dampedPath B) T ω := by
  have hm : Measurable (fun p : ℝ≥0 × Ω => dampedPath B p.1 p.2) := by
    unfold dampedPath dampedFactor geometricFactor
    fun_prop
  have hc := damped_continuous hB
  exact ito_of_euler_sums (A := fun s ω => -dampedPath B s ω)
    hB.toIsPreBrownianReal hBF hInd (damped_adapted hBF) hm hc
    (damped_energy hB.toIsPreBrownianReal hBm T)
    (hc.mono fun _ h => h.neg) (damped_limit hB T)

/-- A continuous version of the driver supplies progressive solutions
from every real starting point, including negative values and zero. -/
theorem damped_solution (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (F s) P)
    (hc : ∀ ω, Continuous (fun t => B t ω)) (x : ℝ) :
    IsDriftDiffusionSolution P F B (fun y => -y) id x (fun t ω => x * dampedPath B t ω) := by
  have hm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable hc (fun _ => hBF.measurable)
  have he := damped_energy hB.toIsPreBrownianReal hm
  have hp : IsProgressive F (dampedPath B) := by
    refine ((damped_adapted hBF).stronglyAdapted.isStronglyProgressive_of_continuous ?_).isProgressive
    intro ω
    have hw := hc ω
    unfold dampedPath dampedFactor geometricFactor
    fun_prop
  have hx (t : ℝ≥0) :
      (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖x * dampedPath B u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞ := by
    simp only [eNorm_mul, mul_pow, lintegral_const_mul' (‖x‖ₑ ^ 2) _ (by finiteness)]
    exact ENNReal.mul_ne_top (by finiteness) (he t)
  refine ⟨fun t => measurable_const.mul (hp t), ?_, hx, ?_⟩
  · intro t
    simpa only [eNorm_neg] using hx t
  · intro t
    filter_upwards [damped_ito hB hBF hInd hm t, itoIntegral_smul hB hBF hInd hp x t (he t)]
      with ω hω hi
    change x * dampedPath B t ω = x +
      (∫ u in Set.Ioc (0 : ℝ) t, -(x * dampedPath B u.toNNReal ω)) +
        itoIntegral P F B (x • dampedPath B) t ω
    rw [hi, hω, integral_neg, integral_neg, integral_const_mul]
    ring

/-- For sufficiently many steps the mesh is at most one, as needed
for the prefix estimate. -/
theorem eventually_small_grid (T : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, ((T / (n : ℝ≥0) : ℝ≥0) : ℝ) ≤ 1 := by
  simp only [NNReal.coe_div, NNReal.coe_natCast]
  exact (tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).eventually
    (ge_mem_nhds zero_lt_one)

/-- The exact process has a null-measurable crossing event. -/
theorem damped_hit_nullMeasurable (hB : IsBrownianReal B P) (T : ℝ≥0) (b : ℝ) :
    NullMeasurableSet {ω | ∃ t ≤ T, b ≤ |dampedPath B t ω|} P := by
  refine nullMeasurableSet_hit (Y := fun t ω => |dampedPath B t ω|)
    ((damped_continuous hB).mono fun _ h => h.abs) ?_
  intro t
  have hm : Measurable (fun x => |dampedFactor t x|) := by
    unfold dampedFactor geometricFactor
    fun_prop
  exact hm.comp_aemeasurable (hB.toIsPreBrownianReal.aemeasurable t)

/-- Continuous monitoring, including a touch between grid marks. -/
theorem damped_safety (hB : IsBrownianReal B P) (T : ℝ≥0) (hb : 0 < b) :
    P {ω | ∃ t ≤ T, b ≤ |dampedPath B t ω|} ≤
      ENNReal.ofReal (1 / b ^ 2) := by
  refine grid_transfer_of_stochastic_error (T := T)
    (q := fun r => 1 / r ^ 2) hb (damped_continuous hB)
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero _ hb.ne'))
    (fun _ _ _ => by positivity) (fun n ω k =>
      let h := T / (n : ℝ≥0)
      run (fun x d => x + -x * (h : ℝ) + x * d) 1
        (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k) ?_ ?_
  · intro r hr _
    apply Eventually.frequently
    filter_upwards [eventually_small_grid T] with n hn
    apply (damped_breach (gaussian_twoMoment _) hn hr n).measure_le (brownian_increment_law hB (T / n))
    exact ae_of_all _ fun _ ⟨k, hk, hhit⟩ => ⟨k, hk, not_lt.mpr hhit⟩
  · intro δ hδ
    exact ⟨_, tendsto_const_div_atTop_nhds_zero_nat (dampedGridCost T / δ ^ 2),
      damped_grid_error hB T hδ⟩

/-- A horizon-independent bound also controls an eventual hit on the
whole half-line. The event is the increasing union over integer horizons. -/
theorem hit_ever_of_uniform_bound {Y : ℝ≥0 → Ω → ℝ} {q : ℝ≥0∞}
    (hm : ∀ T : ℝ≥0, NullMeasurableSet {ω | ∃ t ≤ T, b ≤ Y t ω} P)
    (hu : ∀ T : ℝ≥0, P {ω | ∃ t ≤ T, b ≤ Y t ω} ≤ q) :
    NullMeasurableSet {ω | ∃ t, b ≤ Y t ω} P ∧ P {ω | ∃ t, b ≤ Y t ω} ≤ q := by
  let hit (n : ℕ) := {ω | ∃ t ≤ (n : ℝ≥0), b ≤ Y t ω}
  have hmono : Monotone hit := by
    rintro m n hmn ω ⟨t, ht, h⟩
    exact ⟨t, ht.trans (Nat.cast_le.mpr hmn), h⟩
  have he : {ω | ∃ t, b ≤ Y t ω} = ⋃ n, hit n := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, t, hn, ht⟩
    · rintro ⟨n, t, _, ht⟩
      exact ⟨t, ht⟩
  rw [he, hmono.measure_iUnion]
  exact ⟨.iUnion fun n => hm n, iSup_le fun n => hu n⟩

end GimleLean.Probability
