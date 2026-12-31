/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import MathlibExt.Probability.ItoIntegralProperties
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# One-step Euler error for a driftless Itô equation

Consider a solution starting at the deterministic point `x` with diffusion
coefficient `g`. The Euler approximation at time `h` freezes `g` at `x` and uses
the same Brownian motion. By the Itô isometry its expected squared error `D`
is the expected energy of the integrand difference. The Lipschitz bound at
`x` gives `D ≤ K² h A`, where `A` is the expected energy of the solution
integrand up to `h`. Combining this with `A ≤ 2 D + 2 (g x)² h` closes the estimate.

The result assumes a solution and finite energy. It concerns a single step.
The defect may depend on the Brownian path throughout the step.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GimleLean.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → ℝ}
    {g : ℝ → ℝ} {x K : ℝ}

/-- Integrating a frozen coefficient gives its multiple of the endpoint. -/
theorem ito_constant (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P)
    (c : ℝ) (t : ℝ≥0) :
    itoIntegral P F B (fun _ _ => c) t =ᵐ[P] fun ω => c * B t ω := by
  let J := fun u (_ : Ω) => (Set.Ioc 0 t).indicator (fun _ => c) u
  have he : itoIntegralL2 P F B (fun _ _ => c) t = itoIntegralL2 P F B J t :=
    itoIntegralL2_congr hB hBF hInd fun _ hu _ => (Set.indicator_of_mem hu (fun _ => c)).symm
  refine (itoIntegral_ae_eq P F B _ t).trans ?_
  rw [he]
  refine (itoIntegral_ae_eq P F B J t).symm.trans ?_
  have hi := itoIntegral_indicator_Ioc hB hBF hInd (zero_le (a := t)) (ξ := fun _ => c)
    measurable_const |c| (fun _ => le_rfl) t
  filter_upwards [hi, hB.eval_zero_ae_eq_zero] with ω hiω h₀
  simpa [J, h₀] using hiω

/-- A progressive finite-energy integrand has centred Itô integral. -/
theorem ito_centered (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H)
    (hE : ∀ t : ℝ≥0, (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞)
    (t : ℝ≥0) : (∫ ω, itoIntegral P F B H t ω ∂P) = 0 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  have hm := martingale_itoIntegral_of_isProgressive hB hBF hInd hH hE
  have he := hm.setIntegral_eq (show (0 : ℝ≥0) ≤ t from zero_le)
    (s := Set.univ) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at he
  rw [← he]
  have hsq : (∫⁻ ω, ‖itoIntegral P F B H 0 ω‖ₑ ^ 2 ∂P) = 0 := by
    rw [lintegral_itoIntegral_sq_of_isProgressive hB hBF hInd hH 0 (hE 0)]
    simp
  have hz := (lintegral_eq_zero_iff'
    ((memLp_itoIntegral P F B H 0).aestronglyMeasurable.eNorm.pow_const 2)).mp hsq
  refine (integral_congr_ae (g := fun _ => (0 : ℝ)) ?_).trans (integral_zero _ _)
  filter_upwards [hz] with ω hω
  simpa using hω

/-- The expected energy of a constant integrand on the time interval. -/
theorem constant_energy (P : Measure Ω) [IsProbabilityMeasure P] (c : ℝ) (t : ℝ≥0) :
    (∫⁻ _ω, (∫⁻ _u in Set.Ioc (0 : ℝ) t, ‖c‖ₑ ^ 2) ∂P) = ‖c‖ₑ ^ 2 * (t : ℝ≥0∞) := by
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal,
    lintegral_const, measure_univ, mul_one]

/-- The expected energy of the deviation from a frozen coefficient is bounded
by the terminal energy times the step length and the squared Lipschitz bound.
Only fixed-time almost sure comparisons are used before integrating in time. -/
private theorem frozen_error_le (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P)
    {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H)
    (hE : ∀ t : ℝ≥0, (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞)
    {c : ℝ} (hK : 0 ≤ K)
    (hg : ∀ s, ∀ᵐ ω ∂P, |H s ω - c| ≤ K * |itoIntegral P F B H s ω|) (h : ℝ≥0) :
    integrandDist P H (fun _ _ => c) h ≤
      ENNReal.ofReal K ^ 2 *
        (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) h, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P) * (h : ℝ≥0∞) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let A (t : ℝ≥0) := ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P
  have hmono : Monotone A := fun _ _ hst => lintegral_mono fun _ =>
    lintegral_mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst))
  have hm : Measurable fun p : Ω × ℝ => ‖H p.2.toNNReal p.1 - c‖ₑ ^ 2 :=
    (((IsProgressive.measurable_toNNReal hH).comp measurable_swap).sub
      measurable_const).eNorm.pow_const 2
  unfold integrandDist
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _u in Set.Ioc (0 : ℝ) h, ENNReal.ofReal K ^ 2 * A h := by
      refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
      let s := u.toNNReal
      have hsh : s ≤ h := Real.toNNReal_le_iff_le_coe.mpr hu.2
      calc
        _ ≤ ∫⁻ ω, ENNReal.ofReal K ^ 2 * ‖itoIntegral P F B H s ω‖ₑ ^ 2 ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hg s] with ω hω
          change ‖H s ω - c‖ₑ ^ 2 ≤ ENNReal.ofReal K ^ 2 * ‖itoIntegral P F B H s ω‖ₑ ^ 2
          rw [← mul_pow, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_mul hK]
          exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hω) 2
        _ = ENNReal.ofReal K ^ 2 * A s := by
          rw [lintegral_const_mul' _ _ (by finiteness),
            lintegral_itoIntegral_sq_of_isProgressive hB hBF hInd hH s (hE s)]
        _ ≤ ENNReal.ofReal K ^ 2 * A h := mul_le_mul_right (hmono hsh) _
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- Absorb the contribution of the defect in the energy inequality. -/
private theorem absorb_error {A D : ℝ≥0∞} {c : ℝ} {h : ℝ≥0}
    (hK : 0 ≤ K) (hh : 4 * K ^ 2 * (h : ℝ) ≤ 1) (hA : A ≠ ∞)
    (hD : D ≤ ENNReal.ofReal K ^ 2 * A * (h : ℝ≥0∞))
    (hT : A ≤ 2 * D + 2 * (‖c‖ₑ ^ 2 * (h : ℝ≥0∞))) :
    D.toReal ≤ 4 * K ^ 2 * c ^ 2 * (h : ℝ) ^ 2 := by
  have hd : D ≠ ∞ := ne_top_of_le_ne_top (by finiteness) hD
  have h₁ := ENNReal.toReal_mono (by finiteness) hD
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hK,
    ENNReal.coe_toReal] at h₁
  have h₂ := ENNReal.toReal_mono (by finiteness) hT
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), sq_abs,
    ENNReal.coe_toReal] at h₂
  have he : A.toReal ≤ 4 * c ^ 2 * h := by
    linarith [mul_le_mul_of_nonneg_right hh (ENNReal.toReal_nonneg (a := A))]
  exact h₁.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he
    (sq_nonneg K)) h.coe_nonneg).trans_eq (by ring))

/-- The Euler defect of a driftless Itô solution from a deterministic point
is centred and has second moment of order h² for a sufficiently short step. -/
theorem diffusion_defect_moments (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P)
    (hH : IsProgressive F (fun s ω => g (X s ω)))
    (hE : ∀ t : ℝ≥0, (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖g (X u.toNNReal ω)‖ₑ ^ 2) ∂P) ≠ ∞)
    (hs : ∀ t, X t =ᵐ[P] fun ω => x + itoIntegral P F B (fun s w => g (X s w)) t ω)
    (hK : 0 ≤ K) (hg : ∀ z, |g z - g x| ≤ K * |z - x|)
    (h : ℝ≥0) (hh : 4 * K ^ 2 * (h : ℝ) ≤ 1) :
    let R := fun ω => X h ω - (x + g x * B h ω)
    Integrable R P ∧ Integrable (fun ω => R ω ^ 2) P ∧
      (∫ ω, R ω ∂P) = 0 ∧
      (∫ ω, R ω ^ 2 ∂P) ≤ 4 * K ^ 2 * (g x) ^ 2 * (h : ℝ) ^ 2 := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  intro R
  let H := fun s ω => g (X s ω)
  let C := fun (_ : ℝ≥0) (_ : Ω) => g x
  have hc : IsProgressive F C := isProgressive_const F _
  have he (t : ℝ≥0) :
      (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖C u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞ := by
    unfold C
    rw [constant_energy]
    finiteness
  have hr : R =ᵐ[P] fun ω => itoIntegral P F B H h ω - itoIntegral P F B C h ω := by
    filter_upwards [hs h, ito_constant hB hBF hInd (g x) h] with ω hsω hcω
    unfold R H C
    rw [hsω, hcω]
    ring
  obtain ⟨hl, hiso⟩ := itoIntegral_isometry_sub_of_isPreBrownianReal
    hB hBF hInd hH hc h (hE h) (he h)
  have hR : MemLp R 2 P := hl.ae_eq hr.symm
  refine ⟨hR.integrable one_le_two, hR.integrable_sq, ?_, ?_⟩
  · rw [integral_congr_ae hr,
      integral_sub ((memLp_itoIntegral P F B H h).integrable one_le_two)
        ((memLp_itoIntegral P F B C h).integrable one_le_two),
      ito_centered hB hBF hInd hH hE, ito_centered hB hBF hInd hc he, sub_zero]
  have hid : (∫ ω, R ω ^ 2 ∂P) = (integrandDist P H C h).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg (R ω))
      hR.integrable_sq.aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    refine Eq.trans ?_ hiso
    refine lintegral_congr_ae ?_
    filter_upwards [hr] with ω hω
    rw [hω, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [hid]
  refine absorb_error hK hh (hE h) (frozen_error_le hB hBF hInd hH hE hK ?_ h) ?_
  · intro s
    filter_upwards [hs s] with ω hω
    have hgω := hg (X s ω)
    rw [hω, add_sub_cancel_left] at hgω
    rwa [hω]
  · have htri := integrandDist_le (P := P) (X := H) (Y := fun _ _ => 0) (Z := C)
      (IsProgressive.measurable_toNNReal hH) measurable_const measurable_const h
    simpa only [integrandDist, H, C, sub_zero, zero_sub, eNorm_neg, constant_energy] using htri

end GimleLean.Probability
