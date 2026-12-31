/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.DiffusionDefect
import Crossing.TimeEnergy
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Local Euler error with drift and diffusion

Start a progressive solution and a single Euler step at the same deterministic
point `x` and drive both by the same Brownian motion. We assume finite expected
square energy for both integrands. Global Lipschitz bounds give a common estimate
on their variation during a short step, without an explicit solution formula.

The stochastic integral of the diffusion variation has zero mean. The time
integral of the drift variation gains an extra factor of the step length in
its second moment. This accounts for the different powers of the step length
in the squared bias and the mean-square error.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GimleLean.Probability

/-- A square-integrable drift and diffusion along a progressive solution.
The integral equation is required almost surely for each fixed time. -/
structure IsDriftDiffusionSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (f g : ℝ → ℝ) (x : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop where
  progressive : IsProgressive F X
  drift_energy : ∀ t : ℝ≥0, (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖f (X u.toNNReal ω)‖ₑ ^ 2) ∂P) ≠ ∞
  diffusion_energy : ∀ t : ℝ≥0,
    (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖g (X u.toNNReal ω)‖ₑ ^ 2) ∂P) ≠ ∞
  equation : ∀ t, X t =ᵐ[P] fun ω =>
    x + (∫ u in Set.Ioc (0 : ℝ) t, f (X u.toNNReal ω)) +
      itoIntegral P F B (fun s w => g (X s w)) t ω

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ} {B X : ℝ≥0 → Ω → ℝ}
    {f g : ℝ → ℝ} {x K : ℝ}

/-- Expected square energy on the time interval. -/
private noncomputable def energy (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P

/-- Energy can only increase as the integration window grows. -/
private theorem energy_mono (P : Measure Ω) (H : ℝ≥0 → Ω → ℝ) : Monotone (energy P H) :=
  fun _ _ hst => lintegral_mono fun _ =>
    lintegral_mono_set (Set.Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst))

/-- Composing a progressive process with a Lipschitz coefficient preserves progressivity. -/
private theorem progressive_coeff (hK : 0 ≤ K) (hf : ∀ a b, |f a - f b| ≤ K * |a - b|)
    (hX : IsProgressive F X) : IsProgressive F (fun s ω => f (X s ω)) := by
  have hl : LipschitzWith ⟨K, hK⟩ f :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq]
      exact hf a b
  exact fun t => hl.continuous.measurable.comp (hX t)

/-- The components can be correlated within the time step. -/
private theorem lintegral_sq_add_le {U V : Ω → ℝ} (hU : MemLp U 2 P) :
    (∫⁻ ω, ‖U ω + V ω‖ₑ ^ 2 ∂P) ≤
      2 * ((∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P) + ∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂P) := by
  rw [← lintegral_add_left' (hU.aestronglyMeasurable.eNorm.pow_const 2),
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun ω => ?_
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg (U ω - V ω)])

/-- A bound on the motion from x controls either coefficient's expected squared
variation over the step. The almost sure solution identities can be used at
individual times, since expectation is taken before the time integration. -/
private theorem variation_le [IsProbabilityMeasure P] {A : ℝ≥0∞} {h : ℝ≥0}
    (hK : 0 ≤ K) (hf : ∀ a b, |f a - f b| ≤ K * |a - b|)
    (hX : IsProgressive F X)
    (hmove : ∀ t ≤ h, (∫⁻ ω, ‖X t ω - x‖ₑ ^ 2 ∂P) ≤ A) :
    integrandDist P (fun s ω => f (X s ω)) (fun _ _ => f x) h ≤
      ENNReal.ofReal K ^ 2 * A * (h : ℝ≥0∞) := by
  have hprog := progressive_coeff hK hf hX
  have hm : Measurable fun p : Ω × ℝ => ‖f (X p.2.toNNReal p.1) - f x‖ₑ ^ 2 :=
    (((IsProgressive.measurable_toNNReal hprog).comp measurable_swap).sub
      measurable_const).eNorm.pow_const 2
  unfold integrandDist
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc
    _ ≤ ∫⁻ _u in Set.Ioc (0 : ℝ) h, ENNReal.ofReal K ^ 2 * A := by
      refine setLIntegral_mono' measurableSet_Ioc fun u hu => ?_
      refine le_trans ?_ (mul_le_mul_right (hmove u.toNNReal
        (Real.toNNReal_le_iff_le_coe.mpr hu.2)) (ENNReal.ofReal K ^ 2))
      rw [← lintegral_const_mul' _ _ (by finiteness)]
      refine lintegral_mono fun ω => ?_
      rw [← mul_pow, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_mul hK]
      exact pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal (hf _ _)) 2
    _ = _ := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_coe_nnreal]

/-- Recover a coefficient's energy from its variation and initial value. -/
private theorem energy_le_variation [IsProbabilityMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsProgressive F H) {c : ℝ} {D : ℝ≥0∞} {h : ℝ≥0}
    (hd : integrandDist P H (fun _ _ => c) h ≤ D) :
    energy P H h ≤ 2 * D + 2 * (‖c‖ₑ ^ 2 * (h : ℝ≥0∞)) := by
  have htri := integrandDist_le (P := P) (X := H) (Y := fun _ _ => 0) (Z := fun _ _ => c)
    (IsProgressive.measurable_toNNReal hH) measurable_const measurable_const h
  refine le_trans ?_ (add_le_add (mul_le_mul_right hd 2) le_rfl)
  simpa only [integrandDist, energy, sub_zero, zero_sub, eNorm_neg, constant_energy] using htri

/-- Convert an energy estimate to real arithmetic after proving finiteness. -/
private theorem energy_toReal_le {A D : ℝ≥0∞} {c : ℝ} {h : ℝ≥0}
    (hd : D ≠ ∞) (ha : A ≤ 2 * D + 2 * (‖c‖ₑ ^ 2 * (h : ℝ≥0∞))) :
    A.toReal ≤ 2 * D.toReal + 2 * (c ^ 2 * (h : ℝ)) := by
  have he := ENNReal.toReal_mono (by finiteness) ha
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), sq_abs,
    ENNReal.coe_toReal] at he
  exact he

/-- Absorb the two variation terms using the small-step hypothesis. -/
private theorem variation_toReal_le {A B D : ℝ≥0∞} {a b : ℝ} {h : ℝ≥0}
    (hK : 0 ≤ K) (hsmall : 32 * K ^ 2 * (h : ℝ) ≤ 1) (ha : A ≠ ∞) (hb : B ≠ ∞)
    (hd : D = ENNReal.ofReal K ^ 2 * (2 * (A + B)) * (h : ℝ≥0∞))
    (hf : A ≤ 2 * D + 2 * (‖a‖ₑ ^ 2 * (h : ℝ≥0∞)))
    (hg : B ≤ 2 * D + 2 * (‖b‖ₑ ^ 2 * (h : ℝ≥0∞))) :
    D.toReal ≤ 16 * K ^ 2 * (h : ℝ) ^ 2 * (a ^ 2 + b ^ 2) := by
  have hfin : D ≠ ∞ := by rw [hd]; finiteness
  have he := congrArg ENNReal.toReal hd
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hK,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add ha hb, ENNReal.coe_toReal] at he
  have hpos : 0 ≤ A.toReal + B.toReal := by positivity
  have hbound : A.toReal + B.toReal ≤ 8 * (h : ℝ) * (a ^ 2 + b ^ 2) := by
    linarith [energy_toReal_le hfin hf, energy_toReal_le hfin hg,
      mul_le_mul_of_nonneg_right hsmall hpos]
  rw [he]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg K))
    h.coe_nonneg) ?_
  exact le_of_eq (by ring)

/-- Convert a squared moment to the same form as the Itô isometry. -/
private theorem integral_sq_eq_toReal {U : Ω → ℝ} (hU : MemLp U 2 P) :
    (∫ ω, U ω ^ 2 ∂P) = (∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P).toReal := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => sq_nonneg (U ω))
    hU.integrable_sq.aestronglyMeasurable]
  simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- Combine the deterministic and stochastic integrals of the variations.
Only the drift can contribute to the mean. -/
private theorem combine_defects [IsProbabilityMeasure P] {R U V : Ω → ℝ}
    (hr : R =ᵐ[P] fun ω => U ω + V ω) (hu : MemLp U 2 P) (hv : MemLp V 2 P)
    (hz : (∫ ω, V ω ∂P) = 0)
    {D : ℝ≥0∞} {h : ℝ≥0} {W : ℝ} (hh : h ≤ 1)
    (hd : D ≠ ∞) (hcost : D.toReal ≤ 16 * K ^ 2 * (h : ℝ) ^ 2 * W)
    (h₁ : (∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P) ≤ (h : ℝ≥0∞) * D)
    (h₂ : (∫⁻ ω, ‖V ω‖ₑ ^ 2 ∂P) ≤ D) :
    Integrable R P ∧ Integrable (fun ω => R ω ^ 2) P ∧
      (∫ ω, R ω ∂P) ^ 2 ≤ 16 * K ^ 2 * (h : ℝ) ^ 3 * W ∧
      (∫ ω, R ω ^ 2 ∂P) ≤ 64 * K ^ 2 * (h : ℝ) ^ 2 * W := by
  have hR : MemLp R 2 P := (hu.add hv).ae_eq hr.symm
  refine ⟨hR.integrable one_le_two, hR.integrable_sq, ?_, ?_⟩
  · rw [integral_congr_ae hr, integral_add (hu.integrable one_le_two)
      (hv.integrable one_le_two), hz, add_zero]
    have hvar := variance_nonneg U P
    rw [variance_eq_sub hu] at hvar
    refine le_trans (show (∫ ω, U ω ∂P) ^ 2 ≤ ∫ ω, U ω ^ 2 ∂P from sub_nonneg.mp hvar) ?_
    rw [integral_sq_eq_toReal hu]
    refine (ENNReal.toReal_mono (by finiteness) h₁).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
    exact (mul_le_mul_of_nonneg_left hcost h.coe_nonneg).trans_eq (by ring)
  · have h₁' : (∫⁻ ω, ‖U ω‖ₑ ^ 2 ∂P) ≤ D :=
      h₁.trans (mul_le_of_le_one_left zero_le (by exact_mod_cast hh))
    rw [integral_sq_eq_toReal hR]
    have hsum : (∫⁻ ω, ‖R ω‖ₑ ^ 2 ∂P) ≤ 2 * (D + D) := by
      refine le_trans ?_ (mul_le_mul_right (add_le_add h₁' h₂) 2)
      refine le_trans ?_ (lintegral_sq_add_le (V := V) hu)
      exact le_of_eq (lintegral_congr_ae (hr.mono fun _ hω => congrArg (fun z : ℝ => ‖z‖ₑ ^ 2) hω))
    refine (ENNReal.toReal_mono (by finiteness) hsum).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add hd hd]
    linarith

/-- Over a time interval of length at most one, the second moment of the
displacement is controlled by the two terminal energies. -/
private theorem displacement_le (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P)
    (hf : IsProgressive F (fun s ω => f (X s ω)))
    (hg : IsProgressive F (fun s ω => g (X s ω)))
    (hs : IsDriftDiffusionSolution P F B f g x X)
    {h : ℝ≥0} (hh : h ≤ 1) (t : ℝ≥0) (ht : t ≤ h) :
    (∫⁻ ω, ‖X t ω - x‖ₑ ^ 2 ∂P) ≤
      2 * (energy P (fun s ω => f (X s ω)) h + energy P (fun s ω => g (X s ω)) h) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  let U := fun ω => ∫ u in Set.Ioc (0 : ℝ) t, f (X u.toNNReal ω)
  let V := itoIntegral P F B (fun s ω => g (X s ω)) t
  have hd := time_energy_sub_le (IsProgressive.measurable_toNNReal hf) t (hs.drift_energy t) 0
  simp only [zero_mul, sub_zero, integrandDist] at hd
  have hu : MemLp U 2 P := hd.1
  have hi := lintegral_itoIntegral_sq_of_isProgressive hB hBF hInd hg t (hs.diffusion_energy t)
  calc
    _ = ∫⁻ ω, ‖U ω + V ω‖ₑ ^ 2 ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hs.equation t] with ω hω
      rw [hω, add_assoc, add_sub_cancel_left]
    _ ≤ _ := by
      refine (lintegral_sq_add_le (V := V) hu).trans (mul_le_mul_right (add_le_add ?_ ?_) _)
      · refine hd.2.trans ((mul_le_of_le_one_left zero_le ?_).trans
          (energy_mono P (fun s ω => f (X s ω)) ht))
        exact_mod_cast ht.trans hh
      · exact hi.le.trans (energy_mono P (fun s ω => g (X s ω)) ht)

/-- The squared bias is cubic and the mean-square defect is quadratic in the
step size for an Euler step from the same deterministic starting point. -/
theorem drift_diffusion_defect_moments (hB : IsPreBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance)
      (F s) P)
    (hK : 0 ≤ K) (hf : ∀ a b, |f a - f b| ≤ K * |a - b|)
    (hg : ∀ a b, |g a - g b| ≤ K * |a - b|) (hs : IsDriftDiffusionSolution P F B f g x X)
    (h : ℝ≥0) (hh : h ≤ 1) (hsmall : 32 * K ^ 2 * (h : ℝ) ≤ 1) :
    let R := fun ω => X h ω - (x + f x * (h : ℝ) + g x * (B h ω - B 0 ω))
    Integrable R P ∧ Integrable (fun ω => R ω ^ 2) P ∧
      (∫ ω, R ω ∂P) ^ 2 ≤ 16 * K ^ 2 * (h : ℝ) ^ 3 * (f x ^ 2 + g x ^ 2) ∧
      (∫ ω, R ω ^ 2 ∂P) ≤ 64 * K ^ 2 * (h : ℝ) ^ 2 * (f x ^ 2 + g x ^ 2) := by
  have := hB.isGaussianProcess.isProbabilityMeasure
  intro R
  let H := fun s ω => f (X s ω)
  let G := fun s ω => g (X s ω)
  have hH : IsProgressive F H := progressive_coeff hK hf hs.progressive
  have hG : IsProgressive F G := progressive_coeff hK hg hs.progressive
  -- A single budget controls the variation of both coefficients.
  let D := ENNReal.ofReal K ^ 2 * (2 * (energy P H h + energy P G h)) * (h : ℝ≥0∞)
  have hd : D ≠ ∞ := by
    have ha : energy P H h ≠ ∞ := hs.drift_energy h
    have hb : energy P G h ≠ ∞ := hs.diffusion_energy h
    unfold D
    finiteness
  have hmove := displacement_le hB hBF hInd hH hG hs hh
  have h₁ : integrandDist P H (fun _ _ => f x) h ≤ D := variation_le hK hf hs.progressive hmove
  have h₂ : integrandDist P G (fun _ _ => g x) h ≤ D := variation_le hK hg hs.progressive hmove
  have hcost : D.toReal ≤ 16 * K ^ 2 * (h : ℝ) ^ 2 * (f x ^ 2 + g x ^ 2) :=
    variation_toReal_le hK hsmall (hs.drift_energy h) (hs.diffusion_energy h) rfl
      (energy_le_variation hH h₁) (energy_le_variation hG h₂)
  -- Decompose the defect into the two integrals of these variations.
  let C := fun (_ : ℝ≥0) (_ : Ω) => g x
  let U := fun ω => (∫ u in Set.Ioc (0 : ℝ) h, H u.toNNReal ω) - f x * (h : ℝ)
  let V := fun ω => itoIntegral P F B G h ω - itoIntegral P F B C h ω
  have hc : IsProgressive F C := isProgressive_const F _
  have he (t : ℝ≥0) :
      (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖C u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞ := by
    unfold C
    rw [constant_energy]
    finiteness
  have hr : R =ᵐ[P] fun ω => U ω + V ω := by
    filter_upwards [hs.equation h, ito_constant hB hBF hInd (g x) h,
      hB.eval_zero_ae_eq_zero] with ω hsω hcω h₀
    unfold R U V H G C
    rw [hsω, hcω, h₀]
    ring
  obtain ⟨hu, hu'⟩ := time_energy_sub_le (IsProgressive.measurable_toNNReal hH)
    h (hs.drift_energy h) (f x)
  obtain ⟨hv, hv'⟩ := itoIntegral_isometry_sub_of_isPreBrownianReal
    hB hBF hInd hG hc h (hs.diffusion_energy h) (he h)
  have hz : (∫ ω, V ω ∂P) = 0 := by
    unfold V
    rw [integral_sub ((memLp_itoIntegral P F B G h).integrable one_le_two)
        ((memLp_itoIntegral P F B C h).integrable one_le_two),
      ito_centered hB hBF hInd hG hs.diffusion_energy, ito_centered hB hBF hInd hc he, sub_zero]
  exact combine_defects hr hu hv hz hh hd hcost
    (hu'.trans (mul_le_mul_right h₁ _)) (hv'.le.trans h₂)

end GimleLean.Probability
