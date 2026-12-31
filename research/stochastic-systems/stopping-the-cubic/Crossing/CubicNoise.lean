/- Copyright (c) 2026 Gimle Labs. Released under the MIT license. See LICENSE. -/

module

public import Crossing.CubicFactor
public import Crossing.CubicSplit
public import Crossing.ItoProduct
public import Crossing.SplitEuler

/-!
# An explicit cubic diffusion and its split approximation

Writing G = exp(B − 3t/2), the solution of dX = (−X − X³) dt + X dB
from one is G times a positive decreasing factor. The product identity
identifies both integrals. The split approximation uses the nonlinear
drift step and the exact linear flow driven by the same increment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace GimleLean.Probability

open Stepped

variable {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}

/-- The damped exponential divided by the square root of one plus twice
its accumulated square integral. -/
noncomputable def cubicNoise (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  dampedPath B t ω * cubicFactor (fun s => dampedPath B s ω) t

/-- The factor keeps the entire trajectory in the positive half-line. -/
theorem cubicNoise_pos (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < cubicNoise B t ω :=
  mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)) (cubicFactor_pos _ _)

private theorem cubicNoise_le (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    cubicNoise B t ω ≤ dampedPath B t ω :=
  mul_le_of_le_one_right (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (cubicFactor_le_one _ _)

/-- Cubing the damped exponential gives the undamped stochastic exponential
at volatility three. This provides a sixth-moment estimate for the solution. -/
private theorem damped_cube (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    dampedPath B t ω ^ 3 = geometricPath 3 B t ω := by
  unfold dampedPath dampedFactor geometricPath geometricFactor
  rw [← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  norm_num
  ring

variable {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}

/-- The process has continuous paths almost surely. -/
theorem cubicNoise_continuous (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, Continuous (fun t => cubicNoise B t ω) :=
  (damped_continuous hB).mono fun _ hw => hw.mul (cubicFactor_continuous hw)

/-- Existence from one with progressive paths and both finite energies.
Use a version of the driver whose paths are continuous everywhere. The
stochastic integral equation holds almost surely at each fixed time. -/
theorem cubic_noise_solution (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hInd : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance)
      (F s) P)
    (hc : ∀ ω, Continuous (fun t => B t ω)) :
    IsDriftDiffusionSolution P F B (fun y => -y - y ^ 3) id 1 (cubicNoise B) := by
  have hm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable hc (fun _ => hBF.measurable)
  have ha : Adapted F (dampedPath B) := by
    intro t
    have hu := hBF t
    unfold dampedPath dampedFactor geometricFactor
    fun_prop
  have hw (ω) : Continuous (fun t => dampedPath B t ω) := by
    have hu := hc ω
    unfold dampedPath dampedFactor geometricFactor
    fun_prop
  let Z := fun t ω => cubicFactor (fun s => dampedPath B s ω) t
  let A := fun t ω => -(dampedPath B t ω ^ 2 * Z t ω ^ 3)
  have hX : Adapted F (cubicNoise B) :=
    fun t => (ha t).mul (cubicFactor_adapted ha hw t)
  have hxc (ω) : Continuous (fun t => cubicNoise B t ω) :=
    (hw ω).mul (cubicFactor_continuous (hw ω))
  have hxm : Measurable (fun p : ℝ≥0 × Ω => cubicNoise B p.1 p.2) :=
    measurable_uncurry_of_continuous_of_measurable hxc (fun _ => hX.measurable)
  have he (t : ℝ≥0) :
      (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖cubicNoise B u.toNNReal ω‖ₑ ^ 2) ∂P) ≠ ∞ := by
    refine ne_top_of_le_ne_top (damped_energy hB.toIsPreBrownianReal hm t) ?_
    refine lintegral_mono fun ω => lintegral_mono fun u => pow_le_pow_left₀ zero_le ?_ 2
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_pos (cubicNoise_pos _ _ _)]
    exact ENNReal.ofReal_le_ofReal ((cubicNoise_le _ _ _).trans (le_abs_self _))
  have hp := (hX.stronglyAdapted.isStronglyProgressive_of_continuous hxc).isProgressive
  refine ⟨hp, ?_, he, ?_⟩
  · intro t
    have hg : Measurable fun p : ℝ≥0 × Ω => (3 : ℝ) * geometricPath 3 B p.1 p.2 := by
      unfold geometricPath geometricFactor
      fun_prop
    have hu : (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t,
        ‖cubicNoise B u.toNNReal ω ^ 3‖ₑ ^ 2) ∂P) ≠ ∞ := by
      refine ne_top_of_le_ne_top (geometric_energy hB.toIsPreBrownianReal 3 hg t) ?_
      refine lintegral_mono fun ω => lintegral_mono fun u => pow_le_pow_left₀ zero_le ?_ 2
      have hh := pow_le_pow_left₀ (cubicNoise_pos B u.toNNReal ω).le
        (cubicNoise_le B u.toNNReal ω) 3
      rw [damped_cube] at hh
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_pos (pow_pos (cubicNoise_pos _ _ _) _)]
      refine ENNReal.ofReal_le_ofReal (hh.trans (le_trans ?_ (le_abs_self _)))
      exact le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
    have hmp := IsProgressive.measurable_toNNReal hp
    have ht := integrandDist_le (P := P) (X := fun s ω => -cubicNoise B s ω)
      (Y := fun s ω => cubicNoise B s ω ^ 3) (Z := fun _ _ => 0)
      hmp.neg (hmp.pow_const 3) measurable_const t
    simp only [integrandDist, sub_zero, eNorm_neg] at ht
    have hx := he t
    exact ne_top_of_le_ne_top (by finiteness) ht
  · intro t
    have ha' (ω) : Continuous (fun s => A s ω) :=
      (((hw ω).pow 2).mul ((cubicFactor_continuous (hw ω)).pow 3)).neg
    have hu := damped_product_ito (A := A) (Z := Z) hB hBF hInd hX hxm
      (ae_of_all _ ha') (ae_of_all _ fun ω => cubicFactor_integral (hw ω))
      (ae_of_all _ fun _ _ => rfl) t (he t)
    have hid (s : ℝ≥0) (ω) : -cubicNoise B s ω + dampedPath B s ω * A s ω =
        -cubicNoise B s ω - cubicNoise B s ω ^ 3 := by
      unfold A Z cubicNoise
      ring
    simp only [hid] at hu
    exact hu

/-- The nonlinear split step applies the exact linear flow with a fresh
increment. Its reference trajectory converges uniformly on grid marks. -/
theorem cubic_noise_approx (hB : IsBrownianReal B P) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, let h := T / (n : ℝ≥0)
      ∀ k ≤ n, |cubicNoise B (k • h) ω -
        run (splitStep (fun x => x ^ 3) h) 1
          (fun i : ℕ => B ((i + 1) • h) ω - B (i • h) ω) k| ≤ δ := by
  filter_upwards [hB.eval_zero_ae_eq_zero, damped_continuous hB] with ω h₀ hc
  have hw₀ : dampedPath B 0 ω = 1 := by simp [dampedPath, dampedFactor, geometricFactor, h₀]
  have hu := cubic_split_approx hc hw₀ (cubicFactor_continuous hc)
    (fun s => by rw [abs_of_pos (cubicFactor_pos _ _)]; exact cubicFactor_le_one _ _)
    (cubicFactor_integral hc) T hδ
  filter_upwards [hu] with n hn
  intro h k hk
  let d (i : ℕ) := B ((i + 1) • h) ω - B (i • h) ω
  let a := fun i => dampedFactor h (d i)
  have he (i : ℕ) : dampedPath B ((i + 1) • h) ω = dampedPath B (i • h) ω * a i := by
    simp only [dampedPath, a, d, dampedFactor, geometricFactor, ← Real.exp_add, succ_nsmul,
      NNReal.coe_add]
    congr 1
    ring
  have ha (j : ℕ) : run (splitStep (fun x => x ^ 3) h) 1 d j = run (cubicSplit h) 1 a j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [run_succ, run_succ, ih]; rfl
  change |cubicNoise B (k • h) ω - run (splitStep (fun x => x ^ 3) h) 1 d k| ≤ δ
  rw [ha]
  exact hn a he k hk

end GimleLean.Probability
