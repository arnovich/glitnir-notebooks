module

public import Bridge.Existence
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Contracting

/-! A direct fixed point argument for bounded time-dependent inputs.
Use continuous paths multiplied by exp(−2Kt), where K is a common
Lipschitz bound. The integral operator then contracts by at least
one half on the whole interval. -/
@[expose] public section
noncomputable section
namespace Bridge.Input
open MeasureTheory Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Equation (F : ℝ → E → E) (x₀ : E) (T : ℝ) (z : ℝ → E) : Prop where
  continuous : ContinuousOn z (Icc 0 T)
  integrable : IntervalIntegrable (fun s => F s (z s)) volume 0 T
  integral : ∀ t ∈ Icc 0 T, z t = x₀ + ∫ s in (0 : ℝ)..t, F s (z s)

structure Uniform (F : ℝ → E → E) (T K : ℝ) : Prop where
  horizon : 0 ≤ T
  positive : 0 < K
  bound : ∀ s ∈ Icc 0 T, ∀ x y, dist (F s x) (F s y) ≤ K * dist x y
  integrable : ∀ z, ContinuousOn z (Icc 0 T) →
    IntervalIntegrable (fun s => F s (z s)) volume 0 T

variable {T K : ℝ} {F : ℝ → E → E} {z : ℝ → E} {x₀ : E}

theorem Equation.start (h : Equation F x₀ T z) (hT : 0 ≤ T) : z 0 = x₀ := by
  simpa using h.integral 0 (left_mem_Icc.mpr hT)

def stretch (hT : 0 ≤ T) (K : ℝ) (φ : C(Icc (0 : ℝ) T, E)) (s : ℝ) :=
  Real.exp (2*K*s) • φ (projIcc 0 T hT s)

theorem stretch_continuous (hT : 0 ≤ T) (K : ℝ) (φ : C(Icc (0 : ℝ) T, E)) :
    Continuous (stretch hT K φ) :=
  (by fun_prop : Continuous (fun s : ℝ => Real.exp (2*K*s))).smul
    (φ.continuous.comp continuous_projIcc)

theorem Uniform.primitive (h : Uniform F T K) (φ : C(Icc (0 : ℝ) T, E)) :
    ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, F s (stretch h.horizon K φ s)) (Icc 0 T) := by
  have he := h.integrable _ (stretch_continuous h.horizon K φ).continuousOn
  simpa only [uIcc_of_le h.horizon] using
    intervalIntegral.continuousOn_primitive_interval' he left_mem_uIcc

def iteratePath (h : Uniform F T K) (x₀ : E)
    (φ : C(Icc (0 : ℝ) T, E)) : C(Icc (0 : ℝ) T, E) :=
  ⟨fun t => Real.exp (-(2*K*t)) •
    (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), F s (stretch h.horizon K φ s)),
   (by fun_prop : Continuous (fun t : Icc (0 : ℝ) T => Real.exp (-(2*K*t)))).smul
    (continuous_const.add (h.primitive φ).domRestrict)⟩

theorem exp_integral (K c t : ℝ) :
    (∫ s in (0 : ℝ)..t, K * (Real.exp (2*K*s) * c)) =
    c/2 * (Real.exp (2*K*t) - 1) := by
  have d (s : ℝ) (_ : s ∈ uIcc (0 : ℝ) t) :
      HasDerivAt (fun u => c/2 * Real.exp (2*K*u)) (K * (Real.exp (2*K*s)*c)) s := by
    apply ((((hasDerivAt_id' s).const_mul (2*K)).exp).const_mul (c/2)).congr_deriv
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((by fun_prop : Continuous (fun s : ℝ => K * (Real.exp (2*K*s) * c))).intervalIntegrable _ _)]
  rw [mul_zero,Real.exp_zero]
  ring

end Bridge.Input
