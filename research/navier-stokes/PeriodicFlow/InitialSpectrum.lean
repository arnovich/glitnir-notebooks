import PeriodicFlow.LocalSpectrum
import PeriodicFlow.Reality
import PeriodicFlow.Solenoidal

/-! Normalized coefficients and the reality and divergence constraints. -/

noncomputable section
namespace PeriodicFlow
open scoped ComplexConjugate

abbrev Spectrum := RefGrid → RefSpace

def inverseWeight (w : Spectrum) := fun k => (frequency k)⁻¹ • w k

/-- w is an unnormalized velocity perturbation with arbitrary Fourier support. -/
structure Perturbation (budget : ℝ) (w : Spectrum) : Prop where
  rapid : Rapid frequency w
  real : RealCoeffs w
  div : Solenoidal w
  mean : w 0 = 0
  small : mass (inverseWeight w) ≤ budget

structure PhysicalData (z : Spectrum) : Prop where
  rapid : Rapid frequency z
  real : RealCoeffs z
  div : Solenoidal z
  mean : z 0 = 0

theorem inverse_data {x : ℝ} {w : Spectrum} (hw : Perturbation x w) :
    PhysicalData (inverseWeight w) := by
  constructor
  · intro j
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg
      (pow_nonneg (frequency_nonneg k) j) (norm_nonneg _)) _ (hw.rapid j)
    intro k
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (frequency_nonneg k) j)
    by_cases hk : k = 0
    · simp [inverseWeight, hk, hw.mean]
    rw [inverseWeight, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (frequency_nonneg _))]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (lattice_gap k hk))
  · intro k j
    have opp : refVector (-k) = -refVector k := by ext; simp [refVector]
    simp [inverseWeight, frequency, opp, Complex.real_smul, hw.real k j]
  · intro k
    rw [inverseWeight, ← Complex.coe_smul, inner_smul_right, hw.div k, mul_zero]
  · simp [inverseWeight, hw.mean]

theorem PhysicalData.add {u v : Spectrum} (hu : PhysicalData u) (hv : PhysicalData v) :
    PhysicalData (u + v) := by
  constructor
  · intro j
    apply Summable.of_nonneg_of_le (fun k => mul_nonneg
      (pow_nonneg (frequency_nonneg k) j) (norm_nonneg _)) _ ((hu.rapid j).add (hv.rapid j))
    intro k
    rw [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg (frequency_nonneg k) j)
  · intro k j
    simp [hu.real k j, hv.real k j]
  · intro k
    rw [Pi.add_apply, inner_add_right, hu.div k, hv.div k, add_zero]
  · simp [hu.mean, hv.mean]

structure ClassFlow (A w : Spectrum) (u : ℝ → Spectrum) : Prop where
  global : GlobalFlow refDirection frequency (A + inverseWeight w) u
  initial : velocity frequency (u 0) = A + w
  physical : ∀ t : ℝ, 0 ≤ t → PhysicalData (velocity frequency (u t))

end PeriodicFlow
