import PeriodicFlow.Convolution
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Spatial frequencies and normalized Fourier directions on the three-torus. -/

noncomputable section
namespace PeriodicFlow

open scoped InnerProductSpace

abbrev RefGrid := Fin 3 → ℤ
abbrev RefSpace := EuclideanSpace ℂ (Fin 3)

def refVector (k : RefGrid) : RefSpace := WithLp.toLp 2 (fun i => (k i : ℂ))

def refDirection (k : RefGrid) : RefSpace := ‖refVector k‖⁻¹ • refVector k

theorem ref_direction_unit (k : RefGrid) (hk : k ≠ 0) : ‖refDirection k‖ = 1 := by
  have hn : refVector k ≠ 0 := by
    intro he
    apply hk
    funext j
    have := congrArg (fun z : RefSpace => z j) he
    simpa [refVector] using this
  rw [refDirection, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

theorem ref_add (k r : RefGrid) : refVector (k + r) = refVector k + refVector r := by
  ext j
  simp [refVector]

theorem ref_conj (k : RefGrid) (j : Fin 3) :
    (starRingEnd ℂ) (refDirection k j) = refDirection k j := by
  simp [refDirection, refVector, Complex.real_smul]

end PeriodicFlow
