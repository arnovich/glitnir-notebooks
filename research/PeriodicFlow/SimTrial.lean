import PeriodicFlow.LogObstruction

/-! Piecewise smooth trial paths in velocity coordinates for the exact
spherical Fourier–Galerkin system. Each step uses its own local clock. -/
noncomputable section
namespace PeriodicFlow
open Set

def simForce (N : ℝ) (a : Spectrum) : Spectrum :=
  fun k => if frequency k ≤ N then velocity frequency (flux refDirection a) k else 0

def simGuard (N h U D x e : ℝ) : Prop :=
  0 ≤ e ∧ x + h * (D + N * (U * e + e^2 / 2)) < e

structure SimTrial (N h : ℝ) (a f : ℝ → Spectrum) (L U D : ℝ) : Prop where
  cont : ∀ k, ContinuousOn (fun s => a s k) (Icc 0 h)
  force : ∀ k, ContinuousOn (fun s => f s k) (Icc 0 h)
  off : ∀ s ∈ Icc (0:ℝ) h, ∀ k, N < frequency k → a s k = 0
  unused : ∀ s ∈ Icc (0:ℝ) h, ∀ k, N < frequency k → f s k = 0
  deriv : ∀ k, ∀ s ∈ Ioo (0:ℝ) h, HasDerivAt (fun t => a t k)
    (f s k - frequency k ^ 2 • a s k) s
  bounds : ∀ s ∈ Icc (0:ℝ) h, L ≤ mass (a s) ∧ mass (a s) ≤ U
  defect : ∀ s ∈ Icc (0:ℝ) h, mass (simForce N (a s) - f s) ≤ D

end PeriodicFlow
