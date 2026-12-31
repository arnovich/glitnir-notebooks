import PeriodicFlow.Balance
import PeriodicFlow.Compare
import PeriodicFlow.Evolution
import PeriodicFlow.Moment
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The integrated dissipation of the normalized modes controls the full
unweighted Fourier amplitude on every interval of spectral evolution. -/

namespace PeriodicFlow
open Set

variable {G E : Type*} [AddCommGroup G] [DecidableEq G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {n : G → E} {r : G → ℝ} {T : ℝ} {u : ℝ → G → E}

/-- Divide the cost of the missing wave number between the two input modes. -/
private theorem velocity_flux_bound (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k)
    (hadd : ∀ k p, r k ≤ r p + r (k - p)) (hu : Evolution n r T u)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
    mass (velocity r (flux n (velocity r (u s)))) ≤
      drag r (u s) * mass (velocity r (u s)) := by
  have eq (p : G) : r p * ‖velocity r (u s) p‖ = r p ^ 2 * ‖u s p‖ := by
    rw [velocity, norm_smul, Real.norm_of_nonneg (hr p), ← mul_assoc, sq]
  have hy : Summable fun p => r p * ‖velocity r (u s) p‖ := by
    simp_rw [eq]
    exact summable_drag r u hu.lap s hs
  have h := (moment_bound n _ r hn hr hadd (hu.vel.series s hs) hy).2
  simp_rw [eq] at h
  rw [mul_comm]
  simpa only [mass, drag, velocity, norm_smul, Real.norm_of_nonneg (hr _),
    flux_norm, bilinear] using h

/-- Gronwall with coefficient equal to the first moment of the velocity. -/
theorem amplitude_bound [Countable G] (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k)
    (hadd : ∀ k p, r k ≤ r p + r (k - p)) (hu : Evolution n r T u)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    mass (velocity r (u t)) ≤
      mass (velocity r (u 0)) * Real.exp (∫ s in (0 : ℝ)..t, drag r (u s)) := by
  let v := fun s => velocity r (u s)
  let h := fun s => velocity r (flux n (v s))
  have deriv (k : G) (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (fun x => v x k) (h s k - (r k ^ 2) • v s k) s := by
    have d := (hu.eqn k s hs).const_smul (r k)
    rw [smul_sub, smul_comm (r k) (r k ^ 2)] at d
    exact d
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have cd := continuous_drag r u hu.lap
  refine integral_comparison (mass_nonneg _) ht.1 (hu.vel.total.mono sub)
    (cd.mono sub) (fun _ _ => drag_nonneg _ _) ?_
  intro s hs
  have balance := spectral_balance r v h hu.vel hu.velFlux hu.velLap deriv s (sub hs)
  have cut := Icc_subset_Icc (le_refl (0 : ℝ)) (sub hs).2
  have nonneg : 0 ≤ ∫ x in (0 : ℝ)..s, drag r (v x) :=
    intervalIntegral.integral_nonneg hs.1 (fun _ _ => drag_nonneg _ _)
  refine ((le_add_of_nonneg_right nonneg).trans balance).trans (add_le_add_right ?_ _)
  exact intervalIntegral.integral_mono_on hs.1
    ((hu.velFlux.total.mono cut).intervalIntegrable_of_Icc hs.1)
    (((cd.mul hu.vel.total).mono cut).intervalIntegrable_of_Icc hs.1)
    (fun x hx => velocity_flux_bound hn hr hadd hu x (cut hx))

end PeriodicFlow
