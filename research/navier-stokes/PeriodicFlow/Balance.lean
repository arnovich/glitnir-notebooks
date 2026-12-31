import PeriodicFlow.Flux
import PeriodicFlow.Mode
import PeriodicFlow.Regular
import PeriodicFlow.SumBalance

/-! Dissipation and forcing in the absolute sum of the Fourier modes. The
coefficient equation is required only on the interior of the time interval. -/

namespace PeriodicFlow

open Set

variable {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {T : ℝ}

/-- The weighted mass is continuous when the diffusive term is regular. -/
theorem continuous_drag (r : G → ℝ) (z : ℝ → G → E)
    (hd : Regular T (fun s k => (r k ^ 2) • z s k)) :
    ContinuousOn (fun s => drag r (z s)) (Icc 0 T) := by
  simpa only [drag, mass, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] using hd.total

/-- Each diffusive mode contributes a nonnegative summable term. -/
theorem summable_drag (r : G → ℝ) (z : ℝ → G → E)
    (hd : Regular T (fun s k => (r k ^ 2) • z s k)) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
    Summable fun k => r k ^ 2 * ‖z s k‖ := by
  simpa only [norm_smul, Real.norm_of_nonneg (sq_nonneg _)] using hd.series s hs

/-- Sum the modewise inequalities over the full spectrum on any closed prefix. -/
theorem spectral_balance [Countable G] (r : G → ℝ) (z h : ℝ → G → E)
    (hz : Regular T z) (hh : Regular T h) (hd : Regular T (fun s k => (r k ^ 2) • z s k))
    (deriv : ∀ k, ∀ s ∈ Ioo (0 : ℝ) T,
      HasDerivAt (fun t => z t k) (h s k - (r k ^ 2) • z s k) s)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    mass (z t) + (∫ s in (0 : ℝ)..t, drag r (z s)) ≤
      mass (z 0) + (∫ s in (0 : ℝ)..t, mass (h s)) := by
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
  have sub' := Ioo_subset_Ioo (le_refl (0 : ℝ)) ht.2
  refine sum_balance (fun s k => ‖z s k‖) (fun s k => r k ^ 2 * ‖z s k‖)
    (fun s k => ‖h s k‖) t ht.1
    (fun s hs => hz.series s (sub hs)) (fun s hs => summable_drag r z hd s (sub hs))
    (fun s hs => hh.series s (sub hs))
    (fun _ _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)) (fun _ _ _ => norm_nonneg _)
    (fun k => continuousOn_const.mul ((hz.cont k).mono sub).norm)
    (fun k => ((hh.cont k).mono sub).norm)
    ((continuous_drag r z hd).mono sub) (hh.total.mono sub) ?_
  intro k
  exact mode_balance (fun s => z s k) (fun s => h s k) (r k ^ 2) t
    (sq_nonneg _) ht.1 ((hz.cont k).mono sub) ((hh.cont k).mono sub)
    (fun s hs => deriv k s (sub' hs))

end PeriodicFlow
