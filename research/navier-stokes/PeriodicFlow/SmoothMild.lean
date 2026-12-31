import PeriodicFlow.Duhamel
import PeriodicFlow.Smooth

/-! The mild equation gains one power of frequency from an input with a
summable envelope. Iteration propagates the initial polynomial moments. -/
namespace PeriodicFlow
open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem weighted_damped (r c : ℝ) (x : E) (h : ℝ → E) (s : ℝ) :
    damped r (c • x) (fun t => c • h t) s = c • damped r x h s := by
  rw [damped, damped, smul_add, ← intervalIntegral.integral_smul]
  congr 1
  · exact smul_comm _ _ _
  · apply intervalIntegral.integral_congr
    intro t _
    exact smul_comm _ _ _

/-- All moments are propagated on the very same interval, including time zero.
A flux bound at order j controls the solution at order j + 1. -/
theorem smooth_of_mild {G : Type*} [AddCommGroup G] [DecidableEq G] [CompleteSpace E]
    (n : G → E) (r : G → ℝ) (u₀ : G → E) (T : ℝ) (a : ℝ → G → E)
    (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k) (hadd : ∀ k p, r k ≤ r p + r (k - p))
    (hu : Rapid r u₀) (ha : Regular T a)
    (fix : ∀ k, ∀ s ∈ Icc (0 : ℝ) T,
      a s k = damped (r k) (u₀ k) (fun t => flux n (a t) k) s) :
    SmoothPath r T a := by
  intro j
  induction j with
  | zero => simpa only [pow_zero, one_smul] using ha
  | succ j ih =>
    have hflux := ha.moment_accel j ih n hn hr hadd
    obtain ⟨f, hf0, hf, upper⟩ := hflux.dom
    refine ⟨fun k => continuousOn_const.smul (ha.cont k),
      fun k => r k ^ (j + 1) * ‖u₀ k‖ + f k,
      fun k => add_nonneg (mul_nonneg (pow_nonneg (hr k) _) (norm_nonneg _)) (hf0 k),
      (hu (j + 1)).add hf, ?_⟩
    intro s hs k
    have result := damped_weighted ((r k ^ j) • u₀ k) (hr k) hs
      (hflux.cont k) (fun t ht => upper t ht k)
    rw [fix k s hs, norm_smul, Real.norm_of_nonneg (pow_nonneg (hr k) _)]
    rw [weighted_damped] at result
    simpa only [norm_smul, Real.norm_of_nonneg (pow_nonneg (hr k) _), pow_succ',
      mul_assoc] using result

end PeriodicFlow
