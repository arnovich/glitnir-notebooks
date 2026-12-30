import PeriodicFlow.Evolution
import PeriodicFlow.Smooth

/-! All spatial Fourier moments on an interval and the exact projected dynamics. -/
namespace PeriodicFlow
open Set
variable {G E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : G → ℝ} {S T : ℝ} {u : ℝ → G → E}

theorem SmoothPath.velocities (hu : SmoothPath r T u) :
    SmoothPath r T (fun s => velocity r (u s)) := by
  intro j
  simpa only [velocity, pow_succ, mul_smul] using hu (j + 1)

theorem SmoothPath.restrict (hu : SmoothPath r T u) (hst : S ≤ T) :
    SmoothPath r S u := by
  intro j
  obtain ⟨hc, f, hf, hs, hb⟩ := hu j
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) hst
  exact ⟨fun k => (hc k).mono sub, f, hf, hs, fun s ht => hb s (sub ht)⟩

variable [AddCommGroup G] [DecidableEq G] {n : G → E}

structure Segment (n : G → E) (r : G → ℝ) (T : ℝ) (u : ℝ → G → E) : Prop where
  smooth : SmoothPath r T u
  eqn : ∀ k, ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt (fun t => u t k)
    (flux n (velocity r (u s)) k - (r k ^ 2) • u s k) s

theorem Segment.restrict (hu : Segment n r T u) (hst : S ≤ T) : Segment n r S u :=
  ⟨hu.smooth.restrict hst, fun k s hs => hu.eqn k s ⟨hs.1, hs.2.trans_le hst⟩⟩

theorem Segment.evolution [CompleteSpace E] (hu : Segment n r T u)
    (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k)
    (hadd : ∀ k p, r k ≤ r p + r (k-p)) : Evolution n r T u :=
  ⟨hu.smooth.base, hu.smooth.velocities.base, hu.smooth 2, hu.eqn, hu.smooth.velocities 2,
    (hu.smooth.velocities.accel n hn hr hadd).velocities.base⟩

end PeriodicFlow
