import PeriodicFlow.CrowdGrowth

noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T δ : ℝ}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T) (hd : 0 < δ)
include cuts data ht fail hd

example (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * Real.log (n:ℝ) + K < ∫ t in (0:ℝ)..T, crowdRatio δ (2^n) (u n) t :=
  crowd_first_growth cuts data ht fail hd K

example :
    ∀ᶠ n : ℕ in atTop, Real.log (1 + 2 * Real.log (n:ℝ)) - Real.log (1 + Real.log (crowdInit Z)) <
      ∫ t in (0:ℝ)..T, crowdSecond δ (2^n) (u n) t :=
  crowd_second_growth cuts data ht fail hd

example :
    Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..T, crowdSecond δ (2^n) (u n) t) atTop atTop :=
  crowd_second_diverges cuts data ht fail hd

example (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, B < ∫ t in (0:ℝ)..T, crowdSecond δ (2^n) (u n) t :=
  (crowd_second_diverges cuts data ht fail hd).eventually_gt_atTop B

#print axioms crowd_first_growth
#print axioms crowd_second_growth
#print axioms crowd_second_diverges

end PeriodicFlow
