import PeriodicFlow.CrowdObstruction

noncomputable section
namespace PeriodicFlow
open Filter Set MeasureTheory

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T δ B : ℝ}
variable (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (hd : 0 < δ)
include cuts data ht hd

example (hb : 0 ≤ B) (K : ℝ)
    (often : ∃ᶠ n in atTop, ∃ G : ℝ → ℝ, IntervalIntegrable G volume 0 T ∧
      (∀ t ∈ Icc (0:ℝ) T, ∃ A : Fan, CrowdCovers δ (2^n) (u n) t A ∧
        crowdExcess (2^n) B A (velocity frequency (u n t)) ≤ G t) ∧
      (∫ t in (0:ℝ)..T, G t) ≤ K) : LogRegular Z T :=
  crowd_regular crowd_reserve_rule cuts data ht hd hb K often

include fail

example (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℝ → ℝ, IntervalIntegrable G volume 0 T →
      (∀ t ∈ Icc (0:ℝ) T, ∃ A : Fan, CrowdCovers δ (2^n) (u n) t A ∧
        crowdLoad (2^n) A (velocity frequency (u n t)) ≤ G t) →
      δ/2 * Real.log (n:ℝ) + K < ∫ t in (0:ℝ)..T, G t :=
  crowd_obstruction crowd_reserve_rule cuts data ht fail hd K

example (hb : 0 ≤ B) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℝ → ℝ, IntervalIntegrable G volume 0 T →
      (∀ t ∈ Icc (0:ℝ) T, ∃ A : Fan, CrowdCovers δ (2^n) (u n) t A ∧
        crowdExcess (2^n) B A (velocity frequency (u n t)) ≤ G t) →
      K < ∫ t in (0:ℝ)..T, G t :=
  crowd_excess_obstruction crowd_reserve_rule cuts data ht fail hd hb K

end PeriodicFlow
