import PeriodicFlow.CrowdBarrier

noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set
open scoped Classical

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T B : ℝ}

example (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    {s : ℝ} (hs : 0 < s) (before : s < firstObstruction Z) (hb : 0 ≤ B)
    (H : ℝ) {K : ℝ} (hk : 0 ≤ K) :
    ∀ᶠ n : ℕ in atTop, CrowdBarrier Z u s B H K n :=
  crowd_first_barrier fan_absorb_rule crowd_pay_rule crowd_reserve_rule cuts data ht
    fail hs before hb H hk

example (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T) :
    ∃ z g : ℕ → ℝ → Spectrum, (∀ n : ℕ, LogCut (2^n) T Z (z n) (g n)) ∧
      ∀ s : ℝ, 0 < s → s < firstObstruction Z → ∀ B : ℝ, 0 ≤ B →
        ∀ H K : ℝ, 0 ≤ K → ∀ᶠ n : ℕ in atTop, CrowdBarrier Z z s B H K n :=
  crowd_first_data fan_absorb_rule crowd_pay_rule crowd_reserve_rule data ht fail

end PeriodicFlow
