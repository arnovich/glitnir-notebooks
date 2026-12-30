import PeriodicFlow.CrowdCriterion

noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set
open scoped Classical

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T B : ℝ}

example (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T) (hb : 0 ≤ B) :
    LogRegular Z T ↔ ∃ C : ℝ, ∃ᶠ n : ℕ in atTop,
      (∫ t in (0:ℝ)..T, crowdSurplus (2^n) B (u n) t) ≤ C :=
  crowd_work_iff crowd_pay_rule crowd_reserve_rule cuts data ht hb

example (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    {s : ℝ} (hs : 0 < s) (st : s < T) (reg : LogRegular Z s) (hb : 0 ≤ B) :
    Tendsto (fun n : ℕ => ∫ t in s..T, crowdSurplus (2^n) B (u n) t) atTop atTop :=
  crowd_work_late crowd_pay_rule crowd_reserve_rule cuts data ht fail hs st reg hb

end PeriodicFlow
