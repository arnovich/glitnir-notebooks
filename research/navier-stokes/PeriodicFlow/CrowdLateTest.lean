import PeriodicFlow.CrowdLate

namespace PeriodicFlow
open Filter MeasureTheory Set

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {s T : ℝ}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T) (hs : 0 < s)
include cuts data ht fail hs

example (st : s < T) (reg : LogRegular Z s) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1/2 * Real.log (n:ℝ) + K <
      ∫ t in s..T, crowdCost Z (2^n) 0 (u n) t :=
  crowd_cost_late fan_absorb_rule crowd_reserve_rule cuts data ht fail hs st reg K

example (st : s < T) (reg : LogRegular Z s) {B : ℝ} (hb : 0 ≤ B) :
    Tendsto (fun n : ℕ => ∫ t in s..T, crowdCost Z (2^n) B (u n) t) atTop atTop :=
  crowd_excess_late fan_absorb_rule crowd_reserve_rule cuts data ht fail hs st reg hb

example (before : s < firstObstruction Z) :
    ∀ᶠ n : ℕ in atTop, 1/2 * Real.log (n:ℝ) + 10 <
      ∫ t in s..firstObstruction Z, crowdCost Z (2^n) 0 (u n) t :=
  crowd_first_cost fan_absorb_rule crowd_reserve_rule cuts data ht fail hs before 10

example (before : s < firstObstruction Z) :
    Tendsto (fun n : ℕ => ∫ t in s..firstObstruction Z,
      crowdCost Z (2^n) 100 (u n) t) atTop atTop :=
  crowd_first_excess fan_absorb_rule crowd_reserve_rule cuts data ht fail hs before (by norm_num)

#print axioms crowd_cost_late
#print axioms crowd_excess_late
#print axioms crowd_first_cost
#print axioms crowd_first_excess

end PeriodicFlow
