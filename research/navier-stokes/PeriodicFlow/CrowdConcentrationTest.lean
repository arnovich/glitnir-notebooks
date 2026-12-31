import PeriodicFlow.CrowdConcentration

noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set
open scoped Classical

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T B : ℝ}

example (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T) (fail : ¬ LogRegular Z T)
    {s : ℝ} (hs : 0 < s) (st : s < T) (reg : LogRegular Z s) (hb : 0 ≤ B) (H : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ a b : ℝ, s < a ∧ a < b ∧ b < T ∧ ∀ t ∈ Icc a b, ∀ A : Fan, CrowdSparse (2^n) B A →
      let V := velocity frequency (u n t)
      99/100 * residenceViscosity (2^n) (u n) t <
        fanAbs (2^n) (fun k q => crowdDense (2^n) B H Z V k q ∧ ¬ A k q) V :=
  crowd_dense_late fan_absorb_rule crowd_pay_rule crowd_reserve_rule cuts data ht
    fail hs st reg hb H

end PeriodicFlow
