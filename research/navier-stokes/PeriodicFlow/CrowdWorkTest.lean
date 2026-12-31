import PeriodicFlow.CrowdWork

noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set
open scoped Classical

variable {Z : Spectrum} {u f : ℕ → ℝ → Spectrum} {T B : ℝ}

example {n : ℕ} {z g : ℝ → Spectrum}
    (cut : LogCut (2^n) T Z z g) (data : PhysicalData Z) {t : ℝ} (mt : t ∈ Icc (0:ℝ) T)
    {A : Fan} (sparse : CrowdSparse (2^n) B A) :
    let V := velocity frequency (z t)
    crowdResidual (2^n) B z t ≤
      max 0 (fanAbs (2^n) (fun k q => crowdActive Z V k q ∧ ¬ A k q) V -
        99/100 * residenceViscosity (2^n) z t) :=
  crowd_tail fan_absorb_rule cut data mt sparse

example (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (hb : 0 ≤ B) :
    Tendsto (fun n : ℕ => ∫ t in (0:ℝ)..T, crowdSurplus (2^n) B (u n) t) atTop atTop :=
  crowd_surplus_diverges crowd_reserve_rule cuts data ht fail hb

example (cuts : ∀ i : ℕ, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (hb : 0 ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∃ t ∈ Icc (0:ℝ) T, ∀ A : Fan, CrowdSparse (2^n) B A →
      let V := velocity frequency (u n t)
      99/100 * residenceViscosity (2^n) (u n) t <
        fanAbs (2^n) (fun k q => crowdActive Z V k q ∧ ¬ A k q) V :=
  crowd_tail_witness fan_absorb_rule crowd_reserve_rule cuts data ht fail hb

end PeriodicFlow
