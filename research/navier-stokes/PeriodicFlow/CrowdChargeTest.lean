import PeriodicFlow.CrowdCharge

noncomputable section
namespace PeriodicFlow
open Filter MeasureTheory Set

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T t δ B G : ℝ}

example (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (hd : 0 < δ)
    {A : Fan} (cover : CrowdCovers δ (2^n) u t A) :
    δ * crowdRatio δ (2^n) u t ≤ 4 * crowdLoad (2^n) A (velocity frequency (u t)) :=
  crowd_charge crowd_reserve_rule cut data ht hd cover

example (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (hd : 0 < δ)
    {A : Fan} (cover : CrowdCovers δ (2^n) u t A) (hb : 0 ≤ B) (hg : 0 ≤ G)
    (load : crowdLoad (2^n) A (velocity frequency (u t)) ≤
      δ^2 * B * crowdLog (2^n) u t + G) :
    δ * crowdSecond δ (2^n) u t ≤ δ^2 * crowdFactor B * viscRate (2^n) u t + 4*G :=
  crowd_log_charge crowd_reserve_rule cut data ht hd cover hb hg load

example (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) :
    CrowdCovers 1 (2^n) u t (crowdPositive (velocity frequency (u t))) :=
  crowd_all_positive cut data ht

example (cut : LogCut (2^n) T Z u f)
    (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T) (hd : 0 < δ)
    {A : Fan} (ord : ∀ k q, A k q → frequency q ≤ frequency k)
    {R : ℝ} (cover : residenceTransfer (2^n) u t ≤ fanAbs (2^n) A (velocity frequency (u t)) +
      (1 - 3*δ/4) * residenceViscosity (2^n) u t + R) (hb : 0 ≤ B) (hg : 0 ≤ G)
    (load : crowdLoad (2^n) A (velocity frequency (u t)) ≤
      δ^2 * B * crowdLog (2^n) u t + G) :
    δ * crowdSecond δ (2^n) u t ≤ δ^2 * crowdFactor B * viscRate (2^n) u t + 4*G +
      2 * δ * R / crowdStock δ (2^n) u t / (1 + Real.log (crowdStock δ (2^n) u t)) :=
  crowd_log_residual crowd_reserve_rule cut data ht hd ord cover hb hg load

end PeriodicFlow
