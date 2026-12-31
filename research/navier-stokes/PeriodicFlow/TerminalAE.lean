import PeriodicFlow.TerminalAEBase
import PeriodicFlow.WideGap

/-! Almost-everywhere convergence and the precise exceptional-time question.
The exceptional null set is allowed to depend on the initial datum. It
does not depend on the exact cutoff paths or the choice of frequency gaps. -/
namespace PeriodicFlow
open Filter MeasureTheory

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}

private theorem terminal_limit_iff {R D : ℕ → ℝ}
    (expansion : Tendsto (fun n => R n - D n) atTop (nhds 1)) :
    Tendsto R atTop (nhds 1) ↔ Tendsto D atTop (nhds 0) := by
  constructor
  · intro one
    simpa using one.sub expansion
  · intro zero
    simpa using expansion.add zero

section Endpoint
variable (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

/-- At each failed horizon, including the first one if it exists, the
outstanding condition for an exact limit of one is a vanishing terminal
enstrophy contribution. -/
theorem transfer_fraction_one_iff :
    Tendsto (transferFraction u T) atTop (nhds 1) ↔
    Tendsto (fun n => viscRate (2^n) (u n) T / (2 * farDrain (2^n) (u n) T))
      atTop (nhds 0) :=
  terminal_limit_iff (transfer_fraction_expansion cuts data ht fail)

/-- A sufficient terminal bound at an individual failed horizon. -/
theorem transfer_fraction_one_of_quadratic
    (cap : ∃ C : ℝ, ∀ᶠ n in atTop, viscRate (2^n) (u n) T ≤ C * (n:ℝ)^2) :
    Tendsto (transferFraction u T) atTop (nhds 1) :=
  (transfer_fraction_one_iff cuts data ht fail).mpr
    (terminal_ratio_of_quadratic cuts data ht fail cap)

/-- The same terminal obstruction controls all admissible gap sequences. -/
theorem wide_gap_one_iff {h : ℕ → ℝ} {C : ℝ}
    (gap : ∀ᶠ n in atTop, 1 ≤ h n ∧ h n ^ 3 ≤ C * (n:ℝ)^2) :
    Tendsto (fun n => farWork (2^n) (u n) (h n) T / farDrain (2^n) (u n) T)
      atTop (nhds 1) ↔ Tendsto
      (fun n => viscRate (2^n) (u n) T / (2 * farDrain (2^n) (u n) T)) atTop (nhds 0) :=
  terminal_limit_iff (wide_gap_expansion cuts data ht fail gap)
end Endpoint

/-- For almost every positive horizon, the original signed ratio converges
to zero under smooth continuation and to one under its failure. -/
theorem transfer_fraction_ae (data : PhysicalData Z) :
    ∀ᵐ T : ℝ ∂volume, 0 < T →
      ∀ u f : ℕ → ℝ → Spectrum, (∀ n, LogCut (2^n) T Z (u n) (f n)) →
      (LogRegular Z T → Tendsto (transferFraction u T) atTop (nhds 0)) ∧
      (¬ LogRegular Z T → Tendsto (transferFraction u T) atTop (nhds 1)) := by
  filter_upwards [terminal_ratio_ae data] with t good
  intro ht u f cuts
  exact ⟨transfer_fraction_regular cuts data ht, fun fail =>
    (transfer_fraction_one_iff cuts data ht fail).mpr (good ht fail u f cuts)⟩

/-- The same dichotomy holds simultaneously for all diverging gap sequences
whose cube is eventually bounded by a constant times n². -/
theorem wide_gap_ae (data : PhysicalData Z) :
    ∀ᵐ T : ℝ ∂volume, 0 < T →
      ∀ u f : ℕ → ℝ → Spectrum, (∀ n, LogCut (2^n) T Z (u n) (f n)) →
      ∀ h : ℕ → ℝ, Tendsto h atTop atTop → ∀ C : ℝ,
        (∀ᶠ n in atTop, 1 ≤ h n ∧ h n ^ 3 ≤ C * (n:ℝ)^2) →
        (LogRegular Z T → Tendsto
          (fun n => farWork (2^n) (u n) (h n) T / farDrain (2^n) (u n) T) atTop (nhds 0)) ∧
        (¬ LogRegular Z T → Tendsto
          (fun n => farWork (2^n) (u n) (h n) T / farDrain (2^n) (u n) T) atTop (nhds 1)) := by
  filter_upwards [terminal_ratio_ae data] with t good
  intro ht u f cuts h hi C gap
  exact ⟨fun reg => wide_gap_regular cuts data ht reg hi, fun fail =>
    (wide_gap_one_iff cuts data ht fail gap).mpr (good ht fail u f cuts)⟩

end PeriodicFlow
