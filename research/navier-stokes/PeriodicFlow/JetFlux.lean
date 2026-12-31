import PeriodicFlow.Jet
import PeriodicFlow.JetFluxDeriv

/-! The Fourier pressure projection and quadratic transport preserve
all finite time jets with rapidly decreasing spatial modes. -/
namespace PeriodicFlow

/-- At each derivative, polarization reduces the two mixed convolutions
to three diagonal ones at the preceding order. -/
theorem TimeJet.flux {T : ℝ} {a : ℝ → Spectrum} {n : ℕ} (ha : TimeJet T n a) :
    TimeJet T n (fun t => flux refDirection (a t)) := by
  induction n generalizing a with
  | zero =>
    exact ha.base.accel refDirection ref_direction_unit frequency_nonneg ref_length_add
  | succ n ih =>
    have prev := ha.pred
    obtain ⟨smooth, b, diff, hb⟩ := ha
    refine ⟨smooth.accel refDirection ref_direction_unit frequency_nonneg ref_length_add,
      (fun t => PeriodicFlow.flux refDirection (a t + b t) -
        PeriodicFlow.flux refDirection (a t) - PeriodicFlow.flux refDirection (b t)),
      flux_derivative smooth.base hb.base.base diff, ?_⟩
    exact ((ih (prev.add hb)).sub (ih prev)).sub (ih hb)

end PeriodicFlow
