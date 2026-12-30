import OneBit.Examples
import OneBit.Separation

/-! # Calibration from one predicted value

If the plant parameters and starting state are given, predict the
no-demand metabolite level at time T. Place the threshold δ below
that value. The same threshold works for all step times and amplitudes.
This uses an exact model prediction and one actual binary reading.
-/

namespace OneBit
open MissingBit Set

variable {p : Plant} {x₀ : State} {α τ T H δ : ℝ} {x : ℝ → State}

private theorem full_lower (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (hx : Run p (load α τ false) (fixed (pulse 0)) x₀ x) (htime : T ∈ Icc 2 4) :
    ∀ t ∈ Icc (2 : ℝ) T, 0.14 * 14.4 / 1.056 +
      (0.737 - 0.14 * 14.4 / 1.056) * Real.exp (-1.056 * t) -
        0.14 * (20 / 11) ≤ x t 3 := by
  intro t ht
  have ht' : t ∈ horizon := ⟨by linarith [ht.1], by linarith [ht.2, htime.2]⟩
  have h := pulse_lower h0 ha hx start_mem ht' ht'.1
  have e := enzyme_cap h0 (demand_load ha τ false) (pulse_schedule 0) hx t ht'
  simp only [lower, sub_zero, weight] at h
  rw [neg_mul]
  linarith

/-- At the largest positive error the loaded reading is still below the
threshold. At the largest negative error the unloaded reading may tie. -/
theorem calibrated_at (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (hτ : τ ∈ Icc 1 2) (hx : Run p (load α τ false) (fixed (pulse 0)) x₀ x)
    (w : Timing 0 T T H) (_hδ : 0 ≤ δ) (sep : 2 * δ < gapMin T) :
    Success p x₀ α τ 0 T H (x T 3 - δ) δ := by
  have time : T ∈ Icc 2 4 := ⟨w.step, by linarith [w.wait, w.deadline.2]⟩
  have ht : T ∈ horizon := ⟨by linarith [time.1], by linarith [time.2]⟩
  apply success_of_detect_track h0 (demand_load ha τ) ht _
    (w.tracks ⟨le_rfl, le_rfl⟩ h0 ha hτ)
  intro active y hy e he
  cases active
  · have eq := hx.unique hy (demand_load ha τ false) (pulse_schedule 0).policy h0 ht
    have le : x T 3 - δ ≤ y T 3 + e := by
      rw [eq]
      linarith [(abs_le.mp he).1]
    simp [readLow, le]
  · have gap := calibrated_gap h0 ha hτ hx hy time (full_lower h0 ha hx time)
    have lt : y T 3 + e < x T 3 - δ := by linarith [(abs_le.mp he).2]
    simp [readLow, lt]

/-- The calibration can be fixed before the amplitude, possible arrival,
measurement error or actual load is specified. -/
theorem calibrated (p : Plant) (h0 : Initial x₀) (w : Timing 0 T T H)
    (hδ : 0 ≤ δ) (sep : 2 * δ < gapMin T) :
    ∃ θ : ℝ, ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100), ∀ τ ∈ Icc (1 : ℝ) 2,
      Success p x₀ α τ 0 T H θ δ := by
  have hd : Demand (fun _ => 0) :=
    ⟨measurable_const.aestronglyMeasurable, fun _ _ => by norm_num⟩
  obtain ⟨x, hx, _⟩ := well_posed p hd (pulse_schedule 0).policy h0
  refine ⟨x T 3 - δ, fun α ha τ hτ => calibrated_at h0 ha hτ ?_ w hδ sep⟩
  have zero : load α τ false = fun _ => 0 := by funext t; simp [load]
  rw [zero]
  exact hx

theorem fast_timing : Timing 0 2.45 2.45 3 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [lowAt, highAt, lo, hi]

theorem calibrated_four (p : Plant) (h0 : Initial x₀) :
    ∃ θ : ℝ, ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100), ∀ τ ∈ Icc (1 : ℝ) 2,
      Success p x₀ α τ 0 3.42 4 θ (1 / 3) :=
  calibrated p h0 full_timing (by norm_num) (by norm_num [gapMin, gapTransient, gapEquilibrium, lo, hi])

theorem calibrated_three (p : Plant) (h0 : Initial x₀) :
    ∃ θ : ℝ, ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100), ∀ τ ∈ Icc (1 : ℝ) 2,
      Success p x₀ α τ 0 2.45 3 θ 0.20 :=
  calibrated p h0 fast_timing (by norm_num) (by norm_num [gapMin, gapTransient, gapEquilibrium, lo, hi])

theorem later_timing : Timing 0 3.43 3.43 4 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [lowAt, highAt, lo, hi]

/-- Another choice gives a slightly larger guaranteed error allowance. -/
theorem calibrated_later (p : Plant) {x₀ : State} (h0 : Initial x₀) :
    ∃ θ : ℝ, ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100), ∀ τ ∈ Icc (1 : ℝ) 2,
      Success p x₀ α τ 0 3.43 4 θ 0.336 := by
  exact calibrated p h0 later_timing (by norm_num) (by norm_num [gapMin, gapTransient, gapEquilibrium, lo, hi])

end OneBit
