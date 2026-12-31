import OneBit.Guarantee
import OneBit.Immediate

/-! # Exact timing and error margins

Each setting is verified by rational arithmetic. A single fixed
threshold works for the entire parameter family in each example.
-/

namespace OneBit
open MissingBit Set

/-- A late measurement with just a quarter unit left to switch production off. -/
theorem late : Settings 2.44 3.746 3.75 4 1.042 0.14 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [lowAt, highAt, loadedAt, lo, hi]

/-- Starting the pulse sooner leaves more room for measurement error. -/
theorem middle : Settings 2 3.6 3.62 4 1.13 0.18 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [lowAt, highAt, loadedAt, lo, hi]

theorem earlier : Settings 1 3.44 3.48 4 1.275 0.24 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [lowAt, highAt, loadedAt, lo, hi]

/-- With production from time zero, even a common threshold tolerates 0.27. -/
theorem full : Settings 0 3.39 3.425 4 1.34 0.27 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [lowAt, highAt, loadedAt, lo, hi]

/-- Separate guarantee for the earlier deadline at time 3. -/
theorem by_three : Settings 1.44 2.705 2.71 3 1.078 0.11 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [lowAt, highAt, loadedAt, lo, hi]

/-- Shifting the start and shortening the pause extends the latest time to 3.76. -/
theorem latest_four : Settings 2.47 3.756 3.76 4 1.037 0.14 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [lowAt, highAt, loadedAt, lo, hi]

/-- The same 1.53 units from production start to deadline work for tracking from time 3. -/
theorem latest_three : Settings 1.47 2.722 2.724 3 1.072 0.115 := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [lowAt, highAt, loadedAt, lo, hi]

theorem full_timing : Timing 0 3.42 3.42 4 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    norm_num [lowAt, highAt, lo, hi]

/-- A direct upper estimate at the fixed time improves the uniform error margin to 0.28. -/
theorem fixed_threshold (p : Plant) {x₀ : State} {α τ : ℝ} (h0 : Initial x₀)
    (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (hτ : τ ∈ Icc 1 2) :
    Success p x₀ α τ 0 3.42 4 1.332 0.28 := by
  apply full_timing.with_bound (by norm_num) h0 ha hτ (by norm_num [lowAt, lo, hi])
  intro x hx
  linarith [immediate_bound h0 ha hτ hx]

/-- Re-centering the threshold improves the error allowance at 3.42. -/
theorem centered (p : Plant) {x₀ : State} {α τ : ℝ} (h0 : Initial x₀)
    (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (hτ : τ ∈ Icc 1 2) :
    Success p x₀ α τ 0 3.42 4 1.337 0.285 := by
  apply full_timing.with_bound (by norm_num) h0 ha hτ (by norm_num [lowAt, lo, hi])
  intro x hx
  linarith [immediate_bound h0 ha hτ hx]

end OneBit
