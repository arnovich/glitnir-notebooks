import OneBit.Decision
import OneBit.Loaded
import OneBit.Reading
import OneBit.Unloaded
import OneBit.Window

/-! # From timing and measurement bounds to a robust single reading

A plan must clear two tests. The correct continuations must meet the
deadline. The sets of possible readings, enlarged by the measurement
error, must be distinguishable by the same threshold.
-/

namespace OneBit
open MissingBit Set
noncomputable section

/-- Rational upper bound on the metabolite at the reading when demand arrives.
The change of weight is made at the later of time 2 and the pulse start. -/
def loadedAt (s a b : ℝ) : ℝ :=
  let u := max 2 s
  (0.1664 * 14.4 / 1.848) * (1 - lo (1.848 * (b - u))) +
    (highAt s u u + 0.02065 * (if 2 ≤ s then 0.01 else 20 / 11)) *
      hi (1.848 * (a - u)) - 0.1664 * 1.765

variable {s a b T H θ δ : ℝ}

theorem loaded_valid (w : Window s a b H) (ht : T ∈ Icc a b) :
    readingBound s T ≤ loadedAt s a b := by
  let u : ℝ := max 2 s
  have hsu : s ≤ u := le_max_right _ _
  have hua : u ≤ a := max_le w.step (by linarith [w.build])
  have hu0 := w.start.trans hsu
  have hab := w.order
  have hb : b ≤ 4 := by linarith [w.deadline.2, w.wait]
  have low : lo (1.848 * (b - u)) ≤ Real.exp (-(1.848 * (T - u))) :=
    exp_floor (by linarith [ht.2]) (by constructor <;> linarith)
  have high : Real.exp (-(1.848 * (T - u))) ≤ hi (1.848 * (a - u)) :=
    exp_ceiling (by linarith [ht.1]) (by constructor <;> linarith)
  have seed := high_valid w.start hsu (T := u) (b := u) ⟨le_rfl, le_rfl⟩ (by linarith)
  let c : ℝ := 0.02065 * (if 2 ≤ s then 0.01 else 20 / 11)
  have hc : 0 ≤ c := by unfold c; split <;> norm_num
  have step := mul_le_mul (add_le_add_left seed c) high (Real.exp_nonneg _)
    (add_nonneg ((upper_pos s u hsu).trans seed) hc)
  change (0.1664 * 14.4 / 1.848) * (1 - Real.exp (-(1.848 * (T - u)))) +
      (upper s u + c) * Real.exp (-(1.848 * (T - u))) - 0.1664 * 1.765 ≤
    (0.1664 * 14.4 / 1.848) * (1 - lo (1.848 * (b - u))) +
      (highAt s u u + c) * hi (1.848 * (a - u)) - 0.1664 * 1.765
  linarith only [low, step]

variable {p : Plant} {x₀ : State} {α τ : ℝ}

theorem Timing.tracks (w : Timing s a b H) (ht : T ∈ Icc a b)
    (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (hτ : τ ∈ Icc 1 2) :
    ∀ (active : Bool) (x : ℝ → State),
      Run p (load α τ active) (fixed (branch s T H active)) x₀ x → Band x H 25 := by
  obtain ⟨hs, hT, hh, hg, hr⟩ := w.times ht
  have pause := w.after_pause ht
  intro active x hx
  cases active
  · exact unloaded_band h0 ha hs hT hh hg hr pause.1 pause.2 hx
  · exact loaded_band h0 ha hτ w.start w.deadline (by linarith [w.gap]) hx

/-- Strict separation is required on the loaded side since a tie selects rest. -/
theorem Timing.with_bound (w : Timing s a b H) (ht : T ∈ Icc a b)
    (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (hτ : τ ∈ Icc 1 2)
    (noStep : θ + δ ≤ lowAt s a b - 0.14 * (20 / 11))
    (step : ∀ x, Run p (load α τ true) (fixed (pulse s)) x₀ x → x T 3 + δ < θ) :
    Success p x₀ α τ s T H θ δ := by
  apply success_of_detect_track h0 (demand_load ha τ) (w.times ht).2.1 _
    (w.tracks ht h0 ha hτ)
  intro active x hx e he
  cases active
  · have hn := noStep.trans (unloaded_reading h0 ha w.toWindow ht hx)
    simp [readLow, show θ ≤ x T 3 + e by linarith [(abs_le.mp he).1]]
  · have hlt : x T 3 + e < θ := by linarith [step x hx, (abs_le.mp he).2]
    simp [readLow, hlt]

/-- Every condition here can be tested by rational arithmetic for rational settings. -/
structure Settings (s a b H θ δ : ℝ) : Prop extends Timing s a b H where
  error : 0 ≤ δ
  noStep : θ + δ ≤ lowAt s a b - 0.14 * (20 / 11)
  arrival : loadedAt s a b + δ < θ

/-- A uniform guarantee at every real observation time in the chosen window. -/
theorem Settings.guarantee (w : Settings s a b H θ δ) (ht : T ∈ Icc a b) (p : Plant)
    (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (hτ : τ ∈ Icc 1 2) :
    Success p x₀ α τ s T H θ δ := by
  obtain ⟨hs, hT, _, hg, _⟩ := w.times ht
  apply w.toTiming.with_bound ht h0 ha hτ w.noStep
  intro x hx
  have hit := reading_bound h0 ha hτ hs hT (w.step.trans ht.1) hg hx
  linarith [loaded_valid w.toWindow ht, w.arrival]

end
end OneBit
