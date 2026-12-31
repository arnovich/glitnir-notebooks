import OneBit.Calibration

/-! # Sharing a noise budget with threshold error

A fixed offset in the comparator threshold has the same effect as an
opposite offset in the measured value. Reserving part of the proved
measurement budget allows a nonzero threshold tolerance on both sides.
-/

namespace OneBit
open MissingBit Set

variable {p : Plant} {x₀ : State} {α τ s T H θ δ ε : ℝ}

/-- Reserve ε from the total budget δ + ε for threshold error. -/
theorem Success.reserve (h : Success p x₀ α τ s T H θ (δ + ε))
    {c : ℝ} (hc : |c - θ| ≤ ε) : Success p x₀ α τ s T H c δ := by
  intro b e he
  have err : |e - (c - θ)| ≤ δ + ε :=
    (abs_sub _ _).trans (add_le_add he hc)
  have same (r : Bool) (x : ℝ → State) :
      PolicyRun p x₀ (load α τ b) s T H θ (e - (c - θ)) r x ↔
      PolicyRun p x₀ (load α τ b) s T H c e r x := by
    have eq : x T 3 + (e - (c - θ)) < θ ↔ x T 3 + e < c := by
      constructor <;> intro ha <;> linarith
    simp only [PolicyRun, readLow, eq]
  obtain ⟨i, x, run, hit, band, uniq⟩ := h b _ err
  exact ⟨i, x, (same i x).mp run, hit, band, fun j y hy => uniq j y ((same j y).mpr hy)⟩

/-- A single nominal threshold, allowing an additional absolute error of
0.00025 in its setting, works for all step times and amplitudes. -/
theorem threshold_margin (p : Plant) (h0 : Initial x₀) (w : Timing 0 T T H)
    (hδ : 0 ≤ δ) (sep : 2 * (δ + 0.00025) < gapMin T) :
    ∃ θ : ℝ, ∀ c : ℝ, |c - θ| ≤ 0.00025 →
      ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100), ∀ τ ∈ Icc (1 : ℝ) 2,
        Success p x₀ α τ 0 T H c δ := by
  obtain ⟨θ, ok⟩ := calibrated p h0 w (by linarith : 0 ≤ δ + 0.00025) sep
  exact ⟨θ, fun _ hc α ha τ hτ => (ok α ha τ hτ).reserve hc⟩

theorem margin_four (p : Plant) (h0 : Initial x₀) :
    ∃ θ : ℝ, ∀ c : ℝ, |c - θ| ≤ 0.00025 →
      ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100), ∀ τ ∈ Icc (1 : ℝ) 2,
        Success p x₀ α τ 0 3.43 4 c 0.336 :=
  threshold_margin p h0 later_timing (by norm_num)
    (by norm_num [gapMin, gapTransient, gapEquilibrium, lo, hi])

theorem margin_three (p : Plant) (h0 : Initial x₀) :
    ∃ θ : ℝ, ∀ c : ℝ, |c - θ| ≤ 0.00025 →
      ∀ α ∈ Icc (1881 / 2000 : ℝ) (101 / 100), ∀ τ ∈ Icc (1 : ℝ) 2,
        Success p x₀ α τ 0 2.45 3 c 0.20 :=
  threshold_margin p h0 fast_timing (by norm_num)
    (by norm_num [gapMin, gapTransient, gapEquilibrium, lo, hi])

end OneBit
