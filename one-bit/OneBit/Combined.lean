import OneBit.Calibration
import OneBitLimits

/-! # Comparing achieved and necessary bounds

A trial lists both time schedules and all four trajectories, including the
two that would arise after an incorrect answer. Its decision function
receives only the noisy metabolite level. The general upper bounds allow
any such function. Here we connect the constructive policy to that class.
-/

namespace OneBit
open MissingBit OneBitLimits Set

variable {p : Plant} {x₀ : State} {α τ s T H θ δ : ℝ}

/-- The actual one-reading policy is a witness in the broader class.
The two schedules can differ at T itself because the state at T only
depends on their values strictly before T. -/
theorem Success.feasible (h : Success p x₀ α τ s T H θ δ) (h0 : Initial x₀)
    (ha : α ∈ Icc (1881 / 2000) (101 / 100)) (hτ : τ ∈ Icc 1 2)
    (ht : T ∈ horizon) (hh : 0 ≤ H) : Feasible p x₀ α τ T δ H := by
  obtain ⟨P, hv⟩ := trial_exists p h0 ha hτ ht (branch s T H) (branch_schedule s T H)
    (by intro t h'; simp [branch, rest, h'.2])
  refine ⟨P, fun r => decide (r < θ), ?_⟩
  intro b e he
  obtain ⟨i, x, ⟨hr, hx⟩, _, band, _⟩ := h b e he
  have eq := P.unique b i (z := x) (by rw [hv]; exact hx)
  unfold readLow at hr
  rw [eq ht, P.observation b i] at hr
  change Band (P.x b (decide (P.reading b + e < θ))) H 25
  rw [hr]
  intro t ht'
  rw [← eq (show t ∈ horizon from ⟨hh.trans ht'.1, ht'.2⟩)]
  exact band t ht'

/-- Exactly which thresholds work when a tie selects the rest branch?
The opposite convention is covered by `OneBitLimits.Trial.cutoff_iff`. -/
theorem strict_cutoff_iff (P : Trial p x₀ α τ T) (hh : H ≤ 4) (hδ : 0 ≤ δ) :
    P.Robust δ (fun r => decide (r < θ)) H 25 ↔ P.Assigned H 25 ∧
      P.reading true + δ < θ ∧ θ ≤ P.reading false - δ := by
  constructor
  · intro h
    have he : |-δ| ≤ δ := by rw [abs_neg, abs_of_nonneg hδ]
    have hf : |δ| ≤ δ := by rw [abs_of_nonneg hδ]
    have sep := P.separated hh (by norm_num) h
    unfold Trial.gap at sep
    have diff := P.different hh (by norm_num) h he hf
    have left : P.reading true + δ < θ := by
      by_contra! hle
      have hle' : θ ≤ P.reading false + -δ := by linarith
      exact diff (by simp [not_lt.mpr hle', not_lt.mpr hle])
    have right : θ ≤ P.reading false + -δ := by
      by_contra! hlt
      exact diff (by simp [left, hlt])
    refine ⟨?_, left, by linarith⟩
    intro b
    cases b
    · simpa only [decide_eq_false (not_lt.mpr right)] using h false (-δ) he
    · simpa only [decide_eq_true left] using h true δ hf
  · rintro ⟨h, left, right⟩ b e he
    cases b
    · have hle : θ ≤ P.reading false + e := by linarith [(abs_le.mp he).1]
      simpa only [decide_eq_false (not_lt.mpr hle)] using h false
    · have hlt : P.reading true + e < θ := by linarith [(abs_le.mp he).2]
      simpa only [decide_eq_true hlt] using h true

/-- For a fixed schedule pair, arbitrary binary decisions cannot beat
a midpoint comparison with suitable branch labels. Each history must
have a successful continuation and the two error intervals must be
strictly disjoint. Both conditions together suffice. -/
theorem decision_iff (P : Trial p x₀ α τ T) (hh : H ≤ 4) (hδ : 0 ≤ δ) :
    (∃ f, P.Robust δ f H 25) ↔
      (∀ b, ∃ i, Band (P.x b i) H 25) ∧ 2 * δ < P.gap := by
  constructor
  · rintro ⟨f, h⟩
    exact ⟨fun b => ⟨_, h b 0 (by simpa using hδ)⟩, P.separated hh (by norm_num) h⟩
  · rintro ⟨h, sep⟩
    choose i hi using h
    refine ⟨fun r => i (decide (r < P.midpoint)), ?_⟩
    intro b e he
    unfold Trial.gap at sep
    cases b
    · have hle : P.midpoint ≤ P.reading false + e := by
        unfold Trial.midpoint
        linarith [(abs_le.mp he).1]
      simpa only [decide_eq_false (not_lt.mpr hle)] using hi false
    · have hlt : P.reading true + e < P.midpoint := by
        unfold Trial.midpoint
        linarith [(abs_le.mp he).2]
      simpa only [decide_eq_true hlt] using hi true

/-- A common reading time and radius work throughout the parameter family. -/
theorem Settings.uniform {a b : ℝ} (w : Settings s a b H θ δ) (ht : T ∈ Icc a b) :
    Uniform T δ H := by
  intro p x₀ hi α ha τ hτ
  exact (w.guarantee ht p hi ha hτ).feasible hi ha hτ (w.times ht).2.1
    (by linarith [w.deadline.1])

/-- Calibration is chosen from the model and initial state before either history. -/
theorem uniform_calibrated :
    Uniform 3.43 0.336 4 ∧ Uniform 2.45 0.20 3 := by
  constructor
  · intro p x₀ hi α ha τ hτ
    obtain ⟨_, h⟩ := calibrated_later p hi
    exact (h α ha τ hτ).feasible hi ha hτ (by norm_num [horizon]) (by norm_num)
  · intro p x₀ hi α ha τ hτ
    obtain ⟨_, h⟩ := calibrated_three p hi
    exact (h α ha τ hτ).feasible hi ha hτ (by norm_num [horizon]) (by norm_num)

end OneBit
