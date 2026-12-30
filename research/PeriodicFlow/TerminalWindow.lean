import PeriodicFlow.TerminalAE
import PeriodicFlow.TerminalSpike

/-! What failure of the unit limit would cost at the first obstruction.
All estimates use the same path for the terminal reading and its history. -/
namespace PeriodicFlow
open Filter

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}

/-- A large terminal correction forces a lower bound at *every* scale b
between inverse accumulated palinstrophy and the square root of the horizon. -/
theorem spike_lower {n : ℕ} {z g : ℝ → Spectrum} (rule : CubicBarrier)
    (cut : LogCut (2^n) T Z z g) {ε : ℝ} (he : 0 < ε)
    (hp : 0 < farDrain (2^n) z T)
    (high : ε ≤ viscRate (2^n) z T / (2 * farDrain (2^n) z T))
    {b : ℝ} (hb : 0 < b) (fit : b^2 ≤ T) (wide : 1 ≤ b * farDrain (2^n) z T) :
    (2*ε / (1 + 2000*ε)) * b ≤ viscLoss (2^n) z T - viscLoss (2^n) z (T-b^2) := by
  let D := viscRate (2^n) z T
  have hd : 0 ≤ D := visc_rate_nonneg _ _ _
  have floor : 2*ε ≤ b*D := by
    rw [le_div_iff₀ (by positivity)] at high
    unfold D
    linarith only [mul_le_mul_of_nonneg_left wide he.le,
      mul_le_mul_of_nonneg_left high hb.le]
  have pos : 0 < 1 + 1000*b*D := by positivity
  refine le_trans ?_ ((div_le_iff₀' pos).mpr (terminal_cost rule cut hb fit))
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) pos]
  unfold D at *
  linarith only [mul_le_mul_of_nonneg_left floor hb.le]

variable (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

theorem first_transfer_iff :
    Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1) ↔
      Tendsto (fun n => viscRate (2^n) (u n) (firstObstruction Z) /
        (2 * farDrain (2^n) (u n) (firstObstruction Z))) atTop (nhds 0) := by
  obtain ⟨pos, last, spec⟩ := first_obstruction_spec cuts data ht fail
  exact transfer_fraction_one_iff (fun i => (cuts i).shorten last) data pos
    (fun reg => lt_irrefl _ ((spec _).mp reg))

/-- Failure of the unit limit would leave a positive terminal correction
on infinitely many cutoffs. The denominators there are strictly positive. -/
theorem first_spikes
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop,
      0 < farDrain (2^n) (u n) (firstObstruction Z) ∧
      ε ≤ viscRate (2^n) (u n) (firstObstruction Z) /
        (2 * farDrain (2^n) (u n) (firstObstruction Z)) := by
  obtain ⟨pos, last, spec⟩ := first_obstruction_spec cuts data ht fail
  have hp := far_drain_obstruction (fun i => (cuts i).shorten last) data pos
    (fun reg => lt_irrefl _ ((spec _).mp reg)) 0
  simp only [zero_mul] at hp
  rw [first_transfer_iff cuts data ht fail, Metric.tendsto_nhds] at bad
  obtain ⟨ε, h⟩ := not_forall.mp bad
  obtain ⟨he,h⟩ := not_imp.mp h
  refine ⟨ε, he, ((not_eventually.mp h).and_eventually hp).mono ?_⟩
  rintro n ⟨high, drain⟩
  have hn := visc_rate_nonneg ((2:ℝ)^n) (u n) (firstObstruction Z)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at high
  exact ⟨drain, le_of_not_gt high⟩

/-- The order of quantifiers is significant. The same infinite set of
cutoffs has to pay for every admissible window. -/
theorem first_transfer_cost (rule : CubicBarrier)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ n in atTop, ∀ b : ℝ, 0 < b → b^2 ≤ firstObstruction Z →
      1 ≤ b * farDrain (2^n) (u n) (firstObstruction Z) →
      c * b ≤ viscLoss (2^n) (u n) (firstObstruction Z) -
        viscLoss (2^n) (u n) (firstObstruction Z - b^2) := by
  have last := (first_obstruction_spec cuts data ht fail).2.1
  obtain ⟨ε,he,often⟩ := first_spikes cuts data ht fail bad
  refine ⟨2*ε / (1 + 2000*ε), by positivity, often.mono ?_⟩
  rintro n ⟨drain, high⟩ b hb fit wide
  exact spike_lower rule ((cuts n).shorten last) he drain high hb fit wide

/-- One sufficiently quiet window per cutoff suffices. It may be chosen
after observing that cutoff, even at the inverse-drain scale. -/
theorem first_transfer_of_loss (rule : CubicBarrier) {b : ℕ → ℝ}
    (fits : ∀ᶠ n in atTop, 0 < b n ∧ b n ^ 2 ≤ firstObstruction Z ∧
      1 ≤ b n * farDrain (2^n) (u n) (firstObstruction Z))
    (quiet : Tendsto (fun n => (viscLoss (2^n) (u n) (firstObstruction Z) -
      viscLoss (2^n) (u n) (firstObstruction Z - b n ^ 2)) / b n) atTop (nhds 0)) :
    Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1) := by
  by_contra bad
  obtain ⟨c, hc, often⟩ := first_transfer_cost cuts data ht fail rule bad
  obtain ⟨n, low, ⟨hb, fit, wide⟩, small⟩ :=
    (often.and_eventually (fits.and (quiet.eventually (gt_mem_nhds hc)))).exists
  exact (low (b n) hb fit wide).not_gt ((div_lt_iff₀ hb).mp small)

theorem first_window_fits :
    ∀ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      0 < P⁻¹ ∧ P⁻¹ ^ 2 ≤ firstObstruction Z ∧ 1 ≤ P⁻¹ * P := by
  obtain ⟨pos, last, spec⟩ := first_obstruction_spec cuts data ht fail
  let P := fun n : ℕ => farDrain (2^n) (u n) (firstObstruction Z)
  have grow : Tendsto P atTop atTop := by
    refine tendsto_atTop.mpr ?_
    intro k
    filter_upwards [far_drain_obstruction (fun i => (cuts i).shorten last) data pos
      (fun reg => lt_irrefl _ ((spec _).mp reg)) |k|, eventually_ge_atTop (1:ℕ)] with n hp hn
    have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    exact (le_abs_self k).trans ((le_mul_of_one_le_right (abs_nonneg k)
      (one_le_pow₀ one)).trans hp.le)
  have small : Tendsto (fun n => (P n)⁻¹ ^ 2) atTop (nhds 0) := by
    simpa using (tendsto_inv_atTop_zero.comp grow).pow 2
  filter_upwards [grow.eventually (eventually_gt_atTop 0),
    small.eventually (gt_mem_nhds pos)] with n hp hs
  exact ⟨inv_pos.mpr hp, hs.le, (inv_mul_cancel₀ hp.ne').ge⟩

/-- Canonical test with no auxiliary time sequence or positivity hypothesis.
The inverse-drain windows automatically fit for all large indices. -/
theorem first_transfer_of_last_window (rule : CubicBarrier)
    (quiet : Tendsto (fun n =>
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      P * (viscLoss (2^n) (u n) (firstObstruction Z) -
        viscLoss (2^n) (u n) (firstObstruction Z - P⁻¹ ^ 2))) atTop (nhds 0)) :
    Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1) := by
  refine first_transfer_of_loss cuts data ht fail rule (b := fun n => (farDrain (2^n) (u n) (firstObstruction Z))⁻¹) ?_ ?_
  · exact first_window_fits cuts data ht fail
  · simpa only [div_inv_eq_mul, mul_comm] using quiet

end PeriodicFlow
