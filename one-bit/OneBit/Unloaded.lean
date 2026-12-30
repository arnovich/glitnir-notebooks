import OneBit.Carry
import OneBit.Envelopes
import OneBit.Prefix
import OneBit.Recovery

/-! # Passing through the pause without demand

The pulse bounds hold at the reading because the two schedules have
agreed up to that time. During the pause, compare each weighted level
with its own exponential decay. Subtract the enzyme still present at H
to recover the upper bound on the metabolite itself.
-/

namespace OneBit
open MissingBit Set

/-- Switching off at T preserves both pulse bounds at T. -/
private theorem before_pause {p : Plant} {x₀ : State} {α τ s T H : ℝ} {x : ℝ → State}
    (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (hs : s ∈ horizon) (ht : T ∈ horizon) (hst : s ≤ T)
    (hx : Run p (load α τ false) (fixed (rest s T H)) x₀ x) :
    lower s T ≤ weight 0.14 (x T) ∧ weight 0.14575 (x T) ≤ upper s T := by
  have hd := demand_load ha τ false
  obtain ⟨z, hz, _⟩ := well_posed p hd (pulse_schedule s).policy h0
  have same := prefix_eq h0 hd (rest_schedule s T H) (pulse_schedule s) hx hz ht
    (fun t h => by rw [rest, ite_eq_left h.2])
  rw [same (right_mem_Icc.mpr ht.1)]
  exact ⟨pulse_lower h0 ha hz hs ht hst, pulse_upper h0 hd hz hs ht hst⟩

/-- Two endpoint inequalities suffice for regulation after production resumes. -/
theorem unloaded_band {p : Plant} {x₀ : State} {α τ s T H : ℝ} {x : ℝ → State}
    (h0 : Initial x₀) (ha : α ∈ Icc (1881 / 2000) (101 / 100))
    (hs : s ∈ horizon) (ht : T ∈ horizon) (hh : H ∈ horizon)
    (hgap : 1.2 ≤ T - s) (hrest : 0.24 ≤ H - T)
    (hlo : 0.96 ≤ lower s T * Real.exp (-(1.056 * (H - T))))
    (hup : upper s T * Real.exp (-(0.99 * (H - T))) -
      0.14575 * (1.765 * Real.exp (-(8.132 * (H - T)))) ≤ 1.2)
    (hx : Run p (load α τ false) (fixed (rest s T H)) x₀ x) : Band x H 25 := by
  have hd := demand_load ha τ false
  have hv := rest_schedule s T H
  have hTH : T ≤ H := by linarith
  obtain ⟨lo, up⟩ := before_pause h0 ha hs ht (by linarith) hx
  have off (t : ℝ) (h : t ∈ Ioo T H) : rest s T H t = 0 := by
    rw [rest, ite_eq_right h.1.not_gt, ite_eq_left h.2]
  have low := decay_lower (weight_balance hx 0.14) ht hh hTH
    (k := 1.056) (c := 0) (by norm_num) (by
      intro t h
      have rate := weight_floor h0 ha hv hx (between ht hh h)
      rw [off t h] at rate
      linarith)
  have high := decay_upper (weight_balance hx 0.14575) ht hh hTH
    (k := 0.99) (c := 0) (by norm_num) (by
      intro t h
      have rate := weight_ceiling h0 hd hv hx (between ht hh h)
      rw [off t h] at rate
      linarith)
  rw [zero_add, sub_zero, neg_mul] at low high
  have hlow := hlo.trans ((mul_le_mul_of_nonneg_right lo (Real.exp_nonneg _)).trans low)
  have hhigh := high.trans (mul_le_mul_of_nonneg_right up (Real.exp_nonneg _))
  have ready := enzyme_ready h0 hd hv hx hs ht hgap (by
    intro t h
    rw [rest, ite_eq_left h.2, pulse, ite_eq_right h.1.not_gt])
  have carry := enzyme_carry h0 hd hv hx ht hh hTH ready
  apply rest_band h0 ha hTH hh hx (enzyme_restart h0 ha ht hh hrest hx)
  · unfold weight at hhigh
    linarith only [hhigh, carry, hup]
  · unfold weight at hlow
    linarith only [hlow]

end OneBit
