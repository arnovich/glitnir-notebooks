import SilentMove.Cut

/-! # Exact first moments of the switched command -/

noncomputable section
namespace CircleGate
open Real MeasureTheory Metric Set

theorem steady (j : ℕ) (hj : 0 < j) : coef (fun _ => 1) j = 0 := by
  have he := average (f := fun z => z^j) (differentiableOn_id.pow j)
  simp_rw [power_re,zero_pow hj.ne',Complex.zero_re,mul_zero] at he
  simpa [coef] using he

theorem base_shift {j : ℕ} (hj : j ≤ 1) (m : ℕ) :
    coef (wave point (m+1)) j = if j = 1 ∧ m = 0 then π else 0 := by
  have hh : regular (fun _ => 1) := differentiableOn_const _
  unfold wave
  simpa [wind] using shifted (show 0 < 1 by decide) hj hh m

theorem zeroth {n : ℕ} (hn : 0 < n) {h : ℂ → ℂ} (hh : regular h)
    (hu : ∀ t, ‖wind n h (point t)‖ = 1) (c : ℝ) :
    coef (cut (fun t => wind n h (point t)) c) 0 = coef (cut point c) 0 := by
  rw [← one_mul (coef (cut point c) 0)]
  refine cut_transfer (along (regular_wind hh n)) hu point_cont point_norm ?_ c
  rintro (_|m)
  · simp [coef,wave]
  rw [one_mul,base_shift (by decide)]
  unfold wave
  rw [shifted hn (Nat.zero_le n) hh]
  simp [hn.ne]

theorem positive {j n : ℕ} (hj : 0 < j) (hjn : j ≤ n) {h : ℂ → ℂ} (hh : regular h)
    (hu : ∀ t, ‖wind n h (point t)‖ = 1) (c : ℝ) :
    coef (cut (fun t => wind n h (point t)) c) j =
      (if j = n then (h 0).re else 0) * coef (cut point c) 1 := by
  refine cut_transfer (along (regular_wind hh n)) hu point_cont point_norm ?_ c
  rintro (_|m)
  · have e (v : ℝ → ℂ) : wave v 0 = fun _ => 1 := by ext; simp [wave]
    rw [e,e,steady j hj, steady 1 (by decide),mul_zero]
  rw [base_shift (by decide)]
  unfold wave
  rw [shifted (hj.trans_le hjn) hjn hh]
  split_ifs <;> first | ring1 | tauto

end CircleGate
