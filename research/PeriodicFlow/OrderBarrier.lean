import PeriodicFlow.OrderPrefix
import PeriodicFlow.ExponentialBounds

/-! A rational test for a uniform obstruction to the two-term estimate.
At the cutoff s use upper decay u for the unpaid residual, lower decay v
for the remaining cost, and a lower bound l for the true mixed mass L. -/
noncomputable section
namespace PeriodicFlow
set_option maxRecDepth 8192

def OrderGuard (m l s u v : ℝ) : Prop :=
  0 < s ∧ s ≤ 256 ∧ 1 ≤ u * (1+s/256)^256 ∧
  0 ≤ v ∧ v ≤ (1-s/256)^256 ∧
  1 < l/9 * (1-(1+3*s)*u^3) * (1+(m^2/4*v^2)/256)^256

variable {m n l L s u v : ℝ}

private theorem decay_pair (hs : 0 < s) (cap : s ≤ 256)
    (hu : 1 ≤ u * (1+s/256)^256) (hv : v ≤ (1-s/256)^256) :
    v ≤ Real.exp (-s) ∧ Real.exp (-s) ≤ u := by
  have above := support_exp_lower (c := s) 256 (by decide) (by positivity)
  have below := support_exp_lower (c := -s) 256 (by decide) (by norm_num; linarith only [cap])
  norm_num only [Nat.cast_ofNat] at above below
  rw [neg_div, ← sub_eq_add_neg] at below
  refine ⟨hv.trans below, ?_⟩
  have pos : 0 ≤ u := nonneg_of_mul_nonneg_left (zero_le_one.trans hu) (by positivity)
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact hu.trans (mul_le_mul_of_nonneg_left above pos)

theorem order_gap (hm : 0 ≤ m) (hn : 0 ≤ n) (hl : 0 ≤ l) (floor : l ≤ L)
    (test : OrderGuard m l s u v) :
    1 < (drivenR L 0 - drivenR L s) * Real.exp (drivenK m n s) := by
  obtain ⟨hs, cap, hu, hv, bound, miss⟩ := test
  obtain ⟨low, high⟩ := decay_pair hs cap hu bound
  have pos : 0 < l/9 * (1-(1+3*s)*u^3) :=
    pos_of_mul_pos_left (zero_lt_one.trans miss) (by positivity)
  have before : l/9 * (1-(1+3*s)*u^3) ≤ drivenR L 0 - drivenR L s := by
    have piece := pos_of_mul_pos_right pos (by positivity)
    have hL := hl.trans floor
    calc
      _ ≤ L/9 * (1-(1+3*s)*Real.exp (-s)^3) := by
        apply mul_le_mul (by gcongr) _ piece.le (by positivity)
        gcongr
      _ = _ := by simp [drivenR, tailLoss]; ring
  have after : m^2/4*v^2 ≤ drivenK m n s := by
    refine le_trans (b := m^2/4*Real.exp (-s)^2) (by gcongr) ?_
    unfold drivenK tailCost
    repeat first | apply le_add_of_le_of_nonneg _ (by positivity) | exact le_rfl
  exact (guard_miss pos.le (by positivity) miss).trans_le
    (mul_le_mul before (Real.exp_le_exp.mpr after) (Real.exp_pos _).le (pos.le.trans before))

theorem driven_miss (hm : 0 ≤ m) (hn : 0 ≤ n) (hl : 0 ≤ l) (floor : l ≤ L)
    (test : OrderGuard m l s u v) : DrivenMiss m n L :=
  ⟨_, order_gap hm hn hl floor test, fun _ _ path =>
    path.lower hm hn (hl.trans floor) test.1.le⟩

end PeriodicFlow
