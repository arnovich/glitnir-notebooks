import PeriodicFlow.CubicTest
import PeriodicFlow.OrderCubic

/-! The guard is stable under increasing the leading mass. The concrete
two-interval cubic certificate is among the tests the obstruction excludes. -/
namespace PeriodicFlow
set_option maxRecDepth 8192

variable {m n p l d e L s v x h u y : ℝ}

theorem CubicGuard.mono_m {m' : ℝ} (test : CubicGuard m L s v)
    (hm : 0 ≤ m) (hL : 0 ≤ L) (inc : m ≤ m') : CubicGuard m' L s v := by
  obtain ⟨hs, cap, hv, bound, edge, gap⟩ := test
  exact ⟨hs, cap, hv, bound, edge.trans (mul_le_mul_of_nonneg_right inc hv),
    gap.trans_le (by gcongr)⟩

private theorem cost_mono (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (cmp : v ≤ u) : tailCost m n p h v ≤ tailCost m n p h u := by
  unfold tailCost
  gcongr

private theorem loss_mono (hl : 0 ≤ l) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hh : 0 ≤ h) (hv : 0 ≤ v) (cmp : v ≤ u) : tailLoss l d e h v ≤ tailLoss l d e h u := by
  unfold tailLoss
  gcongr

theorem CubicMiss.reject (miss : CubicMiss m n p l d e)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : 0 ≤ p) (hl : 0 ≤ l) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hx : 0 ≤ x) : ¬ CubicPass m n p l d e x h u v y := by
  rintro ⟨hh, hcap, hu, top, hv, bot, cap, step, hy, _, ok⟩
  have lower : v ≤ Real.exp (-h) := by
    have low := support_exp_lower (c := -h) 256 (by decide) (by norm_num; linarith only [hcap])
    norm_num only [Nat.cast_ofNat] at low
    rw [neg_div, ← sub_eq_add_neg] at low
    exact bot.trans low
  have upper : Real.exp (-h) ≤ u := by
    have high := support_exp_lower (c := h) 256 (by decide) (by positivity)
    norm_num only [Nat.cast_ofNat] at high
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
    exact top.trans (mul_le_mul_of_nonneg_left high hu)
  have path : CubicPartition m n p l d e h y := by
    refine .step (.start hx) hh.le ?_ ?_ (cubic_advance cap step hy)
    · unfold cubicK
      rw [neg_zero, Real.exp_zero]
      exact sub_le_sub_left (cost_mono hm hn hp hh.le hv lower) _
    · unfold cubicR
      rw [neg_zero, Real.exp_zero]
      exact sub_le_sub_left (loss_mono hl hd he hh.le hv lower) _
  have cost := cost_mono hm hn hp hh.le (Real.exp_pos _).le upper
  have loss := loss_mono hl hd he hh.le (Real.exp_pos _).le upper
  have terminal := mul_le_mul (add_le_add_right loss y)
    (Real.exp_le_exp.mpr cost) (Real.exp_pos _).le (by unfold tailLoss; positivity)
  exact (by norm_num : ¬ (6:ℝ) < 1)
    (((miss.finite h y path).trans_le terminal).trans (guard_pass ok))

end PeriodicFlow
