import OneBit.Decay
import OneBit.Plan

/-! # Enzyme buildup and carryover

A common loss bound controls two intervals. Sustained production raises
enzyme to a guaranteed level by the reading. Even if production then
stops, some of the enzyme remains at the end of the pause.
-/

namespace OneBit
open MissingBit Set

variable {p : Plant} {x₀ : State} {x : ℝ → State} {d v : ℝ → ℝ}

/-- The sum of decay and growth is at most 8.08 + 0.052. -/
private theorem rate_floor (hi : Initial x₀) (hd : Demand d) (hv : Schedule v)
    (hx : Run p d (fixed v) x₀ x) {t : ℝ} (ht : t ∈ horizon) :
    v t - 8.132 * x t 2 ≤ rhs p d (fixed v) t (x t) 2 := by
  have hg := (growth_bounds p (hx.bounds hd hv.policy hi t ht)).2
  change _ ≤ v t - (p.decay + growth p (x t)) * x t 2
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (by linarith [p.hdecay.2]) (hx.enzyme t ht)) _

/-- After 1.2 time units at the ceiling, even a zero starting level suffices. -/
theorem enzyme_ready {p : Plant} {x₀ : State} {x : ℝ → State} {d v : ℝ → ℝ} {s T : ℝ}
    (hi : Initial x₀) (hd : Demand d) (hv : Schedule v) (hx : Run p d (fixed v) x₀ x)
    (hs : s ∈ horizon) (ht : T ∈ horizon) (hgap : 1.2 ≤ T - s)
    (high : ∀ t ∈ Ioo s T, v t = 72 / 5) : 1.765 ≤ x T 2 := by
  -- A comparison level of 1.77 leaves a little room below the production ceiling.
  have lower := decay_lower (hx.toIntegralSolution.coord 2) hs ht (by linarith)
    (k := 8.132) (c := 1.77) (by norm_num) (by
      intro t h
      have ht' : t ∈ horizon := ⟨hs.1.trans h.1.le, h.2.le.trans ht.2⟩
      apply le_trans _ (rate_floor hi hd hv hx ht')
      rw [high t h]
      linarith)
  have tail : Real.exp (-8.132 * (T - s)) ≤ 1 / 400 := by
    apply (Real.exp_le_exp.mpr (show -8.132 * (T - s) ≤ -9 by linarith)).trans
    apply (exp_bound 9 5 (by norm_num) (by norm_num)).trans
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith [mul_nonneg (hx.enzyme s hs) (Real.exp_nonneg (-8.132 * (T - s)))]

/-- The carryover estimate uses only nonnegative production after T. -/
theorem enzyme_carry {p : Plant} {x₀ : State} {x : ℝ → State} {d v : ℝ → ℝ} {T H : ℝ}
    (hi : Initial x₀) (hd : Demand d) (hv : Schedule v) (hx : Run p d (fixed v) x₀ x)
    (ht : T ∈ horizon) (hh : H ∈ horizon) (hle : T ≤ H) (hbase : 1.765 ≤ x T 2) :
    1.765 * Real.exp (-(8.132 * (H - T))) ≤ x H 2 := by
  have lower := decay_lower (hx.toIntegralSolution.coord 2) ht hh hle
    (k := 8.132) (c := 0) (by norm_num) (by
      intro t h
      have ht' : t ∈ horizon := ⟨ht.1.trans h.1.le, h.2.le.trans hh.2⟩
      apply le_trans _ (rate_floor hi hd hv hx ht')
      linarith [(hv.2 t ht').1])
  rw [zero_add, sub_zero, neg_mul] at lower
  exact (mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg _)).trans lower

end OneBit
