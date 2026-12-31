import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A common fraction for two nearby retention odds

The cross-products include complete replacement and complete retention.
A common fraction can be reached by changing the two weights of each
mixture within a multiplicative interval of the prescribed width.
-/

namespace LipidPanel

/-- The two retention odds differ by at most a factor L in either direction. -/
def CloseOdds (L s r : ℝ) : Prop :=
  s * (1 - r) ≤ L * (r * (1 - s)) ∧ r * (1 - s) ≤ L * (s * (1 - r))

/-- The weights t and 1−t lie between u and K·u times the original weights.
The same interval contains the multiplier 1. -/
def Change (K s t u : ℝ) : Prop :=
  0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ∧ u * s ≤ t ∧ t ≤ K * u * s ∧
  u * (1 - s) ≤ 1 - t ∧ 1 - t ≤ K * u * (1 - s)

/-- When the retained weight decreases, its multiplier is the lower endpoint. -/
private theorem down {K s t : ℝ} (hk : 1 ≤ K) (ht : 0 ≤ t) (lt : t < s)
    (bound : s * (1 - t) ≤ K * (t * (1 - s))) : ∃ u, Change K s t u := by
  have sp := ht.trans_lt lt
  have tp : 0 < t := by
    rcases ht.eq_or_lt with z | pos
    · rw [← z] at bound
      linarith only [sp, bound]
    · exact pos
  have lower : s ≤ K * t := by
    linarith only [bound, mul_le_mul_of_nonneg_right hk (mul_nonneg sp.le ht)]
  have small := (div_le_one sp).2 lt.le
  have eq := div_mul_cancel₀ t sp.ne'
  refine ⟨t / s, div_pos tp sp, small, ?_, eq.le, ?_, ?_, ?_⟩
  · rw [← mul_div_assoc, one_le_div sp]
    exact lower
  · rw [mul_assoc, eq]
    exact le_mul_of_one_le_left ht hk
  · linarith only [small, eq]
  · rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ sp]
    linarith only [bound]

private theorem change_of_close {K s t : ℝ} (hk : 1 ≤ K)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : CloseOdds K s t) : ∃ u, Change K s t u := by
  rcases lt_trichotomy t s with lt | eq | gt
  · exact down hk ht lt h.1
  · subst t
    refine ⟨1, zero_lt_one, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using hk
    · simp
    · simpa using le_mul_of_one_le_left hs hk
    · simp
    · simpa using le_mul_of_one_le_left (sub_nonneg.mpr hs') hk
  · obtain ⟨u, pos, lo, hi, a, b, c, d⟩ :=
      down hk (sub_nonneg.mpr ht') (sub_lt_sub_left gt 1)
        (by linarith only [h.2])
    exact ⟨u, pos, lo, hi, by simpa using c, by simpa using d, a, b⟩

/-- Divide the larger odds by K. Both original pairs of weights can be
moved to this common pair with multiplier intervals of width factor K. -/
theorem CloseOdds.center {K s r : ℝ} (h : CloseOdds (K^2) s r) (hk : 1 ≤ K)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃ t u v, 0 ≤ t ∧ t ≤ 1 ∧ Change K s t u ∧ Change K r t v := by
  let q := max s r
  let d := q + K * (1 - q)
  have sq : s ≤ q := le_max_left _ _
  have rq : r ≤ q := le_max_right _ _
  have hq := hs.trans sq
  have hq' : q ≤ 1 := max_le hs' hr'
  have hd : 0 < d := by
    dsimp [d]
    linarith only [le_mul_of_one_le_left (sub_nonneg.mpr hq') hk]
  have ht := div_nonneg hq hd.le
  have ht' : q / d ≤ 1 := (div_le_one hd).2
    (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hk) (sub_nonneg.mpr hq')))
  have shift (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (aq : a ≤ q)
      (bound : q * (1 - a) ≤ K^2 * (a * (1 - q))) : ∃ u, Change K a (q / d) u := by
    apply change_of_close hk ha ha' ht ht'
    constructor
    · field_simp
      dsimp [d]
      linarith only [mul_le_mul_of_nonneg_left aq (zero_le_one.trans hk)]
    · field_simp
      dsimp [d]
      linarith only [bound]
  have self : q * (1 - q) ≤ K^2 * (q * (1 - q)) :=
    le_mul_of_one_le_left (mul_nonneg hq (sub_nonneg.mpr hq')) (one_le_pow₀ hk)
  obtain ⟨u, hu⟩ := shift s hs hs' sq (by
    rcases max_choice s r with e | e
    · change q = s at e
      rw [← e]
      exact self
    · change q = r at e
      rw [e]
      exact h.2)
  obtain ⟨v, hv⟩ := shift r hr hr' rq (by
    rcases max_choice s r with e | e
    · change q = s at e
      rw [e]
      exact h.1
    · change q = r at e
      rw [← e]
      exact self)
  exact ⟨q / d, u, v, ht, ht', hu, hv⟩

end LipidPanel
