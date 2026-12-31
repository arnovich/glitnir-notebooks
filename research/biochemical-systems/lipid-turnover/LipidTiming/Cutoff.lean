import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import LipidTiming.LimitsData
import LipidTiming.Positive

/-! # The observed contrast

Two features at two times determine the threshold. Changing the
normalizations of any class or row cancels in this expression.
Necessity uses additional rows in LimitsData. -/

namespace LipidTiming.Palm
noncomputable section

def ratio (t : ℕ) (i : Fin 10) : ℝ := (palmA t).pe i / (palmA t).pg i

theorem ratio_pos {t : ℕ} (ht : t ≤ 5) (i : Fin 10) : 0 < ratio t i :=
  div_pos (palmA_pos t ht i).1 (palmA_pos t ht i).2

def contrast : ℝ := ratio 1 3 * ratio 5 1 / (ratio 1 1 * ratio 5 3)

def cutoff : ℝ := Real.sqrt (Real.sqrt contrast)

theorem power : cutoff ^ 4 = contrast := by
  have pos : 0 < contrast := div_pos
    (mul_pos (ratio_pos (by decide : 1 ≤ 5) 3) (ratio_pos le_rfl 1))
    (mul_pos (ratio_pos (by decide : 1 ≤ 5) 1) (ratio_pos le_rfl 3))
  rw [show 4 = 2 * 2 from rfl, pow_mul, cutoff, Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt pos.le]

theorem bounds : 1.372158 < cutoff ∧ cutoff < 1.372159 := by
  have h := power
  norm_num [contrast, ratio, palmA, palmAInts, Integers.read] at h
  have pos : 0 ≤ cutoff := Real.sqrt_nonneg _
  constructor
  · by_contra! h'
    have m := pow_le_pow_left₀ pos h' 4
    rw [h] at m
    norm_num at m
  · by_contra! h'
    have m := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.372159) h' 4
    rw [h] at m
    norm_num at m

theorem cutoff_pos : 0 < cutoff := lt_trans (by norm_num) bounds.1

theorem necessary {k D : ℝ} (hk : 0 < k) (hK : k ≤ factor 0.03) (hd : 0 ≤ D)
    (fit : Bounded 5 k D palmA) : cutoff < k*D := by
  have h := Limits.palm_bound hk hK hd fit
  by_contra! m
  have a := pow_le_pow_left₀ (mul_nonneg hk.le hd) m 4
  rw [power] at a
  norm_num [contrast, ratio, palmA, palmAInts, Integers.read] at a h
  linarith only [a,h]

end
end LipidTiming.Palm
