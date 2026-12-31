import PeriodicFlow.FullCost

/-! A lower bound from just the output frequencies 0 and 1 in the transported band.
A short interval bounded away from zero suffices at all large amplitudes. -/
noncomputable section
namespace PeriodicFlow
open Real MeasureTheory Set

theorem full_defect_low {a t : ℝ} (ha : 0 ≤ a) (n : ℕ) (ht : 0 ≤ t) :
    a/4 * exp (-3*t) * fullAmp a n * ((1-exp (-t))/2)^n ≤ fullDefect a n t := by
  let f := fun k : ℤ => |lastAction a n k t| / Real.sqrt (1+(k:ℝ)^2)
  have sub : ({0,1} : Finset ℤ) ⊆ bandKeys (n+1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [bandKeys, Finset.mem_Icc]
    omega
  have two : f 0 + f 1 ≤ fullDefect a n t := by
    unfold fullDefect
    simpa only [Finset.sum_insert (by decide : (0:ℤ) ∉ ({1} : Finset ℤ)), Finset.sum_singleton]
      using Finset.sum_le_sum_of_subset_of_nonneg (f := f) sub
        (fun i _ _ => by unfold f; positivity)
  have term (k : ℤ) (hk : k = 0 ∨ k = 1) :
      |lastAction a n k t| / 2 ≤ f k := by
    unfold f
    apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    rw [Real.sqrt_le_iff]
    rcases hk with rfl | rfl <;> norm_num
  have both := (add_le_add (term 0 (.inl rfl)) (term 1 (.inr rfl))).trans two
  rw [last_abs ha n _ ht, last_abs ha n _ ht, walkStep,walkStep] at both
  norm_num only [zero_add, zero_sub, sub_self, Int.reduceAdd] at both
  have pair : pulse (fullAmp a n / 2^n) 2 n t ≤
      (walk a n 1 t + walk a n (-1) t) + (walk a n 2 t + walk a n 0 t) := by
    linarith only [walk_lower ha n ht, walk_nonneg ha n (-1) ht, walk_nonneg ha n 2 ht]
  have h := mul_le_mul_of_nonneg_left pair (by positivity : 0 ≤ a/4 * exp (-t))
  have eq : a/4 * exp (-3*t) * fullAmp a n * ((1-exp (-t))/2)^n =
      a/4 * exp (-t) * pulse (fullAmp a n / 2^n) 2 n t := by
    rw [show -3*t = -t + -2*t by ring, exp_add, pulse, div_pow]
    ring
  rw [eq]
  exact h.trans (by linarith only [both])

def shortBase (s : ℝ) := (1-exp (-s))/2

theorem short_pos {s : ℝ} (hs : 0 < s) : 0 < shortBase s :=
  half_pos (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)))

theorem full_loss_low {a s : ℝ} (ha : 0 ≤ a) (hs : 0 < s) (n : ℕ)
    (big : shortBase s ≤ a * (s/4 * exp (-6*s))) :
    fullAmp a n * shortBase s ^ (n+1) ≤ fullLoss a n (2*s) := by
  let z := a/4 * exp (-6*s) * fullAmp a n * shortBase s ^ n
  have hz : (∫ _t in s..2*s, z) ≤ ∫ t in s..2*s, fullDefect a n t := by
    refine intervalIntegral.integral_mono_on (by linarith)
      intervalIntegrable_const ((full_defect_cont a n).intervalIntegrable _ _) ?_
    intro t ht
    obtain ⟨hl,hu⟩ := ht
    refine le_trans ?_ (full_defect_low ha n (hs.le.trans hl))
    have low : shortBase s ≤ (1-exp (-t))/2 := by
      unfold shortBase
      linarith only [exp_le_exp.mpr (neg_le_neg hl)]
    have base := short_pos hs
    have amp := amp_nn ha n
    exact mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith : -6*s ≤ -3*t))
        (by positivity)) amp) (pow_le_pow_left₀ base.le low _) (by positivity) (by positivity)
  rw [intervalIntegral.integral_const,smul_eq_mul] at hz
  have h := mul_le_mul_of_nonneg_left big
    (mul_nonneg (amp_nn ha n) (pow_nonneg (short_pos hs).le n))
  have ini : 0 ≤ ∫ t in (0:ℝ)..s, fullDefect a n t :=
    intervalIntegral.integral_nonneg hs.le fun _ _ => by unfold fullDefect; positivity
  unfold fullLoss
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((full_defect_cont a n).intervalIntegrable 0 s) ((full_defect_cont a n).intervalIntegrable _ _)]
  rw [pow_succ]
  unfold z at hz
  linarith only [ini,h,hz]

end PeriodicFlow
