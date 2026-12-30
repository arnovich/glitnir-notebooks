import PeriodicFlow.SecondSlab

/-! Compare levels separated by 2(k+1) refinements. A large budget
increase and endpoint separation force a cumulative cost on this interval. -/
namespace PeriodicFlow
open Set MeasureTheory

variable {T s t : ℝ} {Z : Spectrum} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))

include cuts

private theorem peak_small_cost {h n : ℕ} (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (tiny : ∀ r ∈ Icc s t, 2 * logSize (z h) r ≤ logSize (z n) r) :
    4 * (logBudget (z h) t - logBudget (z h) s) ≤ logBudget (z n) t - logBudget (z n) s := by
  have a : ContinuousOn (fun r => logSize (z h) r ^ 2) (Icc 0 T) :=
    (cuts h).path.vel.total.pow 2
  have b : ContinuousOn (fun r => logSize (z n) r ^ 2) (Icc 0 T) :=
    (cuts n).path.vel.total.pow 2
  have sub := Icc_subset_Icc hs ht
  have subT := Icc_subset_Icc (le_refl (0:ℝ)) ht
  have subS := Icc_subset_Icc (le_refl (0:ℝ)) (st.trans ht)
  unfold logBudget
  rw [intervalIntegral.integral_interval_sub_left
      ((a.mono subT).intervalIntegrable_of_Icc (hs.trans st))
      ((a.mono subS).intervalIntegrable_of_Icc hs),
    intervalIntegral.integral_interval_sub_left
      ((b.mono subT).intervalIntegrable_of_Icc (hs.trans st))
      ((b.mono subS).intervalIntegrable_of_Icc hs), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on st (((a.mono sub).intervalIntegrable_of_Icc st).const_mul _)
    ((b.mono sub).intervalIntegrable_of_Icc st) ?_
  intro r hr
  have pos : 0 ≤ logSize (z h) r := mass_nonneg _
  linarith only [pow_le_pow_left₀ (by positivity) (tiny r hr) 2]

theorem peak_charge {D n k : ℕ} (hd : 6 ≤ D) (hn : (D+1)*(k+1) ≤ n)
    (hs : 0 ≤ s) (st : s ≤ t) (ht : t ≤ T)
    (pay : 2*((D:ℝ)-1) ≤ logBudget (z n) t - logBudget (z n) s)
    (close : logBudget (z n) t - logBudget (z n) s - 2 ≤
      logBudget (z ((D+1)*(k+1))) t - logBudget (z ((D+1)*(k+1))) s)
    (tiny : ∀ r ∈ Icc s t, 2 * logSize (z ((D-1)*(k+1))) r ≤ logSize (z n) r) :
    (D:ℝ)/8 / ((k:ℝ)+1) ≤ secondTotal z (n+1) t - secondTotal z (n+1) s := by
  have hl := Nat.mul_le_mul_right (k+1) (by omega : D-1 ≤ D+1)
  have change := second_strip cuts hl (hn.trans (Nat.le_succ n)) hs st ht
  have width : (D+1)*(k+1) - (D-1)*(k+1) = 2*(k+1) := by
    rw [← Nat.sub_mul,show D+1-(D-1) = 2 by omega]
  rw [width] at change
  push_cast at change
  apply (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr
  linarith only [change,peak_small_cost cuts hs st ht tiny,close,pay,
    show (6:ℝ) ≤ D by exact_mod_cast hd]

end PeriodicFlow
