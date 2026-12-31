import PeriodicFlow.WalkComparison
import PeriodicFlow.FullScale

/-! A simultaneous upper estimate for each coefficient and a lower estimate
along alternating walks on the two lowest modes. -/
noncomputable section
namespace PeriodicFlow
open Real

theorem amp_nn {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ fullAmp a n := by
  unfold fullAmp
  positivity

theorem amp_succ (a : ℝ) (n : ℕ) : ((n:ℝ)+1) * fullAmp a (n+1) = a * fullAmp a n := by
  unfold fullAmp
  rw [Nat.factorial_succ,pow_succ,Nat.cast_mul,Nat.cast_succ]
  by_cases ha : a = 0
  · simp [ha]
  field_simp
  ring

theorem walk_upper {a t : ℝ} (ha : 0 ≤ a) (n : ℕ) (k : ℤ) (ht : 0 ≤ t) :
    walk a n k t ≤ pulse (fullAmp a n) 1 n t := by
  induction n generalizing k t with
  | zero =>
    simp [walk, pulse, fullAmp]
    split <;> first | exact le_rfl | positivity
  | succ n ih =>
    refine band_compare (u := walk a (n+1) k) (v := pulse (fullAmp a (n+1)) 1 (n+1))
      1 (by rw [walk_initial]; exact pulse_nonneg (amp_nn ha _) _ _ le_rfl)
      (walk_diff _ _ _) (fun s => (pulse_deriv _ _ _ _).differentiableAt) ?_ ht
    intro s hs
    refine ⟨_,_,walk_deriv a n k s,pulse_deriv _ _ _ s,?_⟩
    have le := mul_le_mul_of_nonneg_left (add_le_add (ih (k+1) hs) (ih (k-1) hs))
      (show 0 ≤ a/2 * exp (-s) by positivity)
    have nonneg := mul_nonneg (sq_nonneg (k:ℝ)) (walk_nonneg ha (n+1) k hs)
    have eq := congrArg (fun x => x * exp (-1*s) * (1-exp (-s))^n * exp (-s)) (amp_succ a n)
    simp only [walkStep,bandRate,pulse] at le eq ⊢
    linarith only [nonneg,le,eq]

theorem walk_lower {a t : ℝ} (ha : 0 ≤ a) (n : ℕ) (ht : 0 ≤ t) :
    pulse (fullAmp a n / 2^n) 2 n t ≤ walk a n 0 t + walk a n 1 t := by
  induction n generalizing t with
  | zero =>
    simp [pulse,walk,fullAmp]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  | succ n ih =>
    refine band_compare (u := pulse (fullAmp a (n+1)/2^(n+1)) 2 (n+1))
      (v := fun s => walk a (n+1) 0 s + walk a (n+1) 1 s) 2
      (by simp [pulse,walk_initial]) (fun s => (pulse_deriv _ _ _ _).differentiableAt)
      (fun s => (walk_diff _ _ _ s).add (walk_diff _ _ _ s)) ?_ ht
    intro s hs
    refine ⟨_,_,pulse_deriv _ _ _ s,(walk_deriv a n 0 s).add (walk_deriv a n 1 s),?_⟩
    have w : walkStep a (walk a n) 0 s + walkStep a (walk a n) 1 s ≥
        a/2 * exp (-s) * pulse (fullAmp a n / 2^n) 2 n s := by
      unfold walkStep
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      norm_num
      linarith only [ih hs,walk_nonneg ha n (-1) hs,walk_nonneg ha n 2 hs]
    have eq : ((n:ℝ)+1) * pulse (fullAmp a (n+1)/2^(n+1)) 2 n s * exp (-s) =
        a/2 * exp (-s) * pulse (fullAmp a n / 2^n) 2 n s := by
      unfold pulse
      rw [← mul_assoc,← mul_assoc,← mul_div_assoc,amp_succ,pow_succ]
      ring
    rw [eq]
    norm_num only [bandRate, Int.cast_zero, Int.cast_one,zero_pow (by decide : 2 ≠ 0),one_pow]
    linarith only [w,walk_nonneg ha (n+1) 0 hs]

theorem last_abs {a t : ℝ} (ha : 0 ≤ a) (n : ℕ) (k : ℤ) (ht : 0 ≤ t) :
    |lastAction a n k t| = walkStep a (walk a n) k t := by
  have pos : 0 ≤ walkStep a (walk a n) k t :=
    mul_nonneg (by positivity) (add_nonneg (walk_nonneg ha n _ ht) (walk_nonneg ha n _ ht))
  rw [walk_action,abs_mul,abs_of_nonneg pos]
  unfold walkSign
  split <;> simp

theorem last_upper {a t : ℝ} (ha : 0 ≤ a) (n : ℕ) (ht : 0 ≤ t) (k : ℤ) :
    |lastAction a n k t| ≤ a * fullAmp a n * exp (-t) := by
  have w (j : ℤ) : walk a n j t ≤ fullAmp a n := by
    refine (walk_upper ha n j ht).trans ?_
    have h := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    simp only [pulse, neg_mul,one_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (amp_nn ha n) (exp_pos _).le)
      (pow_le_one₀ (sub_nonneg.mpr h) (sub_le_self _ (exp_pos _).le))).trans
      (mul_le_of_le_one_right (amp_nn ha n) h)
  rw [last_abs ha n k ht,walkStep]
  exact (mul_le_mul_of_nonneg_left (add_le_add (w (k+1)) (w (k-1)))
    (by positivity : 0 ≤ a/2 * exp (-t))).trans_eq (by ring)

end PeriodicFlow
