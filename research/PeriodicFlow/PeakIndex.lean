import PeriodicFlow.MomentObstruction

/-! Compare the two test cutoffs around the peak velocities. Indices
measure powers of two. D stays fixed as k tends to infinity. -/
namespace PeriodicFlow
open Filter

variable {D : ℕ}

theorem peak_low {M A : ℝ} (hd : 6 ≤ D) (hm : 0 ≤ M) (ha : 0 < A) :
    ∀ᶠ k : ℕ in atTop, M + 2^((D-1)*(k+1))*(A*((k:ℝ)+1)) ≤ 2^(D*k) := by
  let C := (2:ℝ)^D * (M+A)
  have hc : 0 < C := by unfold C; positivity
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 2)
  have late := (lim.comp (tendsto_add_atTop_nat 1)).eventually_lt_const
    (by positivity : 0 < 1/C)
  filter_upwards [late] with k hk
  change ((↑(k+1:ℕ):ℝ)^1 / 2^(k+1)) < 1/C at hk
  rw [pow_one,Nat.cast_succ,div_lt_div_iff₀ (by positivity) hc,one_mul] at hk
  let h := (D-1)*(k+1)
  have one : (1:ℝ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have part : M ≤ (2:ℝ)^h * (M*((k:ℝ)+1)) :=
    (le_mul_of_one_le_right hm (by simp)).trans
      (le_mul_of_one_le_left (by positivity) one)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^(k+1))
  calc
    _ ≤ 2^h * (M+A) * ((k:ℝ)+1) * 2^(k+1) := by
      change (M + 2^h * _) * _ ≤ _
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      linarith only [part]
    _ = 2^(D*k) * (((k:ℝ)+1)*C) := by
      unfold C
      have id : h+(k+1) = D*k+D := by
        unfold h
        rw [Nat.sub_mul,one_mul,Nat.mul_succ]
        have aux : k ≤ D*k := Nat.le_mul_of_pos_left k (by omega)
        omega
      have pw : (2:ℝ)^h * 2^(k+1) = 2^(D*k) * 2^D := by rw [← pow_add,id,pow_add]
      linarith only [congrArg (fun x : ℝ => x * ((M+A)*((k:ℝ)+1))) pw]
    _ ≤ _ := mul_le_mul_of_nonneg_left hk.le (by positivity)

theorem peak_ratio (hd : 6 ≤ D) (k : ℕ) :
    2*((D:ℝ)-1) ≤ 4 * Real.log (2^(D*(k+1)) / (2 * 2^(D*k))) := by
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  push_cast
  have d : 6 ≤ (D:ℝ) := by exact_mod_cast hd
  have half := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  linarith only [mul_le_mul_of_nonneg_left half (by linarith : 0 ≤ (D:ℝ)-1)]

end PeriodicFlow
