import PeriodicFlow.WeightedFactor
import PeriodicFlow.WeightedMoment

/-! Compare normalized fourth moments by measuring only the Fourier mass
of the discrepancy. In particular no power of the finer cutoff enters. -/
namespace PeriodicFlow
open Set MeasureTheory

private theorem weighted_fraction {P Q D E : ℝ} (hq : 0 ≤ Q) (hd : 0 ≤ D) (he : 0 ≤ E) :
    |P / (2 * (1+D)) - Q / (2 * (1+E))| ≤ |P-Q| + Q * |E-D| := by
  have a : 1 ≤ 2 * (1+D) := by linarith
  have b : 1 ≤ 2 * (1+D) * (1+E) := one_le_mul_of_one_le_of_one_le a (le_add_of_nonneg_right he)
  rw [show P / (2 * (1+D)) - Q / (2 * (1+E)) =
    (P-Q)/(2 * (1+D)) + Q*(E-D)/(2 * (1+D) * (1+E)) by field_simp; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_div,abs_of_pos (zero_lt_one.trans_le a),abs_of_pos (zero_lt_one.trans_le b),
    abs_mul,abs_of_nonneg hq]
  exact add_le_add (div_le_self (abs_nonneg _) a)
    (div_le_self (mul_nonneg hq (abs_nonneg _)) b)

private theorem weighted_distance {N K C : ℝ} (p : ℕ) {u v : Spectrum} (nested : N ≤ K)
    (off : ∀ k, N < frequency k → u k = 0)
    (a : ∀ k, frequency k ^ p * ‖u k‖ ≤ C)
    (b : ∀ k, frequency k ^ p * ‖v k‖ ≤ C)
    (hc : 0 ≤ C) (sum : Summable fun k => ‖(v-u) k‖) :
    |(∑ k ∈ (log_finite K).toFinset, frequency k ^ p * ‖v k‖ ^ 2) -
       ∑ k ∈ (log_finite N).toFinset, frequency k ^ p * ‖u k‖ ^ 2| ≤ 2*C*mass (v-u) := by
  have incl : (log_finite N).toFinset ⊆ (log_finite K).toFinset := fun k hk =>
    (log_finite K).mem_toFinset.mpr ((show frequency k ≤ N from
      (log_finite N).mem_toFinset.mp hk).trans nested)
  have extend : (∑ k ∈ (log_finite N).toFinset, frequency k ^ p * ‖u k‖ ^ 2) =
      ∑ k ∈ (log_finite K).toFinset, frequency k ^ p * ‖u k‖ ^ 2 := by
    refine Finset.sum_subset incl (fun k _ hk => ?_)
    simp [off k (lt_of_not_ge (fun h => hk ((log_finite N).mem_toFinset.mpr h)))]
  have total : ∑ k ∈ (log_finite K).toFinset, ‖(v-u) k‖ ≤ mass (v-u) :=
    sum.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  rw [extend,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left total (by positivity : 0 ≤ 2*C)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_sub,sq_sub_sq,← mul_assoc,abs_mul,abs_of_nonneg
    (mul_nonneg (pow_nonneg (frequency_nonneg _) _) (add_nonneg (norm_nonneg _) (norm_nonneg _)))]
  exact mul_le_mul (by rw [mul_add,two_mul]; exact add_le_add (b k) (a k))
    (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity)

variable {n l : ℕ} {T t Y : ℝ} {Z : Spectrum} {u f z g : ℝ → Spectrum}

theorem weighted_rate_gap (low : LogCut (2^n) T Z z g) (high : LogCut (2^l) T Z u f)
    (data : PhysicalData Z) (nest : n ≤ l) (ht : t ∈ Icc (0:ℝ) T)
    (hy : 0 ≤ Y) (a : logBudget z T ≤ Y) (b : logBudget u T ≤ Y) :
    |weightedRate (2^l) u t - weightedRate (2^n) z t| ≤
      4 * (weightedInitial Z)^3 * Real.exp (18*Y) * mass (velocity frequency (u t - z t)) := by
  let C := weightedInitial Z * Real.exp (6*Y)
  let d := velocity frequency (u t - z t)
  have one : 1 ≤ C := one_le_mul_of_one_le_of_one_le (weighted_initial_one Z)
    (Real.one_le_exp_iff.mpr (by positivity))
  have hc := zero_le_one.trans one
  have bound := weighted_moment low data (by positivity) ht hy a
  have upper := weighted_moment high data (by positivity) ht hy b
  have gap (p : ℕ) (hp : p = 2 ∨ p = 4) :
      |(∑ k ∈ (log_finite (2^l)).toFinset, frequency k ^ p * ‖velocity frequency (u t) k‖ ^ 2) -
        ∑ k ∈ (log_finite (2^n)).toFinset, frequency k ^ p * ‖velocity frequency (z t) k‖ ^ 2| ≤
          2*C*mass d := by
    have eq : d = velocity frequency (u t) - velocity frequency (z t) := by
      funext k
      simp only [d,velocity,Pi.sub_apply,smul_sub]
    rw [eq]
    refine weighted_distance p (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) nest)
      (fun k off => ?_) (fun k => bound.2 k p hp) (fun k => upper.2 k p hp) hc ?_
    · simp [velocity,low.support t ht k off]
    rw [← eq]
    exact (band_velocity low high).series t ht
  have Q : residenceViscosity (2^n) z t ≤ C*C := by
    have mass_bound : (∑ k ∈ (log_finite (2^n)).toFinset, ‖velocity frequency (z t) k‖) ≤ C :=
      ((low.path.vel.series t ht).sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans bound.1
    refine le_trans ?_ (mul_le_mul_of_nonneg_left mass_bound hc)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound.2 k 4 (Or.inr rfl)) (norm_nonneg _)
  have dd : |viscRate (2^n) z t - viscRate (2^l) u t| ≤ 2*C*mass d := by
    rw [abs_sub_comm]
    exact gap 2 (Or.inl rfl)
  refine (weighted_fraction (rise_viscosity_nonneg _ _ _) (visc_rate_nonneg _ _ _)
    (visc_rate_nonneg _ _ _)).trans ((add_le_add (gap 4 (Or.inr rfl))
      (mul_le_mul Q dd (abs_nonneg _) (mul_self_nonneg _))).trans ?_)
  have eq : 4 * weightedInitial Z ^ 3 * Real.exp (18*Y) = 4 * C^3 := by
    unfold C
    rw [show 18*Y = (3:ℕ)*(6*Y) by norm_num; ring,Real.exp_nat_mul,mul_pow]
    ring
  rw [eq]
  change 2*C*mass d + C*C*(2*C*mass d) ≤ 4*C^3*mass d
  linarith only [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le one one)
    (mul_nonneg hc (mass_nonneg d))]

end PeriodicFlow
