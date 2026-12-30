import PeriodicFlow.ResidenceFlux
import PeriodicFlow.ViscLattice

/-! Split the absolute velocity sum between the second and fourth moments.
The splitting scale and Galerkin cutoff can be chosen independently. -/
namespace PeriodicFlow
open Set

section
variable {i : ℕ} {Z : Spectrum} {T : ℝ} {u f : ℝ → Spectrum}

theorem build_low_rate (cut : LogCut (2^i) T Z u f) {r : ℝ} (hr : r ∈ Icc (0:ℝ) T) (k : ℕ) :
    (∑ p ∈ (log_finite (2^k)).toFinset, ‖velocity frequency (u r) p‖)^2 ≤
      125 * (2:ℝ)^k * viscRate (2^i) u r := by
  let V := velocity frequency (u r)
  let S := (log_finite (2^k)).toFinset
  let L := S.filter fun p => frequency p ≤ (2:ℝ)^i
  let a := fun p => (frequency p)⁻¹
  let b := fun p => frequency p * ‖V p‖
  have eq : ∑ p ∈ S, ‖V p‖ = ∑ p ∈ S, a p * b p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases zero : frequency p = 0
    · simp [V,velocity,zero,b]
    simp only [a,b,inv_mul_cancel_left₀ zero]
  have sub : L ⊆ (log_finite (2^i)).toFinset :=
    fun _ hp => (log_finite _).mem_toFinset.mpr (Finset.mem_filter.mp hp).2
  have energy : (∑ p ∈ S, b p ^ 2) ≤ viscRate (2^i) u r := by
    have same : (∑ p ∈ L, b p ^ 2) = ∑ p ∈ S, b p ^ 2 := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro p hp off
      have out : (2:ℝ)^i < frequency p :=
        lt_of_not_ge fun h => off (Finset.mem_filter.mpr ⟨hp,h⟩)
      simp [b,V,velocity,cut.support r hr p out]
    rw [← same]
    simp only [b,mul_pow]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub
      fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq S a b).trans
    (mul_le_mul (visc_weight_upper k) energy (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity))

end

variable {n : ℕ} {T t : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}

theorem rise_viscosity_nonneg (N : ℝ) (z : ℝ → Spectrum) (t : ℝ) :
    0 ≤ residenceViscosity N z t :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (sq_nonneg _)

private theorem rise_sum (cut : LogCut (2^n) T Z z g) (ht : t ∈ Icc (0:ℝ) T) :
    logSize z t = ∑ p ∈ (log_finite (2^n)).toFinset, ‖velocity frequency (z t) p‖ := by
  apply tsum_eq_sum
  intro p hp
  have out := lt_of_not_ge (fun h : frequency p ≤ 2^n => hp ((log_finite _).mem_toFinset.mpr h))
  simp [velocity,cut.support t ht p out]

private theorem rise_cauchy {S : Finset RefGrid} {C : ℝ}
    (sub : S ⊆ (log_finite (2^n)).toFinset)
    (bound : (∑ p ∈ S, (frequency p)⁻¹ ^ 4) ≤ C) :
    (∑ p ∈ S, ‖velocity frequency (z t) p‖)^2 ≤ C * residenceViscosity (2^n) z t := by
  let V := velocity frequency (z t)
  let a := fun p => (frequency p)⁻¹ ^ 2
  let b := fun p => frequency p ^ 2 * ‖V p‖
  have eq : ∑ p ∈ S, ‖velocity frequency (z t) p‖ = ∑ p ∈ S, a p * b p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases zero : frequency p = 0
    · simp [velocity,zero,a]
    simp only [a,b,V,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 zero)]
  have weight : (∑ p ∈ S, a p ^ 2) ≤ C := by
    simp only [a, ← pow_mul]
    exact bound
  have energy : (∑ p ∈ S, b p ^ 2) ≤ residenceViscosity (2^n) z t := by
    simp only [b,V,mul_pow,← pow_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
      mul_nonneg (pow_nonneg (frequency_nonneg _) _) (sq_nonneg _)
  rw [eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq S a b).trans
    (mul_le_mul weight energy (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans weight))

/-- The fourth moment alone controls the velocity sum, including at the zero mode. -/
theorem rise_small (cut : LogCut (2^n) T Z z g) (ht : t ∈ Icc (0:ℝ) T) :
    logSize z t ^ 2 ≤ 625 * residenceViscosity (2^n) z t := by
  rw [rise_sum cut ht]
  exact rise_cauchy (Finset.Subset.refl _) (transit_fourth n)

/-- Charge low frequencies to dissipation and high frequencies to its viscous decay. -/
theorem rise_split (cut : LogCut (2^n) T Z z g) (ht : t ∈ Icc (0:ℝ) T) (k : ℕ) :
    logSize z t ^ 2 ≤ 250 * (2:ℝ)^k * viscRate (2^n) z t +
      1000 / (2:ℝ)^k * residenceViscosity (2^n) z t := by
  let S := (log_finite (2^n)).toFinset
  let B := (log_finite (2^k)).toFinset
  let v := fun p => ‖velocity frequency (z t) p‖
  have low : (∑ p ∈ S ∩ B, v p)^2 ≤ 125 * (2:ℝ)^k * viscRate (2^n) z t := by
    refine le_trans ?_ (build_low_rate cut ht k)
    refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) ?_ 2
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => norm_nonneg _
  have high : (∑ p ∈ S \ B, v p)^2 ≤ 500 / (2:ℝ)^k * residenceViscosity (2^n) z t :=
    rise_cauchy Finset.sdiff_subset (rise_tail n k)
  rw [rise_sum cut ht, ← Finset.sum_inter_add_sum_sdiff S B v]
  simp only [div_eq_mul_inv] at high ⊢
  linarith only [low,high,sq_nonneg ((∑ p ∈ S ∩ B, v p) - ∑ p ∈ S \ B, v p)]

private theorem radius {x : ℝ} (big : 1 ≤ 1000*x) :
    ∃ k : ℕ, 1000*x ≤ 2^k ∧ (2:ℝ)^k ≤ 2000*x := by
  have cover : ∃ k : ℕ, 1000*x ≤ 2^k :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop _).exists
  refine ⟨_,Nat.find_spec cover,?_⟩
  cases h : Nat.find cover with
  | zero => rw [pow_zero]; linarith only [big]
  | succ k =>
    have prev := lt_of_not_ge (Nat.find_min cover (show k < Nat.find cover by omega))
    rw [pow_succ]
    linarith only [prev]

theorem rise_absorb (cut : LogCut (2^n) T Z z g) (ht : t ∈ Icc (0:ℝ) T)
    {x : ℝ} (hx : 0 ≤ x) :
    logSize z t ^ 2 * x ≤ residenceViscosity (2^n) z t +
      500000 * x ^ 2 * viscRate (2^n) z t := by
  have hp := rise_viscosity_nonneg (2^n) z t
  have hd := visc_rate_nonneg (2^n) z t
  by_cases big : 1 ≤ 1000*x
  · obtain ⟨k,lo,hi⟩ := radius big
    have coeff : 1000 / (2:ℝ)^k * x ≤ 1 := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
      exact lo
    linarith only [mul_le_mul_of_nonneg_right (rise_split cut ht k) hx,
      mul_le_mul_of_nonneg_right hi (mul_nonneg hx hd),
      mul_le_mul_of_nonneg_right coeff hp]
  have small : 625*x ≤ 1 := by linarith only [big]
  linarith only [mul_le_mul_of_nonneg_right (rise_small cut ht) hx,
    mul_le_mul_of_nonneg_right small hp,mul_nonneg (sq_nonneg x) hd]

end PeriodicFlow
