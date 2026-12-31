import PeriodicFlow.FanTransfer

/-! Very long steps can be paid for outright from palinstrophy. Place
two derivatives on the output and two on the carrier. The leftover
inverse-square source weight has uniformly bounded squared sum. -/
noncomputable section
namespace PeriodicFlow
open Set
open scoped Classical

def crowdRemotePrice (Z : Spectrum) := 50 * mass Z

theorem crowd_remote_nonneg (Z : Spectrum) : 0 ≤ crowdRemotePrice Z :=
  mul_nonneg (by norm_num) (mass_nonneg _)

private theorem remote_weight (n : ℕ) :
    (∑ q ∈ (log_finite ((2:ℝ)^n)).toFinset, (frequency q)⁻¹ ^ 4) ≤ 625 := by
  have sub : (log_finite ((2:ℝ)^0)).toFinset ⊆ (log_finite ((2:ℝ)^n)).toFinset := by
    intro q hq
    have low : frequency q ≤ (2:ℝ)^0 := (log_finite _).mem_toFinset.mp hq
    exact (log_finite _).mem_toFinset.mpr (low.trans (pow_le_pow_right₀ (by norm_num) (Nat.zero_le n)))
  rw [← Finset.sum_sdiff sub]
  refine (add_le_add (rise_tail n 0) (le_trans ?_ (visc_weight_upper 0))).trans (by norm_num)
  refine Finset.sum_le_sum fun q _ => ?_
  rw [show 4 = 2+2 by decide,pow_add]
  simpa using mul_le_mul_of_nonneg_right (visc_inv_sq_unit q) (sq_nonneg ((frequency q)⁻¹))

private theorem remote_pair {R : ℝ} (hr : 0 < R) {V : Spectrum} (phys : PhysicalData V)
    {k q : RefGrid} (ord : frequency q ≤ frequency k)
    (remote : R * frequency q^3 ≤ frequency (k-q)^2) :
    R * |fanWork V k q| ≤ 2 * ((frequency q)⁻¹ ^ 2 * ‖V q‖) *
      ((frequency k^2 * ‖V k‖) * (frequency (k-q)^2 * ‖V (k-q)‖)) := by
  have gap : R * min (frequency k - frequency q) (frequency q) ≤
      frequency (k-q)^2 * (frequency q)⁻¹ ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le).trans ?_
    rcases (frequency_nonneg q).eq_or_lt with zero | pos
    · simp [← zero]
    rw [inv_pow,← div_eq_mul_inv]
    exact (le_div_iff₀ (sq_pos_of_pos pos)).mpr (le_trans (le_of_eq (by ring)) remote)
  refine (mul_le_mul_of_nonneg_left (fan_pair phys ord) hr.le).trans ?_
  have scale := mul_le_mul_of_nonneg_right gap
    (show 0 ≤ 2 * frequency k^2 * ‖V k‖ * ‖V (k-q)‖ * ‖V q‖ by positivity)
  exact le_trans (le_of_eq (by ring)) (scale.trans_eq (by ring))

variable {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {t T : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : t ∈ Icc (0:ℝ) T)

include cut ht in
private theorem remote_shift (q : RefGrid) :
    let V := velocity frequency (u t)
    (∑ k ∈ (log_finite ((2:ℝ)^n)).toFinset,
      (frequency k^2 * ‖V k‖) * (frequency (k-q)^2 * ‖V (k-q)‖)) ≤
      residenceViscosity (2^n) u t := by
  intro V
  let S := (log_finite ((2:ℝ)^n)).toFinset
  let a := fun k => frequency k^2 * ‖V k‖
  have off (k : RefGrid) (hk : k ∉ S) : a k ^ 2 = 0 := by
    have out : (2:ℝ)^n < frequency k :=
      lt_of_not_ge (fun bad => hk ((log_finite _).mem_toFinset.mpr bad))
    simp [a,V,velocity,cut.support t ht k out]
  have en : (∑ k ∈ S, a k ^ 2) = residenceViscosity (2^n) u t := by
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold a V
    ring
  have shifted : (∑ k ∈ S, a (k-q)^2) ≤ residenceViscosity (2^n) u t := by
    let shift := Equiv.subRight q
    have summ : Summable (fun p => a p^2) := summable_of_ne_finset_zero off
    have move := shift.summable_iff.mpr summ
    refine (move.sum_le_tsum S (fun k _ => sq_nonneg _)).trans_eq ?_
    rw [shift.tsum_eq (fun p => a p^2),tsum_eq_sum off,en]
  have nn := rise_viscosity_nonneg ((2:ℝ)^n) u t
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S a (fun k => a (k-q))
  rw [en] at cs
  refine (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) nn).mp ?_)
  rw [sq_abs,sq (residenceViscosity _ _ _)]
  exact cs.trans (mul_le_mul_of_nonneg_left shifted nn)

include cut data ht

private theorem remote_source :
    (∑ q ∈ (log_finite ((2:ℝ)^n)).toFinset,
      (frequency q)⁻¹ ^ 2 * ‖velocity frequency (u t) q‖) ≤ 25 * mass Z := by
  let V := velocity frequency (u t)
  let S := (log_finite ((2:ℝ)^n)).toFinset
  have en : (∑ q ∈ S, ‖V q‖^2) ≤ mass Z^2 :=
    (cut.decay data (by positivity) t ht).trans (visc_squares _ (by simpa using data.rapid 0))
  have cs := Finset.sum_mul_sq_le_sq_mul_sq S (fun q => (frequency q)⁻¹ ^ 2) (fun q => ‖V q‖)
  have w : (∑ q ∈ S, ((frequency q)⁻¹ ^ 2)^2) ≤ 625 := by
    simp only [← pow_mul]
    exact remote_weight n
  have nn := mass_nonneg Z
  refine (sq_le_sq₀ (Finset.sum_nonneg fun q _ => by positivity) (by positivity)).mp ?_
  exact cs.trans ((mul_le_mul w en (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans_eq
    (by ring))

/-- The selected pairs can depend on the velocity at the given time. -/
theorem crowd_remote_cube {R : ℝ} (hr : 0 < R) (A : Fan)
    (remote : ∀ k q, A k q → frequency q ≤ frequency k ∧ R * frequency q^3 ≤ frequency (k-q)^2) :
    R * fanAbs (2^n) A (velocity frequency (u t)) ≤
      crowdRemotePrice Z * residenceViscosity (2^n) u t := by
  have cap := mul_le_mul_of_nonneg_right (remote_source cut data ht)
    (rise_viscosity_nonneg ((2:ℝ)^n) u t)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left cap (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  · rw [fanAbs,Finset.sum_comm,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (remote_shift cut ht q) (by positivity))
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    split
    · rename_i h
      exact remote_pair hr (cut.physical data (by positivity) t ht)
        (remote k q h).1 (remote k q h).2
    rw [mul_zero]
    positivity
  unfold crowdRemotePrice
  ring

theorem crowd_remote {R : ℝ} (hr : 0 < R) :
    R * fanAbs (2^n) (fun k q => frequency q ≤ frequency k ∧
      R * frequency q * (1+frequency q^2) ≤ frequency (k-q)^2)
      (velocity frequency (u t)) ≤ crowdRemotePrice Z * residenceViscosity (2^n) u t := by
  refine crowd_remote_cube cut data ht hr _ fun k q h => ⟨h.1,?_⟩
  linarith only [h.2,mul_nonneg hr.le (frequency_nonneg q)]

end PeriodicFlow
