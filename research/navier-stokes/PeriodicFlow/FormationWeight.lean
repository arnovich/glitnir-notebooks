import PeriodicFlow.CarrierRate
import PeriodicFlow.ViscLattice

/-! A real frequency radius need not be dyadic. A cube containing its
outer half shell gives the same linear bound for the inverse-square sum. -/
namespace PeriodicFlow
open Set

private theorem formation_card {R : ℝ} (hR : 0 ≤ R) :
    ((log_finite R).toFinset.card : ℝ) ≤ (2*R+1)^3 := by
  let r := ⌊R⌋₊
  let cube : Finset RefGrid := Fintype.piFinset fun _ => Finset.Icc (-(r:ℤ)) (r:ℤ)
  have sub : (log_finite R).toFinset ⊆ cube := by
    intro k hk
    unfold cube
    rw [Fintype.mem_piFinset]
    intro j
    have cap : |(k j : ℝ)| ≤ R := by
      rw [← Complex.norm_intCast]
      exact (PiLp.norm_apply_le (refVector k) j).trans ((log_finite R).mem_toFinset.mp hk)
    have cmp : (k j).natAbs ≤ r := Nat.le_floor (by simpa using cap)
    rw [Finset.mem_Icc]
    omega
  refine (Nat.cast_le.mpr (Finset.card_le_card sub)).trans ?_
  unfold cube
  rw [Fintype.card_piFinset_const,Int.card_Icc,
    show ((r:ℤ)+1 - -r).toNat = 2*r+1 by omega]
  push_cast
  change (2*(r:ℝ)+1)^3 ≤ _
  exact pow_le_pow_left₀ (by positivity) (by linarith only [show (r:ℝ) ≤ R from Nat.floor_le hR]) 3

private theorem formation_half {R : ℝ} (hR : 2 ≤ R) :
    viscWeight R ≤ 125*(R/2) + viscWeight (R/2) := by
  let S := (log_finite R).toFinset
  let B := (log_finite (R/2)).toFinset
  have pos : 0 < R := by linarith
  have sub : B ⊆ S := by
    intro k hk
    have mem : frequency k ≤ R/2 := (log_finite _).mem_toFinset.mp hk
    exact (log_finite _).mem_toFinset.mpr (mem.trans (by linarith))
  have card : ((S \ B).card : ℝ) ≤ (5*(R/2))^3 :=
    ((Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans
      (formation_card pos.le)).trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)
  unfold viscWeight
  rw [← Finset.sum_sdiff sub]
  refine add_le_add_left ?_ _
  refine (Finset.sum_le_card_nsmul _ _ ((R/2)⁻¹ ^ 2) ?_).trans ?_
  · exact fun _ hk => visc_inv_sq_outside (by positivity) (Finset.mem_sdiff.mp hk).2
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right card (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

theorem formation_weight {R : ℝ} (hR : 1 ≤ R) : viscWeight R ≤ 125*R := by
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  induction i generalizing R with
  | zero => rw [pow_zero] at hi; exact (hi.not_ge hR).elim
  | succ i ih =>
    by_cases large : 2 ≤ R
    · rw [pow_succ] at hi
      linarith only [formation_half large, ih (R := R/2) (by linarith) (by linarith)]
    have card := (formation_card (zero_le_one.trans hR)).trans
      (pow_le_pow_left₀ (by linarith) (show 2*R+1 ≤ 5 by linarith) 3)
    unfold viscWeight
    refine (Finset.sum_le_card_nsmul _ _ 1 (fun k _ => visc_inv_sq_unit k)).trans ?_
    rw [nsmul_eq_mul]
    linarith only [card,hR]

theorem formation_low {N T t R : ℝ} {Z : Spectrum} {z g : ℝ → Spectrum}
    (cut : LogCut N T Z z g) (ht : t ∈ Icc (0:ℝ) T) (hR : 1 ≤ R) :
    (logSize z t - carrierMass N z R t)^2 ≤ 125*R*viscRate N z t := by
  let V := velocity frequency (z t)
  let S := (log_finite N).toFinset
  let L := S.filter fun k => ¬ R < frequency k
  let a := fun k => (frequency k)⁻¹
  let b := fun k => frequency k * ‖V k‖
  have off : ∀ k ∉ S, ‖V k‖ = 0 := by
    intro k hk
    have out := lt_of_not_ge (fun h : frequency k ≤ N => hk ((log_finite N).mem_toFinset.mpr h))
    simp [V,velocity,cut.support t ht k out]
  have eq : logSize z t - carrierMass N z R t = ∑ k ∈ L, a k * b k := by
    change mass V - _ = _
    rw [mass,tsum_eq_sum off,sub_eq_iff_eq_add',carrierMass]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k => R < frequency k) (fun k => ‖V k‖)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases zero : frequency k = 0
    · simp [V,velocity,zero,b]
    simp only [a,b,inv_mul_cancel_left₀ zero]
  have sub : L ⊆ (log_finite R).toFinset :=
    fun _ hk => (log_finite _).mem_toFinset.mpr (le_of_not_gt (Finset.mem_filter.mp hk).2)
  have wt : (∑ k ∈ L, a k ^ 2) ≤ 125*R :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans (formation_weight hR)
  have rate : (∑ k ∈ L, b k ^ 2) ≤ viscRate N z t := by
    simp only [b,mul_pow]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [eq]
  exact (Finset.sum_mul_sq_le_sq_mul_sq L a b).trans
    (mul_le_mul wt rate (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by norm_num) (zero_le_one.trans hR)))

end PeriodicFlow
