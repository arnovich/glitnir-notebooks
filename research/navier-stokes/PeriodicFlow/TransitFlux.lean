import PeriodicFlow.InitialSpectrum

/-! A finite velocity field pays for the nonlinear acceleration with its
absolute mass and one derivative in the square sum. -/
namespace PeriodicFlow

/-- Exchange the two input modes before squaring. Both orders contribute
the same sum, cancelling the half in the symmetrized Leray bound. -/
private theorem transit_mode {V : Spectrum} (S : Finset RefGrid)
    (off : ∀ k ∉ S, V k = 0) (k : RefGrid) :
    ‖velocity frequency (flux refDirection V) k‖ ≤
      ∑ p ∈ S, ‖V p‖ * (frequency (k-p) * ‖V (k-p)‖) := by
  let a := fun p => ‖V p‖ * (frequency (k-p) * ‖V (k-p)‖)
  have swap : (∑ p ∈ S, a (k-p)) = ∑ p ∈ S, a p := by
    have left : ∀ p ∉ S, a (k-p) = 0 := fun p hp => by simp [a, off p hp]
    have right : ∀ p ∉ S, a p = 0 := fun p hp => by simp [a, off p hp]
    have eq : (∑' p, a (k-p)) = ∑' p, a p := (Equiv.subLeft k).tsum_eq a
    rwa [tsum_eq_sum left, tsum_eq_sum right] at eq
  have pair (p : RefGrid) :
      frequency k * ‖weightedPair refDirection V V k p‖ ≤ (a p + a (k-p)) / 2 := by
    have bound : ‖weightedPair refDirection V V k p‖ ≤ ‖V p‖ * ‖V (k-p)‖ / 2 := by
      by_cases zero : k = 0
      · rw [weightedPair, ite_eq_left zero, norm_zero]
        positivity
      rw [weightedPair, ite_eq_right zero]
      exact leray_average (ref_direction_unit k zero) _ _
    have triangle : frequency k ≤ frequency p + frequency (k-p) := ref_length_add k p
    refine (mul_le_mul triangle bound (norm_nonneg _)
      (add_nonneg (frequency_nonneg _) (frequency_nonneg _))).trans_eq ?_
    simp only [a, sub_sub_cancel]
    ring
  have drop : ∀ p ∉ S, weightedPair refDirection V V k p = 0 :=
    fun p hp => by simp [weightedPair, off p hp, leray]
  rw [velocity, norm_smul, Real.norm_of_nonneg (frequency_nonneg _), flux_norm,
    bilinear, tsum_eq_sum drop]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (frequency_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun p _ => pair p)).trans_eq ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib, swap, add_self_div_two]

/-- The squared acceleration on any finite set supporting the input is
bounded by squared velocity mass times the viscous dissipation rate. -/
theorem transit_flux {V : Spectrum} (S : Finset RefGrid) (off : ∀ k ∉ S, V k = 0) :
    (∑ k ∈ S, ‖velocity frequency (flux refDirection V) k‖ ^ 2) ≤
      mass V ^ 2 * ∑ k ∈ S, frequency k ^ 2 * ‖V k‖ ^ 2 := by
  let e := fun k => frequency k ^ 2 * ‖V k‖ ^ 2
  have nn (k : RefGrid) : 0 ≤ e k := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have total : mass V = ∑ p ∈ S, ‖V p‖ := tsum_eq_sum fun p hp => by simp [off p hp]
  have row (k : RefGrid) : ‖velocity frequency (flux refDirection V) k‖ ^ 2 ≤
      mass V * ∑ p ∈ S, ‖V p‖ * e (k-p) := by
    rw [total]
    refine (pow_le_pow_left₀ (norm_nonneg _) (transit_mode S off k) 2).trans ?_
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => norm_nonneg _)
      (fun _ _ => mul_nonneg (norm_nonneg _) (nn _)) (fun p _ => ?_)
    unfold e
    exact le_of_eq (by ring)
  have shift (p : RefGrid) : (∑ k ∈ S, e (k-p)) ≤ ∑ k ∈ S, e k := by
    have drop : ∀ k ∉ S, e k = 0 := fun k hk => by simp [e, off k hk]
    have summ : Summable e := summable_of_ne_finset_zero drop
    have shifted : Summable fun k => e (k-p) := (Equiv.subRight p).summable_iff.mpr summ
    refine (shifted.sum_le_tsum S (fun _ _ => nn _)).trans_eq ?_
    exact ((Equiv.subRight p).tsum_eq e).trans (tsum_eq_sum drop)
  refine (Finset.sum_le_sum (fun k _ => row k)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, sq (mass V), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg _)
  rw [total, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (shift p) (norm_nonneg _)

end PeriodicFlow
