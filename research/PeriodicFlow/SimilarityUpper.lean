import PeriodicFlow.FormationWeight
import PeriodicFlow.TriadPacking

/-! A scale-free upper bound on the measured triad rate. Split
p = k - q at the output radius. For large p sum over outputs first,
so that only the reciprocal-weight sum over a ball is needed. -/
noncomputable section
namespace PeriodicFlow

private theorem shifted_sum {S P : Finset RefGrid} (e : RefGrid ≃ RefGrid)
    (f : RefGrid → ℝ) (nn : ∀ i, 0 ≤ f i) (sub : ∀ i ∈ S, e i ∈ P) :
    (∑ i ∈ S, f (e i)) ≤ ∑ j ∈ P, f j := by
  have move : S.image e ⊆ P := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact sub i hi
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg move (fun i _ _ => nn i))
  rw [Finset.sum_image e.injective.injOn]

private theorem pair_mem {N H : ℝ} (hn : 2*H ≤ N) {k q : RefGrid}
    (hk : k ∈ (log_finite H).toFinset) (hq : q ∈ (log_finite H).toFinset) :
    k-q ∈ (log_finite N).toFinset := by
  have eq : refVector (k-q) = refVector k - refVector q := by ext; simp [refVector]
  have fk : frequency k ≤ H := (log_finite _).mem_toFinset.mp hk
  have fq : frequency q ≤ H := (log_finite _).mem_toFinset.mp hq
  apply (log_finite N).mem_toFinset.mpr
  change ‖refVector (k-q)‖ ≤ N
  rw [eq]
  exact (norm_sub_le _ _).trans ((add_le_add fk fq).trans (by linarith only [hn]))

private def amp (v : Spectrum) (p : RefGrid) := frequency p * ‖v p‖

private def weightedFar (v : Spectrum) (k p : RefGrid) :=
  if frequency k < frequency p then (frequency k)⁻¹ * ‖v p‖^2 else 0

private theorem far_nn (v : Spectrum) (k p : RefGrid) : 0 ≤ weightedFar v k p := by
  have := frequency_nonneg k
  unfold weightedFar
  split <;> positivity

private theorem far_weight (S : Finset RefGrid) (v : Spectrum) (p : RefGrid) :
    (∑ k ∈ S, weightedFar v k p) ≤ 125 * (amp v p)^2 := by
  by_cases zero : p = 0
  · have off (k : RefGrid) : ¬ frequency k < 0 := not_lt.mpr (frequency_nonneg k)
    simp [weightedFar,zero,frequency_zero,off,amp]
  let L := S.filter fun k => frequency k < frequency p
  have sub : L ⊆ (log_finite (frequency p)).toFinset :=
    fun k hk => (log_finite _).mem_toFinset.mpr (Finset.mem_filter.mp hk).2.le
  have small : (∑ k ∈ L, (frequency k)⁻¹ ^ 2) ≤ 125*frequency p :=
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans
      (formation_weight (lattice_gap p zero))
  have inv : (∑ k ∈ L, (frequency k)⁻¹) ≤ frequency p * (125*frequency p) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left small (frequency_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have lt := (Finset.mem_filter.mp hk).2
    rw [inv_pow]
    rcases (frequency_nonneg k).eq_or_lt with hz|pos
    · simp [← hz]
    rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    exact (show (frequency k)⁻¹ * frequency k^2 = frequency k by field_simp).le.trans lt.le
  unfold weightedFar
  rw [← Finset.sum_filter,← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right inv (sq_nonneg _)).trans_eq (by unfold amp; ring)

private theorem near_rate (S : Finset RefGrid) (v : Spectrum) (zero : v 0 = 0)
    (k : RefGrid) (pos : 0 < frequency k) :
    (∑ q ∈ S with frequency (k-q) ≤ frequency k, ‖v (k-q)‖ * amp v q)^2 ≤
      125 * frequency k * ∑ q ∈ S, (amp v (k-q))^2 * (amp v q)^2 := by
  let L := S.filter fun q => frequency (k-q) ≤ frequency k
  have nonzero : k ≠ 0 := fun h => pos.ne' ((ref_length_zero k).mpr h)
  have weight : (∑ q ∈ L, (frequency (k-q))⁻¹^2) ≤ 125 * frequency k := by
    refine le_trans ?_ (formation_weight (R := frequency k) (lattice_gap k nonzero))
    exact shifted_sum (Equiv.subLeft k) (fun p => (frequency p)⁻¹^2) (fun _ => sq_nonneg _)
      (fun q hq => (log_finite _).mem_toFinset.mpr (Finset.mem_filter.mp hq).2)
  have eq (q : RefGrid) : ‖v (k-q)‖ * amp v q =
      (frequency (k-q))⁻¹ * (amp v (k-q) * amp v q) := by
    by_cases h : frequency (k-q) = 0
    · simp [(ref_length_zero _).mp h,zero,amp]
    unfold amp
    field_simp
  simp_rw [eq]
  refine (Finset.sum_mul_sq_le_sq_mul_sq L (fun q => (frequency (k-q))⁻¹)
    (fun q => amp v (k-q) * amp v q)).trans ?_
  simp only [mul_pow]
  exact mul_le_mul weight (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)

private theorem probe_far_rate {H N : ℝ} (hn : 2*H ≤ N) (v : Spectrum)
    {k : RefGrid} (hk : k ∈ (log_finite H).toFinset) (pos : 0 < frequency k)
    (sub : (log_finite H).toFinset ⊆ (log_finite N).toFinset) :
    (∑ q ∈ (log_finite H).toFinset with ¬ frequency (k-q) ≤ frequency k,
      ‖v (k-q)‖ * amp v q)^2 ≤
      (frequency k * ∑ p ∈ (log_finite N).toFinset, weightedFar v k p) *
        ∑ q ∈ (log_finite N).toFinset, (amp v q)^2 := by
  let L := (log_finite H).toFinset.filter fun q => ¬ frequency (k-q) ≤ frequency k
  have large : (∑ q ∈ L, ‖v (k-q)‖^2) ≤
      frequency k * ∑ p ∈ (log_finite N).toFinset, weightedFar v k p := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (shifted_sum (S := L) (Equiv.subLeft k) (weightedFar v k) (far_nn v k)
        (fun _ hq => pair_mem hn hk (Finset.mem_filter.mp hq).1)) pos.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    have gt : frequency k < frequency (k-q) := lt_of_not_ge (Finset.mem_filter.mp hq).2
    change _ ≤ frequency k * weightedFar v k (k-q)
    rw [weightedFar,ite_eq_left gt,← mul_assoc,mul_inv_cancel₀ pos.ne',one_mul]
  refine (Finset.sum_mul_sq_le_sq_mul_sq L (fun q => ‖v (k-q)‖) (amp v)).trans ?_
  exact mul_le_mul large (Finset.sum_le_sum_of_subset_of_nonneg
    ((Finset.filter_subset _ _).trans sub) (fun _ _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg pos.le (Finset.sum_nonneg fun _ _ => far_nn _ _ _))

private theorem output_rate {H N : ℝ} (hn : 2*H ≤ N) (v : Spectrum) (zero : v 0 = 0)
    {k : RefGrid} (hk : k ∈ (log_finite H).toFinset)
    (sub : (log_finite H).toFinset ⊆ (log_finite N).toFinset) :
    (if 0 < frequency k ∧ frequency k ≤ H then triadInput H v k ^ 2 / frequency k else 0) ≤
      250 * (∑ q ∈ (log_finite H).toFinset, (amp v (k-q))^2 * (amp v q)^2) +
      (∑ p ∈ (log_finite N).toFinset, weightedFar v k p) *
        (2 * ∑ q ∈ (log_finite N).toFinset, (amp v q)^2) := by
  let S := (log_finite H).toFinset
  split
  · rename_i h
    have major : triadInput H v k ≤ ∑ q ∈ S, ‖v (k-q)‖ * amp v q := by
      refine Finset.sum_le_sum fun q _ => ?_
      have small := (triad_altitude_le k q).trans (min_le_right _ _)
      unfold amp
      rw [mul_assoc,mul_left_comm (‖v (k-q)‖)]
      exact mul_le_mul_of_nonneg_right small (by positivity)
    rw [← Finset.sum_filter_add_sum_filter_not S
      (fun q => frequency (k-q) ≤ frequency k)] at major
    have sq := (pow_le_pow_left₀ (triad_input_nonneg _ _ _) major 2).trans add_sq_le
    rw [div_le_iff₀ h.1]
    linarith only [sq,near_rate S v zero k h.1,probe_far_rate hn v hk h.1 sub]
  exact add_nonneg
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (mul_nonneg (Finset.sum_nonneg fun _ _ => far_nn _ _ _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

/-- The measured triad rate is bounded by the square of enstrophy.
All inputs lie within radius 2H, and no evolution hypothesis is needed. -/
theorem similarity_rate (H N : ℝ) (u : ℝ → Spectrum) (t : ℝ) (hn : 2*H ≤ N) :
    triadPrefix H u H t ≤ 500*viscRate N u t ^ 2 := by
  let S := (log_finite H).toFinset
  let P := (log_finite N).toFinset
  let v := velocity frequency (u t)
  let D := ∑ p ∈ P, (amp v p)^2
  have nn : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have sub : S ⊆ P := by
    intro k hk
    have low : frequency k ≤ H := (log_finite _).mem_toFinset.mp hk
    exact (log_finite _).mem_toFinset.mpr (by
      change frequency k ≤ N
      linarith only [frequency_nonneg k,low,hn])
  have zero : v 0 = 0 := by simp [v,velocity,frequency_zero]
  have first : (∑ k ∈ S, ∑ q ∈ S, (amp v (k-q))^2 * (amp v q)^2) ≤ D*D := by
    rw [Finset.sum_comm]
    have small : (∑ q ∈ S, (amp v q)^2) ≤ D :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
    refine le_trans ?_ (mul_le_mul_of_nonneg_left small nn)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right
      (shifted_sum (Equiv.subRight q) (fun p => (amp v p)^2)
        (fun _ => sq_nonneg _) (fun _ hk => pair_mem hn hk hq)) (sq_nonneg _)
  have last : (∑ k ∈ S, ∑ p ∈ P, weightedFar v k p) ≤ 125*D := by
    rw [Finset.sum_comm]
    unfold D
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => far_weight S v _
  have eq : viscRate N u t = D := by simp only [viscRate,D,P,v,amp,mul_pow]
  rw [eq,triadPrefix]
  refine le_trans (Finset.sum_le_sum (fun k hk => output_rate hn v zero hk sub)) ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left first (by norm_num : (0:ℝ) ≤ 250))
    (mul_le_mul_of_nonneg_right last (by positivity : 0 ≤ 2*D))).trans_eq (by ring)

end PeriodicFlow
