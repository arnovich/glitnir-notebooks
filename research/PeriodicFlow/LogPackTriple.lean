import PeriodicFlow.FormationWeight

/-! Critical trilinear estimate for the unsigned full convolution.
Order the two input frequencies before applying Cauchy–Schwarz. This
puts the inverse-square sum inside a ball of the larger input radius. -/
noncomputable section
namespace PeriodicFlow

private theorem pack_shift (S P : Finset RefGrid) (a : RefGrid → ℝ)
    (pos : ∀ i, 0 ≤ a i) (off : ∀ i ∉ P, a i = 0) (e : RefGrid ≃ RefGrid) :
    (∑ i ∈ S, a (e i)) ≤ ∑ i ∈ P, a i := by
  have move : Summable (fun i => a (e i)) :=
    e.summable_iff.mpr (summable_of_ne_finset_zero off)
  refine (move.sum_le_tsum S (fun _ _ => pos _)).trans_eq ?_
  rw [e.tsum_eq a,tsum_eq_sum off]

private def orderedInput (v : Spectrum) (k q : RefGrid) :=
  if frequency (k-q) ≤ frequency q then ‖v (k-q)‖ * (frequency q * ‖v q‖) else 0

private theorem ordered_nonneg (v : Spectrum) (k q : RefGrid) :
    0 ≤ orderedInput v k q := by
  have := frequency_nonneg q
  unfold orderedInput
  split <;> positivity

private theorem ordered_pair (v : Spectrum) (k q : RefGrid) :
    ‖v (k-q)‖ * (frequency q * ‖v q‖) ≤
      orderedInput v k q + orderedInput v k (k-q) := by
  by_cases h : frequency (k-q) ≤ frequency q
  · have eq : orderedInput v k q = ‖v (k-q)‖ * (frequency q * ‖v q‖) := ite_eq_left h
    exact le_add_of_le_of_nonneg eq.ge (ordered_nonneg _ _ _)
  have order := (lt_of_not_ge h).le
  simp only [orderedInput,ite_eq_right h,sub_sub_cancel,ite_eq_left order,zero_add]
  rw [mul_left_comm,mul_left_comm (‖v q‖),mul_comm (‖v q‖)]
  exact mul_le_mul_of_nonneg_right order (by positivity)

private def invBand (q p : RefGrid) :=
  if frequency p ≤ frequency q then (frequency p)⁻¹ ^ 2 else 0

private theorem inv_band_nn (q p : RefGrid) : 0 ≤ invBand q p := by
  unfold invBand
  split <;> positivity

private theorem inv_band_sum (S : Finset RefGrid) (q : RefGrid) (nz : q ≠ 0) :
    (∑ k ∈ S, invBand q (k-q)) ≤ 125*frequency q := by
  let L := (log_finite (frequency q)).toFinset
  have off : ∀ p ∉ L, invBand q p = 0 := by
    intro p hp
    exact ite_eq_right (fun h => hp ((log_finite _).mem_toFinset.mpr h))
  refine (pack_shift S L _ (inv_band_nn q) off (Equiv.subRight q)).trans ?_
  refine le_trans ?_ (formation_weight (R := frequency q) (lattice_gap q nz))
  exact Finset.sum_le_sum fun p hp => (ite_eq_left ((log_finite _).mem_toFinset.mp hp)).le

private def packMoment (d : ℕ) (v : Spectrum) (k : RefGrid) :=
  frequency k ^ d * ‖v k‖ ^ 2

private theorem pack_nn (d : ℕ) (v : Spectrum) (k : RefGrid) :
    0 ≤ packMoment d v k :=
  mul_nonneg (pow_nonneg (frequency_nonneg _) _) (sq_nonneg _)

private theorem ordered_sq {v : Spectrum} (zero : v 0 = 0) (k q : RefGrid) :
    (frequency k ^ 2 * ‖v k‖ * orderedInput v k q)^2 ≤
      (packMoment 4 v k * packMoment 2 v (k-q)) *
      (packMoment 2 v q * invBand q (k-q)) := by
  by_cases nz : frequency (k-q) = 0
  · have eq : k-q = 0 := (ref_length_zero _).mp nz
    simp [orderedInput,packMoment,eq,zero]
  unfold orderedInput invBand packMoment
  split
  · exact le_of_eq (by field_simp)
  simp

private theorem ordered_work (S : Finset RefGrid) {v : Spectrum}
    (off : ∀ k ∉ S, v k = 0) (zero : v 0 = 0) :
    (∑ k ∈ S, ∑ q ∈ S, frequency k ^ 2 * ‖v k‖ * orderedInput v k q)^2 ≤
      ((∑ k ∈ S, packMoment 4 v k) * (∑ k ∈ S, packMoment 2 v k)) *
        (125 * ∑ k ∈ S, packMoment 3 v k) := by
  let a := fun k q => packMoment 4 v k * packMoment 2 v (k-q)
  let b := fun k q => packMoment 2 v q * invBand q (k-q)
  have nn (k q : RefGrid) : 0 ≤ b k q := mul_nonneg (pack_nn _ _ _) (inv_band_nn _ _)
  have left : (∑ k ∈ S, ∑ q ∈ S, a k q) ≤
      (∑ k ∈ S, packMoment 4 v k) * (∑ k ∈ S, packMoment 2 v k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold a
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (pack_shift S S _ (pack_nn 2 v)
      (fun p hp => by simp [packMoment,off p hp]) (Equiv.subLeft k)) (pack_nn _ _ _)
  have right : (∑ k ∈ S, ∑ q ∈ S, b k q) ≤ 125 * ∑ k ∈ S, packMoment 3 v k := by
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases nz : q = 0
    · simp [nz,b,packMoment,zero]
    unfold b
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (inv_band_sum S q nz) (pack_nn _ _ _)).trans_eq ?_
    unfold packMoment
    ring
  have work := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (S ×ˢ S)
    (r := fun z => frequency z.1 ^ 2 * ‖v z.1‖ * orderedInput v z.1 z.2)
    (f := fun z => a z.1 z.2) (g := fun z => b z.1 z.2)
    (fun z _ => mul_nonneg (pack_nn _ _ _) (pack_nn _ _ _))
    (fun z _ => nn _ _) (fun z _ => ordered_sq zero _ _)
  simp only [Finset.sum_product] at work
  exact work.trans (mul_le_mul left right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nn _ _)
    (mul_nonneg (Finset.sum_nonneg fun _ _ => pack_nn _ _ _)
      (Finset.sum_nonneg fun _ _ => pack_nn _ _ _)))

theorem pack_triple {N : ℝ} {v : Spectrum} (off : ∀ k ∉ (log_finite N).toFinset, v k = 0)
    (zero : v 0 = 0) :
    let S := (log_finite N).toFinset
    (∑ k ∈ S, ∑ q ∈ S, frequency k ^ 2 * ‖v k‖ * (‖v (k-q)‖ * (frequency q * ‖v q‖)))^2 ≤
      500 * (∑ k ∈ S, frequency k ^ 3 * ‖v k‖ ^ 2) *
        (∑ k ∈ S, frequency k ^ 2 * ‖v k‖ ^ 2) *
        (∑ k ∈ S, frequency k ^ 4 * ‖v k‖ ^ 2) := by
  intro S
  let W := (∑ k ∈ S, ∑ q ∈ S, frequency k ^ 2 * ‖v k‖ * orderedInput v k q)
  have nn (k : RefGrid) : 0 ≤ frequency k ^ 2 * ‖v k‖ := by positivity
  have cmp : (∑ k ∈ S, ∑ q ∈ S, frequency k ^ 2 * ‖v k‖ *
      (‖v (k-q)‖ * (frequency q * ‖v q‖))) ≤ 2*W := by
    unfold W
    rw [two_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum,← Finset.mul_sum,← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (nn k)
    refine (Finset.sum_le_sum (s := S) fun q _ => ordered_pair v k q).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add le_rfl (pack_shift S S _ (ordered_nonneg v k)
      (fun p hp => by simp [orderedInput,off p hp]) (Equiv.subLeft k))
  have pos (k q : RefGrid) : 0 ≤ frequency k ^ 2 * ‖v k‖ *
      (‖v (k-q)‖ * (frequency q * ‖v q‖)) :=
    mul_nonneg (nn k) (mul_nonneg (norm_nonneg _) (mul_nonneg (frequency_nonneg _) (norm_nonneg _)))
  refine (pow_le_pow_left₀ (Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun q _ => pos k q) cmp 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (ordered_work S off zero) (sq_nonneg _)).trans_eq ?_
  unfold packMoment
  ring

end PeriodicFlow
