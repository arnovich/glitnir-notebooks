import PeriodicFlow.LogSymmetry

/-! Pair the input modes (p,q) and (p,-q) before summing the squared
output frequencies. Reality makes their amplitude products equal. -/
noncomputable section
namespace PeriodicFlow

private def secondPair (V : Spectrum) (z : RefGrid × RefGrid) : ℝ :=
  frequency (z.1 + z.2) ^ 2 * (‖V z.1‖ * ‖V z.2‖ / 2)

private theorem second_pair_nonneg (V : Spectrum) : 0 ≤ secondPair V :=
  fun _ => mul_nonneg (sq_nonneg _) (div_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num))

private theorem opposite_pair {V : Spectrum} (real : RealCoeffs V) (p q : RefGrid) :
    secondPair V (p,q) + secondPair V (p,-q) =
      frequency p ^ 2 * ‖V p‖ * ‖V q‖ + ‖V p‖ * (frequency q ^ 2 * ‖V q‖) := by
  have neg : refVector (-q) = -refVector q := by ext; simp [refVector]
  have even : ‖V (-q)‖ = ‖V q‖ := by
    have eq : V (-q) = conjugateVec (V q) := by ext j; exact real q j
    rw [eq, conjugate_vec_norm]
  simp only [secondPair, even, frequency, ref_add, neg]
  rw [← sub_eq_add_neg, ← add_mul, parallelogram_law_with_norm ℂ]
  ring

set_option maxHeartbeats 600000 in
/-- Average the two equal sums by reflecting the second input. The
parallelogram identity also supplies a summable majorant before reindexing. -/
private theorem second_pair_sum {V : Spectrum} (data : PhysicalData V) :
    Summable (secondPair V) ∧ (∑' z, secondPair V z) = mass V * drag frequency V := by
  let f : RefGrid × RefGrid → ℝ := fun z => frequency z.1 ^ 2 * ‖V z.1‖ * ‖V z.2‖
  let g : RefGrid × RefGrid → ℝ := fun z => ‖V z.1‖ * (frequency z.2 ^ 2 * ‖V z.2‖)
  let reflect := Equiv.prodCongr (Equiv.refl RefGrid) (Equiv.neg RefGrid)
  have a : Summable fun k => ‖V k‖ := by simpa using data.rapid 0
  have b : Summable fun k => frequency k ^ 2 * ‖V k‖ := data.rapid 2
  have nn (k : RefGrid) := mul_nonneg (sq_nonneg (frequency k)) (norm_nonneg (V k))
  have sf : Summable f := b.mul_of_nonneg a nn (fun _ => norm_nonneg _)
  have sg : Summable g := a.mul_of_nonneg b (fun _ => norm_nonneg _) nn
  have eq (z : RefGrid × RefGrid) :
      secondPair V z + secondPair V (reflect z) = f z + g z :=
    opposite_pair data.real z.1 z.2
  have h : Summable (secondPair V) := Summable.of_nonneg_of_le (second_pair_nonneg V)
    (fun z => (le_add_of_nonneg_right (second_pair_nonneg V (reflect z))).trans_eq (eq z))
    (sf.add sg)
  refine ⟨h,?_⟩
  have hr : Summable fun z => secondPair V (reflect z) := reflect.summable_iff.mpr h
  have left : (∑' z, f z) = drag frequency V * mass V := (b.tsum_mul_tsum a sf).symm
  have right : (∑' z, g z) = mass V * drag frequency V := (a.tsum_mul_tsum b sg).symm
  have both : (∑' z, (secondPair V z + secondPair V (reflect z))) = ∑' z, (f z + g z) :=
    tsum_congr eq
  rw [h.tsum_add hr, reflect.tsum_eq (secondPair V), sf.tsum_add sg, left, right,
    mul_comm (drag frequency V), ← two_mul, ← two_mul] at both
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) both

/-- The full normalized flux, including all omitted outputs, has second
moment bounded by the mass times the second moment of the input. -/
theorem second_flux {V : Spectrum} (data : PhysicalData V) :
    (Summable fun k => frequency k ^ 2 * ‖flux refDirection V k‖) ∧
      drag frequency (flux refDirection V) ≤ mass V * drag frequency V := by
  let index := (Equiv.prodComm RefGrid RefGrid).trans
    ((Equiv.refl RefGrid).prodShear Equiv.subRight)
  let bound := fun z => secondPair V (index z)
  obtain ⟨hs, total⟩ := second_pair_sum data
  have hb : Summable bound := index.summable_iff.mpr hs
  have nn : 0 ≤ bound := fun z => second_pair_nonneg V (index z)
  obtain ⟨fibers, outer⟩ := (summable_prod_of_nonneg nn).mp hb
  have pair (k p : RefGrid) :
      frequency k ^ 2 * ‖weightedPair refDirection V V k p‖ ≤ bound (k,p) := by
    by_cases zero : k = 0
    · rw [weightedPair, ite_eq_left zero, norm_zero, mul_zero]
      exact nn _
    change _ ≤ frequency (p + (k-p)) ^ 2 * (‖V p‖ * ‖V (k-p)‖ / 2)
    rw [add_sub_cancel, weightedPair, ite_eq_right zero]
    exact mul_le_mul_of_nonneg_left
      (leray_average (ref_direction_unit k zero) (V p) (V (k-p))) (sq_nonneg _)
  have perMode (k : RefGrid) :
      frequency k ^ 2 * ‖flux refDirection V k‖ ≤ ∑' p, bound (k,p) := by
    have weighted (p : RefGrid) :
        ‖frequency k ^ 2 • weightedPair refDirection V V k p‖ ≤ bound (k,p) := by
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      exact pair k p
    have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) weighted (fibers k)
    have cmp := (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum weighted (fibers k))
    have a : Summable fun p => ‖V p‖ := by simpa using data.rapid 0
    rw [((convolution_bound refDirection V V ref_direction_unit a a).1 k).tsum_const_smul,
      norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at cmp
    rw [flux_norm]
    exact cmp
  have sum := Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)) perMode outer
  refine ⟨sum, (sum.tsum_le_tsum perMode outer).trans_eq ?_⟩
  rw [← hb.tsum_prod, ← total]
  exact index.tsum_eq (secondPair V)

end PeriodicFlow
