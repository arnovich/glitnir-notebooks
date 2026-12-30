import PeriodicFlow.LogSymmetry

/-! Polynomial moments of the normalized flux. Paying twice for the
full output lets us track both the retained state and any projection
of its forcing. The absorbing estimate only uses a velocity mass cap. -/
noncomputable section
namespace PeriodicFlow

def peakMoment (p : ℕ) (V : Spectrum) := ∑' k, frequency k ^ p * ‖V k‖

def peakFactor (p : ℕ) : ℝ := (2 * 2^(p-1))^(p+1)

theorem peak_moment_nonneg (p : ℕ) (V : Spectrum) : 0 ≤ peakMoment p V :=
  tsum_nonneg fun k => mul_nonneg (pow_nonneg (frequency_nonneg k) _) (norm_nonneg _)

set_option maxHeartbeats 600000 in
private theorem peak_convolution {V : Spectrum} (data : PhysicalData V) (p : ℕ) :
    (Summable fun k => frequency k ^ p * ‖flux refDirection V k‖) ∧
      peakMoment p (flux refDirection V) ≤ 2^(p-1) * (mass V * peakMoment p V) := by
  let c := (2:ℝ)^(p-1)
  have hc : 0 ≤ c := by unfold c; positivity
  let x := fun k => frequency k ^ p * ‖V k‖
  let f : RefGrid × RefGrid → ℝ := fun z => x z.1 * ‖V z.2‖
  let g : RefGrid × RefGrid → ℝ := fun z => ‖V z.1‖ * x z.2
  let index := (Equiv.prodComm RefGrid RefGrid).trans
    ((Equiv.refl RefGrid).prodShear Equiv.subRight)
  let bound := fun z => c * (f (index z) + g (index z)) / 2
  have a : Summable fun k => ‖V k‖ := by simpa using data.rapid 0
  have b : Summable x := data.rapid p
  have nx (k : RefGrid) : 0 ≤ x k :=
    mul_nonneg (pow_nonneg (frequency_nonneg k) _) (norm_nonneg _)
  have sf : Summable f := b.mul_of_nonneg a nx (fun _ => norm_nonneg _)
  have sg : Summable g := a.mul_of_nonneg b (fun _ => norm_nonneg _) nx
  have hb : Summable bound :=
    ((index.summable_iff.mpr (sf.add sg)).mul_left c).div_const 2
  have nn : 0 ≤ bound := fun _ => div_nonneg
    (mul_nonneg hc (add_nonneg (mul_nonneg (nx _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (nx _)))) (by norm_num)
  obtain ⟨fibers, outer⟩ := (summable_prod_of_nonneg nn).mp hb
  have pair (k q : RefGrid) :
      ‖frequency k ^ p • weightedPair refDirection V V k q‖ ≤ bound (k,q) := by
    by_cases zero : k = 0
    · rw [weightedPair, ite_eq_left zero, smul_zero, norm_zero]
      exact nn _
    have rk := (pow_le_pow_left₀ (frequency_nonneg k) (ref_length_add k q) p).trans
      (add_pow_le (frequency_nonneg q) (frequency_nonneg (k-q)) p)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (frequency_nonneg k) _),
      weightedPair, ite_eq_right zero]
    refine (mul_le_mul rk (leray_average (ref_direction_unit k zero) _ _) (norm_nonneg _)
      (mul_nonneg hc (add_nonneg (pow_nonneg (frequency_nonneg _) _)
        (pow_nonneg (frequency_nonneg _) _)))).trans_eq ?_
    change _ = c * (x q * ‖V (k-q)‖ + ‖V q‖ * x (k-q)) / 2
    unfold c x
    ring
  have perMode (k : RefGrid) :
      frequency k ^ p * ‖flux refDirection V k‖ ≤ ∑' q, bound (k,q) := by
    have h := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (pair k) (fibers k)
    have cmp := (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum (pair k) (fibers k))
    rw [((convolution_bound refDirection V V ref_direction_unit a a).1 k).tsum_const_smul,
      norm_smul, Real.norm_of_nonneg (pow_nonneg (frequency_nonneg k) p)] at cmp
    rw [flux_norm]
    exact cmp
  have sum := Summable.of_nonneg_of_le (fun k =>
    mul_nonneg (pow_nonneg (frequency_nonneg k) _) (norm_nonneg _)) perMode outer
  refine ⟨sum, (sum.tsum_le_tsum perMode outer).trans_eq ?_⟩
  have left : (∑' z, f z) = peakMoment p V * mass V := (b.tsum_mul_tsum a sf).symm
  have right : (∑' z, g z) = mass V * peakMoment p V := (a.tsum_mul_tsum b sg).symm
  rw [← hb.tsum_prod]
  unfold bound
  rw [tsum_div_const, tsum_mul_left, index.tsum_eq (fun z => f z + g z),
    sf.tsum_add sg, left, right]
  unfold c
  ring

private theorem peak_absorb {V : Spectrum} (data : PhysicalData V) (p : ℕ) {y : ℝ}
    (hy : 0 ≤ y) :
    y * peakMoment p V ≤ peakMoment (p+1) V + y^(p+1) * mass V := by
  have a : Summable fun k => ‖V k‖ := by simpa using data.rapid 0
  unfold peakMoment mass
  rw [← tsum_mul_left, ← tsum_mul_left, ← (data.rapid (p+1)).tsum_add (a.mul_left _)]
  refine ((data.rapid p).mul_left y).tsum_le_tsum (fun k => ?_)
    ((data.rapid (p+1)).add (a.mul_left _))
  simp only [← mul_assoc, ← add_mul, pow_succ']
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_total y (frequency k) with small|large
  · exact (mul_le_mul_of_nonneg_right small (pow_nonneg (frequency_nonneg _) _)).trans
      (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frequency_nonneg _) large p) hy).trans
    (le_add_of_nonneg_left (mul_nonneg (frequency_nonneg _)
      (pow_nonneg (frequency_nonneg _) _)))

/-- The order-p flux can be paid twice from one order-(p+1) moment
and a multiple of the squared velocity mass. -/
theorem peak_flux {V : Spectrum} (data : PhysicalData V) (p : ℕ) {L : ℝ} (cap : mass V ≤ L) :
    (Summable fun k => frequency k ^ p * ‖flux refDirection V k‖) ∧
      2 * peakMoment p (flux refDirection V) ≤
        peakMoment (p+1) V + peakFactor p * L^p * mass V ^ 2 := by
  obtain ⟨sum,bound⟩ := peak_convolution data p
  have nn := mass_nonneg V
  have hy : 0 ≤ 2 * 2^(p-1) * mass V := by positivity
  have absorb := peak_absorb data p hy
  refine ⟨sum, (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ) ≤ 2)).trans ?_⟩
  rw [← mul_assoc, ← mul_assoc]
  refine absorb.trans (add_le_add le_rfl ?_)
  rw [mul_pow, pow_succ (mass V), peakFactor]
  have high := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn cap p)
    (show 0 ≤ (2 * 2^(p-1))^(p+1) * mass V ^ 2 by positivity)
  linarith only [high]

end PeriodicFlow
