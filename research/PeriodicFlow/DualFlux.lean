import PeriodicFlow.DualBudget
import PeriodicFlow.DualHeat

/-! Quadratic residual and perturbation estimates for the two-shell heat reference. -/

namespace PeriodicFlow

variable {a b : Spectrum} {L H A B C : ℝ}

/-- The two cross terms are equal after reindexing all pairs that give the same output. -/
theorem dual_bilinear_comm (a b : Spectrum) :
    bilinear refDirection b a = bilinear refDirection a b := by
  funext k
  unfold bilinear
  rw [← (Equiv.subLeft k).tsum_eq (weightedPair refDirection b a k)]
  apply tsum_congr
  intro p
  simp only [weightedPair, Equiv.subLeft_apply, sub_sub_cancel]
  rw [add_comm]

theorem pair_heat (r t : ℝ) (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k => ‖b k‖) (s : ℝ) :
    mass (bilinear refDirection (heat a (r * s)) (heat b (t * s))) =
      Real.exp (-(r + t) * s) * mass (bilinear refDirection a b) := by
  have eq (k p : RefGrid) : weightedPair refDirection (heat a (r * s)) (heat b (t * s)) k p =
      Real.exp (-(r + t) * s) • weightedPair refDirection a b k p := by
    by_cases hk : k = 0
    · simp [weightedPair, hk]
    rw [show -(r + t) * s = -(r * s) + -(t * s) by ring, Real.exp_add, mul_smul]
    simp only [weightedPair, hk, ↓reduceIte, heat, leray, ← Complex.coe_smul, inner_smul_right,
      mul_smul, smul_add, smul_sub]
    module
  have he (k : RefGrid) : bilinear refDirection (heat a (r * s)) (heat b (t * s)) k =
      Real.exp (-(r + t) * s) • bilinear refDirection a b k := by
    unfold bilinear
    simp_rw [eq]
    exact ((convolution_bound refDirection a b ref_direction_unit ha hb).1 k).tsum_const_smul _
  simp only [mass, he, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, tsum_mul_left]

private theorem expand_mass (ha : Summable fun k => ‖a k‖)
    (hb : Summable fun k => ‖b k‖) :
    mass (bilinear refDirection (a + b) (a + b)) ≤
      mass (bilinear refDirection a a) + 2 * mass (bilinear refDirection a b) +
        mass (bilinear refDirection b b) := by
  rw [bilinear_add_left _ _ _ _ ref_direction_unit ha hb (mass_add _ _ ha hb).1,
    bilinear_add_right _ _ _ _ ref_direction_unit ha ha hb,
    bilinear_add_right _ _ _ _ ref_direction_unit hb ha hb, dual_bilinear_comm a b]
  have aa := (convolution_bound refDirection a a ref_direction_unit ha ha).2.1
  have ab := (convolution_bound refDirection a b ref_direction_unit ha hb).2.1
  have bb := (convolution_bound refDirection b b ref_direction_unit hb hb).2.1
  have x := mass_add (bilinear refDirection a a) (bilinear refDirection a b) aa ab
  have y := mass_add (bilinear refDirection a b) (bilinear refDirection b b) ab bb
  refine (mass_add _ _ x.1 y.1).2.trans ((add_le_add x.2 y.2).trans_eq ?_)
  ring

theorem dual_residual (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    (maa : mass (bilinear refDirection a a) ≤ A)
    (mab : 2 * mass (bilinear refDirection a b) ≤ B)
    (mbb : mass (bilinear refDirection b b) ≤ C) (s : ℝ) :
    mass (bilinear refDirection (dualHeat a b s) (dualHeat a b s)) ≤ dualForce A B C s := by
  refine (expand_mass (heat_mass a s ha).1 (heat_mass b (4 * s) hb).1).trans ?_
  have cross := pair_heat 1 4 ha hb s
  rw [one_mul, show (1 : ℝ) + 4 = 5 by norm_num] at cross
  rw [heat_bilinear refDirection a ref_direction_unit ha,
    heat_bilinear refDirection b ref_direction_unit hb, cross,
    show -2 * (4 * s) = -8 * s by ring, dualForce]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right maa (Real.exp_pos _).le
  · rw [mul_left_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right mab (Real.exp_pos _).le
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right mbb (Real.exp_pos _).le

theorem dual_flux_bound (ha : Summable fun k => ‖a k‖) (hb : Summable fun k => ‖b k‖)
    (ml : mass a ≤ L) (mh : mass b ≤ H)
    (maa : mass (bilinear refDirection a a) ≤ A)
    (mab : 2 * mass (bilinear refDirection a b) ≤ B)
    (mbb : mass (bilinear refDirection b b) ≤ C)
    (s : ℝ) (z : Spectrum) (hz : Summable fun k => ‖z k‖)
    (hd : Summable fun k => frequency k ^ 2 * ‖z k‖) :
    mass (flux refDirection (dualHeat a b s + velocity frequency z)) ≤
      dualForce A B C s + dualSize L H s * Real.sqrt (mass z * drag frequency z) +
        mass z / 2 * drag frequency z := by
  obtain ⟨hl, el⟩ := heat_mass a s ha
  obtain ⟨hh, eh⟩ := heat_mass b (4 * s) hb
  obtain ⟨hv, hv'⟩ := mass_add _ _ hl hh
  have bound : mass (dualHeat a b s) ≤ dualSize L H s := by
    refine hv'.trans ?_
    rw [el, eh, mul_comm (Real.exp _), mul_comm (Real.exp _), dualSize, neg_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ml (Real.exp_pos _).le)
      (mul_le_mul_of_nonneg_right mh (Real.exp_pos _).le)
  obtain ⟨hvel, hi⟩ := interpolate_modes frequency z frequency_nonneg hz hd
  refine (flux_add_bound refDirection _ _ ref_direction_unit hv hvel).trans
    (add_le_add (add_le_add (dual_residual ha hb maa mab mbb s) ?_) ?_)
  · exact mul_le_mul bound hi (mass_nonneg _) ((mass_nonneg _).trans bound)
  · have h := pow_le_pow_left₀ (mass_nonneg _) hi 2
    rw [Real.sq_sqrt (mul_nonneg (mass_nonneg _) (drag_nonneg _ _))] at h
    linarith only [h]

end PeriodicFlow
