import PeriodicFlow.Convolution
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Move the output frequency weight onto the two inputs of the bilinear multiplier.
Each ordered term costs half the product of the zeroth and first moments. -/
namespace PeriodicFlow

variable {G E : Type*} [AddCommGroup G] [DecidableEq G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

set_option maxHeartbeats 500000 in
/-- A nonnegative subadditive frequency weight gives an absolutely summable
unnormalized output over all modes, with no factor lost to symmetrization. -/
theorem moment_bound (n a : G → E) (r : G → ℝ)
    (hn : ∀ k ≠ 0, ‖n k‖ = 1) (hr : ∀ k, 0 ≤ r k) (hadd : ∀ k p, r k ≤ r p + r (k - p))
    (ha : Summable fun p => ‖a p‖) (hy : Summable fun p => r p * ‖a p‖) :
    (Summable fun k => r k * ‖∑' p, weightedPair n a a k p‖) ∧
    (∑' k, r k * ‖∑' p, weightedPair n a a k p‖) ≤
      (∑' p, ‖a p‖) * (∑' p, r p * ‖a p‖) := by
  let index := (Equiv.prodComm G G).trans ((Equiv.refl G).prodShear Equiv.subRight)
  let f : G × G → ℝ := fun z => r z.1 * ‖a z.1‖ * ‖a z.2‖
  let g : G × G → ℝ := fun z => ‖a z.1‖ * (r z.2 * ‖a z.2‖)
  let bound : G × G → ℝ := fun z => (f (index z) + g (index z)) / 2
  have ha0 : ∀ p, 0 ≤ ‖a p‖ := fun _ => norm_nonneg _
  have hy0 : ∀ p, 0 ≤ r p * ‖a p‖ := fun p => mul_nonneg (hr p) (ha0 p)
  have hf : Summable f := hy.mul_of_nonneg ha hy0 ha0
  have hg : Summable g := ha.mul_of_nonneg hy ha0 hy0
  have hb : Summable bound := (index.summable_iff (f := fun z => f z + g z) |>.mpr (hf.add hg)).div_const 2
  have hb0 : 0 ≤ bound := by
    intro z
    let x := index z
    exact div_nonneg (add_nonneg (mul_nonneg (hy0 x.1) (ha0 x.2))
      (mul_nonneg (ha0 x.1) (hy0 x.2))) (by norm_num)
  obtain ⟨fibers, outer⟩ := (summable_prod_of_nonneg hb0).mp hb
  have weighted (k p : G) : ‖r k • weightedPair n a a k p‖ ≤ bound (k, p) := by
    by_cases h : k = 0
    · rw [weightedPair, ite_eq_left h, smul_zero, norm_zero]
      exact hb0 _
    rw [norm_smul, Real.norm_of_nonneg (hr k), weightedPair, ite_eq_right h]
    refine (mul_le_mul (hadd k p) (leray_average (hn k h) (a p) (a (k - p)))
      (norm_nonneg _) (add_nonneg (hr p) (hr (k - p)))).trans_eq ?_
    change _ = (r p * ‖a p‖ * ‖a (k - p)‖ + ‖a p‖ * (r (k - p) * ‖a (k - p)‖)) / 2
    ring
  have perMode (k : G) : r k * ‖∑' p, weightedPair n a a k p‖ ≤ ∑' p, bound (k, p) := by
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (weighted k) (fibers k)
    have h := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (weighted k) (fibers k))
    rwa [((convolution_bound n a a hn ha ha).1 k).tsum_const_smul, norm_smul,
      Real.norm_of_nonneg (hr k)] at h
  have hs := Summable.of_nonneg_of_le (fun k => mul_nonneg (hr k) (norm_nonneg _)) perMode outer
  refine ⟨hs, (hs.tsum_le_tsum perMode outer).trans_eq ?_⟩
  rw [← hb.tsum_prod]
  unfold bound
  rw [tsum_div_const, index.tsum_eq (fun z => f z + g z), hf.tsum_add hg]
  have h₁ : ∑' z, f z = (∑' p, r p * ‖a p‖) * (∑' p, ‖a p‖) := (hy.tsum_mul_tsum ha hf).symm
  have h₂ : ∑' z, g z = (∑' p, ‖a p‖) * (∑' p, r p * ‖a p‖) := (ha.tsum_mul_tsum hy hg).symm
  rw [h₁, h₂, mul_comm (∑' p, r p * ‖a p‖), add_self_div_two]

end PeriodicFlow
