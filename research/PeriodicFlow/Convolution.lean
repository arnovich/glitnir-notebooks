import PeriodicFlow.Symmetry
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Sum the normalized bilinear multiplier over all input pairs, with no truncation
of output modes. The Fourier equation still has to identify the multiplier. -/

noncomputable section
namespace PeriodicFlow

open scoped InnerProductSpace

variable {G E : Type*} [AddCommGroup G] [DecidableEq G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- At nonzero output k the factor i |k| has already been removed. -/
def weightedPair (n a b : G → E) (k p : G) : E :=
  if k = 0 then 0 else
    (1 / 2 : ℂ) • (⟪n k, a p⟫_ℂ • leray (n k) (b (k - p)) +
      ⟪n k, b (k - p)⟫_ℂ • leray (n k) (a p))

/-- Enumerate each ordered input pair once via its output and first input. -/
private def inputs (G : Type*) [AddCommGroup G] : G × G ≃ G × G where
  toFun z := (z.2, z.1 - z.2)
  invFun z := (z.1 + z.2, z.1)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

/-- Absolute input summability gives genuine sums in each fiber and across outputs. -/
theorem convolution_bound [CompleteSpace E] (n a b : G → E) (hn : ∀ k ≠ 0, ‖n k‖ = 1)
    (ha : Summable fun p => ‖a p‖) (hb : Summable fun r => ‖b r‖) :
    (∀ k, Summable (weightedPair n a b k)) ∧
    (Summable fun k => ‖∑' p, weightedPair n a b k p‖) ∧
    (∑' k, ‖∑' p, weightedPair n a b k p‖) ≤
      (∑' p, ‖a p‖) * (∑' r, ‖b r‖) / 2 := by
  let f : G × G → ℝ := fun z => ‖a z.1‖ * ‖b z.2‖
  let g : G × G → ℝ := fun z => f (inputs G z) / 2
  have hf : Summable f := ha.mul_of_nonneg hb (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hg : Summable g := ((inputs G).summable_iff.mpr hf).div_const 2
  have hg0 : 0 ≤ g := fun z => div_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)
  obtain ⟨fibers, outer⟩ := (summable_prod_of_nonneg hg0).mp hg
  have pairBound (k p : G) : ‖weightedPair n a b k p‖ ≤ g (k, p) := by
    by_cases h : k = 0
    · rw [weightedPair, ite_eq_left h, norm_zero]
      exact hg0 _
    · rw [weightedPair, ite_eq_right h]
      exact leray_average (hn k h) (a p) (b (k - p))
  have perMode (k : G) : ‖∑' p, weightedPair n a b k p‖ ≤ ∑' p, g (k, p) := by
    have hs := Summable.of_nonneg_of_le (fun p => norm_nonneg _) (pairBound k) (fibers k)
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (pairBound k) (fibers k))
  have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg _) perMode outer
  refine ⟨fun k => (fibers k).of_norm_bounded (pairBound k), hs, ?_⟩
  refine (hs.tsum_le_tsum perMode outer).trans_eq ?_
  rw [← hg.tsum_prod, ha.tsum_mul_tsum hb hf]
  unfold g
  rw [tsum_div_const, (inputs G).tsum_eq f]

end PeriodicFlow
