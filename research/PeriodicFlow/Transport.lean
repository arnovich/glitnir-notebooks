import PeriodicFlow.Differential
import PeriodicFlow.ProductMode

/-! Absolute convergence of the product coefficients and all moments of
the divergence of the velocity tensor. -/

namespace PeriodicFlow

variable {a : RefGrid → RefSpace}

/-- Joint summability before collapsing the convolution at each frequency. -/
theorem product_joint (ha : Rapid frequency a) (j : Fin 3) (m : ℕ) :
    Summable fun z : RefGrid × RefGrid =>
      frequency z.1 ^ m * ‖a z.2 j • a (z.1 - z.2)‖ := by
  let f := fun k => ‖a k‖
  let g := fun k => frequency k ^ m * ‖a k‖
  have hf : Summable f := by simpa only [f, pow_zero, one_mul] using ha 0
  have hg : Summable g := ha m
  have hf0 : 0 ≤ f := fun _ => norm_nonneg _
  have hg0 : 0 ≤ g := fun k =>
    mul_nonneg (pow_nonneg (frequency_nonneg k) _) (norm_nonneg _)
  let index := (Equiv.prodComm RefGrid RefGrid).trans
    ((Equiv.refl RefGrid).prodShear Equiv.subRight)
  let c := (2 : ℝ) ^ (m - 1)
  have hc : 0 ≤ c := by unfold c; positivity
  have mix := (hg.mul_of_nonneg hf hg0 hf0).add (hf.mul_of_nonneg hg hf0 hg0)
  refine Summable.of_nonneg_of_le
    (fun z => mul_nonneg (pow_nonneg (frequency_nonneg z.1) _) (norm_nonneg _))
    ?_ ((index.summable_iff.mpr mix).mul_left c)
  rintro ⟨k,p⟩
  change frequency k ^ m * ‖a p j • a (k-p)‖ ≤ c * (g p * f (k-p) + f p * g (k-p))
  have hk := (pow_le_pow_left₀ (frequency_nonneg k) (ref_length_add k p) m).trans
    (add_pow_le (frequency_nonneg p) (frequency_nonneg (k-p)) m)
  rw [norm_smul]
  refine (mul_le_mul hk (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (a p) j)
    (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg hc (add_nonneg (pow_nonneg (frequency_nonneg p) m)
      (pow_nonneg (frequency_nonneg (k-p)) m)))).trans_eq ?_
  unfold c g f
  ring

theorem product_summable (ha : Rapid frequency a) (j : Fin 3) (k : RefGrid) :
    Summable fun p => a p j • a (k-p) := by
  apply Summable.of_norm
  simpa only [pow_zero, one_mul] using (product_joint ha j 0).prod_factor k

theorem product_rapid (ha : Rapid frequency a) (j : Fin 3) :
    Rapid frequency (productMode a j) := by
  intro m
  have outer := ((summable_prod_of_nonneg (fun z => mul_nonneg
    (pow_nonneg (frequency_nonneg z.1) _) (norm_nonneg _))).mp (product_joint ha j m)).2
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (frequency_nonneg k) _) (norm_nonneg _)) ?_ outer
  intro k
  dsimp only
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (product_summable ha j k).norm)
    (pow_nonneg (frequency_nonneg k) m)

theorem transport_rapid (ha : Rapid frequency a) : Rapid frequency (transport a) := by
  intro m
  have hs := summable_sum (s := Finset.univ) (fun j _ => rapid_partial (product_rapid ha j) j m)
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (frequency_nonneg k) _) (norm_nonneg _)) ?_ hs
  intro k
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (frequency_nonneg k) _)

end PeriodicFlow
