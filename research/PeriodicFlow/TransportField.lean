import PeriodicFlow.Transport

/-! Reconstruction of each component times the velocity and of the physical
divergence of the tensor product. Reindexing uses the entire lattice. -/
namespace PeriodicFlow

variable {a : RefGrid → RefSpace}

private theorem character_add (p q : RefGrid) (x : Fin 3 → ℝ) :
    refCharacter (p + q) x = refCharacter p x * refCharacter q x := by
  simp only [refCharacter, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib,
    Complex.ofReal_add, Complex.exp_add]

/-- The spatial product agrees with the full convolution of the two series. -/
theorem field_product (ha : Rapid frequency a) (j : Fin 3) (x : Fin 3 → ℝ) :
    field (productMode a j) x = (field a x j) • field a x := by
  let f : RefGrid × RefGrid → RefSpace := fun z =>
    refCharacter z.1 x • (a z.2 j • a (z.1 - z.2))
  have hs : Summable f := by
    apply Summable.of_norm
    simpa only [f, norm_smul, character_norm, one_mul, pow_zero] using product_joint ha j 0
  let index : RefGrid × RefGrid ≃ RefGrid × RefGrid :=
    { toFun := fun z => (z.1 + z.2, z.1)
      invFun := fun z => (z.2, z.1 - z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  have hi := index.summable_iff.mpr hs
  have product : field (productMode a j) x = ∑' z, f z := by
    rw [hs.tsum_prod]
    exact tsum_congr fun k => ((product_summable ha j k).tsum_const_smul _).symm
  have proj : (field a x) j = ∑' k, (refCharacter k x • a k) j :=
    (EuclideanSpace.proj j).map_tsum (rapid_field_sum ha x).summable
  have hc : Summable fun k => (refCharacter k x • a k) j :=
    (rapid_field_sum ha x).summable.mapL (EuclideanSpace.proj j)
  rw [product, ← index.tsum_eq f, proj, ← hc.tsum_smul_const]
  refine hi.tsum_prod.trans ?_
  refine tsum_congr fun p => ?_
  rw [field, ← (rapid_field_sum ha x).summable.tsum_const_smul]
  refine tsum_congr fun q => ?_
  change refCharacter (p + q) x • (a p j • a (p + q - p)) = _
  rw [add_sub_cancel_left, character_add, PiLp.smul_apply, smul_eq_mul, smul_smul,
    smul_smul, mul_right_comm]

/-- Divergence of u ⊗ u is the sum of directional derivatives of uⱼ u. -/
theorem transport_field (ha : Rapid frequency a) (x : Fin 3 → ℝ) :
    field (transport a) x = ∑ j : Fin 3, deriv (fun s : ℝ =>
      field a (x + s • Pi.single j 1) j • field a (x + s • Pi.single j 1)) 0 := by
  let f := fun (j : Fin 3) (k : RefGrid) =>
    refCharacter k x • ((Complex.I * (k j : ℂ)) • productMode a j k)
  have hs (j : Fin 3) (_ : j ∈ Finset.univ) : Summable (f j) :=
    (rapid_field_sum (rapid_partial (product_rapid ha j) j) x).summable
  have eq : field (transport a) x = ∑' k, ∑ j, f j k := by
    refine tsum_congr fun k => ?_
    rw [transport, Finset.smul_sum]
  rw [eq, Summable.tsum_finsetSum hs]
  apply Finset.sum_congr rfl
  intro j _
  simp_rw [← field_product ha j]
  exact (spatial_partial (product_rapid ha j) x j).deriv.symm

end PeriodicFlow
