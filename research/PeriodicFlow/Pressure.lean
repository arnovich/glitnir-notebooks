import PeriodicFlow.Transport
import PeriodicFlow.Reality

/-! Recover the mean-zero pressure from the longitudinal part of convection.
We first sum the ordered products, then prove equality with the symmetrized
projection used by the evolution equation. -/
noncomputable section
namespace PeriodicFlow
open scoped InnerProductSpace

/-- Pressure gauge fixed by the convention that the inverse of zero is zero. -/
def pressureMode (a : RefGrid → RefSpace) (k : RefGrid) : ℂ :=
  Complex.I * (frequency k : ℂ)⁻¹ * ⟪refDirection k, transport a k⟫_ℂ

theorem pressure_mean (a : RefGrid → RefSpace) : pressureMode a 0 = 0 := by
  simp [pressureMode, frequency_zero]

theorem pressure_mode_gradient (a : RefGrid → RefSpace) (k : RefGrid) :
    (Complex.I * pressureMode a k) • refVector k =
      -(⟪refDirection k, transport a k⟫_ℂ • refDirection k) := by
  rw [pressureMode, ← mul_assoc, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_mul,
    neg_smul, mul_comm, mul_smul]
  unfold frequency
  rw [← Complex.ofReal_inv]
  change -(⟪refDirection k, transport a k⟫_ℂ •
    ((RCLike.ofReal ‖refVector k‖⁻¹ : ℂ) • refVector k)) = _
  rw [← RCLike.real_smul_eq_coe_smul]
  rfl

/-- Product of two input coefficients contracted against the output direction. -/
def orderedInteraction (a : RefGrid → RefSpace) (k p : RefGrid) : RefSpace :=
  ⟪refDirection k, a p⟫_ℂ • a (k-p)

theorem ordered_coords (a : RefGrid → RefSpace) (k p : RefGrid) :
    orderedInteraction a k p = ∑ j, refDirection k j • (a p j • a (k-p)) := by
  rw [orderedInteraction, PiLp.inner_apply, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [RCLike.inner_apply, ref_conj, mul_comm, mul_smul]

theorem pressure_transport {a : RefGrid → RefSpace}
    (hs : ∀ j k, Summable fun p => a p j • a (k-p)) (k : RefGrid) :
    Summable (orderedInteraction a k) ∧
    transport a k = (Complex.I * (frequency k : ℂ)) • ∑' p, orderedInteraction a k p := by
  let F := fun (j : Fin 3) (p : RefGrid) => refDirection k j • (a p j • a (k-p))
  have hf (j : Fin 3) (_ : j ∈ Finset.univ) : Summable (F j) :=
    (hs j k).const_smul _
  have ho : orderedInteraction a k = fun p => ∑ j, F j p := funext (ordered_coords a k)
  rw [ho]
  refine ⟨summable_sum hf, ?_⟩
  rw [Summable.tsum_finsetSum hf, Finset.smul_sum, transport]
  apply Finset.sum_congr rfl
  intro j _
  have hdir : (frequency k : ℂ) * refDirection k j = (k j : ℂ) := by
    by_cases hz : k = 0
    · simp [hz, frequency_zero]
    have hn : ‖refVector k‖ ≠ 0 := mt (ref_length_zero k).mp hz
    have hh : ‖refVector k‖ • refDirection k = refVector k := by
      rw [refDirection, smul_smul, mul_inv_cancel₀ hn, one_smul]
    have e := congrArg (fun z : RefSpace => z j) hh
    simpa [PiLp.smul_apply, Complex.real_smul, frequency, refVector] using e
  unfold F productMode
  rw [(hs j k).tsum_const_smul, smul_smul, mul_assoc, hdir]

/-- Linear form of the pressure projection, used to commute with the convergent sum. -/
def projectAt (k : RefGrid) : RefSpace →L[ℂ] RefSpace :=
  ContinuousLinearMap.id ℂ RefSpace -
    (innerSL ℂ (refDirection k)).smulRight (refDirection k)

theorem projectAt_eq (k : RefGrid) (z : RefSpace) :
    projectAt k z = leray (refDirection k) z := rfl

theorem pressure_orders (a : RefGrid → RefSpace) (k : RefGrid) (hk : k ≠ 0)
    (hs : Summable (orderedInteraction a k)) :
    bilinear refDirection a a k = projectAt k (∑' p, orderedInteraction a k p) := by
  let f := fun p => projectAt k (orderedInteraction a k p)
  have hf : Summable f := (projectAt k).summable hs
  have hg : Summable (f ∘ Equiv.subLeft k) := (Equiv.subLeft k).summable_iff.mpr hf
  have hw (p : RefGrid) : weightedPair refDirection a a k p =
      (1/2:ℂ) • (f p + (f ∘ Equiv.subLeft k) p) := by
    simp only [weightedPair, hk, ↓reduceIte, f, Function.comp_apply, Equiv.subLeft_apply,
      orderedInteraction, sub_sub_cancel, map_smul, projectAt_eq]
  unfold bilinear
  simp_rw [hw]
  rw [(hf.add hg).tsum_const_smul, hf.tsum_add hg, ContinuousLinearMap.map_tsum _ hs]
  change (1/2:ℂ) • ((∑' p, f p) + ∑' p, f (Equiv.subLeft k p)) = ∑' p, f p
  rw [(Equiv.subLeft k).tsum_eq f, ← two_smul ℂ, smul_smul]
  norm_num

/-- The factor |k| restores the derivative removed in the normalized equation. -/
theorem pressure_projected {a : RefGrid → RefSpace}
    (hs : ∀ j k, Summable fun p => a p j • a (k-p)) (k : RefGrid) :
    velocity frequency (flux refDirection a) k = -projectAt k (transport a k) := by
  by_cases hk : k = 0
  · simp [velocity, hk, frequency_zero, transport]
  obtain ⟨hsum, ht⟩ := pressure_transport hs k
  rw [velocity, flux, pressure_orders a k hk hsum, ht, map_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, RCLike.ofReal_eq_complex_ofReal,
    mul_neg, mul_comm, neg_smul]

theorem pressure_estimate (a : RefGrid → RefSpace) (k : RefGrid) :
    ‖pressureMode a k‖ ≤ ‖transport a k‖ ∧
    ‖(Complex.I * pressureMode a k) • refVector k‖ ≤ ‖transport a k‖ := by
  by_cases hk : k = 0
  · simp [hk, pressure_mean]
  have fd := ref_direction_unit k hk
  have bound : ‖⟪refDirection k, transport a k⟫_ℂ‖ ≤ ‖transport a k‖ := by
    simpa only [fd, one_mul] using norm_inner_le_norm (𝕜 := ℂ) (refDirection k) (transport a k)
  constructor
  · rw [pressureMode, norm_mul, norm_mul, Complex.norm_I, one_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (frequency_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (lattice_gap k hk))).trans
      bound
  · rw [pressure_mode_gradient, norm_neg, norm_smul, fd, mul_one]
    exact bound

open scoped ComplexConjugate

theorem product_reality {a : RefGrid → RefSpace} (ha : Rapid frequency a) (hr : RealCoeffs a)
    (j : Fin 3) : RealCoeffs (productMode a j) := by
  intro k i
  let L : RefSpace →L[ℂ] ℂ := PiLp.proj 2 (fun _ : Fin 3 => ℂ) i
  change L (∑' p, a p j • a (-k-p)) = conj (L (∑' p, a p j • a (k-p)))
  rw [L.map_tsum (product_summable ha j (-k)), L.map_tsum (product_summable ha j k),
    ← (Equiv.neg RefGrid).tsum_eq, Complex.conj_tsum]
  apply tsum_congr
  intro p
  have he : -k - -p = -(k-p) := by abel
  simp only [L, Equiv.neg_apply, he, PiLp.proj_apply, PiLp.smul_apply,
    smul_eq_mul, hr p j, hr (k-p) i, map_mul]

theorem transport_reality {a : RefGrid → RefSpace} (ha : Rapid frequency a) (hr : RealCoeffs a) :
    RealCoeffs (transport a) := by
  intro k i
  simp only [transport, WithLp.ofLp_sum, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [product_reality ha hr j k i]

theorem pressure_reality {a : RefGrid → RefSpace} (ha : Rapid frequency a) (hr : RealCoeffs a)
    (k : RefGrid) : pressureMode a (-k) = conj (pressureMode a k) := by
  have hv : refVector (-k) = -refVector k := by ext j; simp [refVector]
  have hn : refDirection (-k) = -refDirection k := by
    rw [refDirection, hv, norm_neg, smul_neg, refDirection]
  have hi : ⟪refDirection (-k), transport a (-k)⟫_ℂ =
      -conj ⟪refDirection k, transport a k⟫_ℂ := by
    simp [hn, PiLp.inner_apply, RCLike.inner_apply, transport_reality ha hr k, ref_conj]
  rw [pressureMode, pressureMode, hi]
  simp [frequency, hv]

theorem pressure_identity {a : RefGrid → RefSpace} (ha : Rapid frequency a) (k : RefGrid) :
    velocity frequency (flux refDirection a) k + transport a k +
      (Complex.I * pressureMode a k) • refVector k = 0 := by
  rw [pressure_projected (product_summable ha), pressure_mode_gradient, projectAt_eq, leray]
  abel

theorem pressure_rapid {a : RefGrid → RefSpace} (ha : Rapid frequency a) :
    Rapid frequency (pressureMode a) := by
  intro j
  exact Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (frequency_nonneg k) _) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left (pressure_estimate a k).1
      (pow_nonneg (frequency_nonneg k) _)) (transport_rapid ha j)

theorem pressure_gradient_rapid {a : RefGrid → RefSpace} (ha : Rapid frequency a) :
    Rapid frequency (fun k => (Complex.I * pressureMode a k) • refVector k) := by
  intro j
  exact Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (frequency_nonneg k) _) (norm_nonneg _))
    (fun k => mul_le_mul_of_nonneg_left (pressure_estimate a k).2
      (pow_nonneg (frequency_nonneg k) _)) (transport_rapid ha j)

end PeriodicFlow
