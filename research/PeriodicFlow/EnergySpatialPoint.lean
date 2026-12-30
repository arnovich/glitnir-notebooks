import PeriodicFlow.Classical

/-! A local kinetic energy identity for two classical periodic solutions.
The pressure cancels by incompressibility after summing all three directions. -/

noncomputable section
namespace PeriodicFlow
open scoped ContDiff InnerProductSpace

private def partialD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : Place → E) (j : Fin 3) (x : Place) :=
  deriv (fun s : ℝ => w (x + s • Pi.single j 1)) 0

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Place → E}

private theorem line_deriv (hw : ContDiff ℝ ∞ w) (j : Fin 3) (x : Place) :
    HasDerivAt (fun s : ℝ => w (x + s • Pi.single j 1)) (fderiv ℝ w x (Pi.single j 1)) 0 := by
  have line : HasDerivAt (fun s : ℝ => x + s • Pi.single j 1) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single j (1 : ℝ) : Place)).const_add x
  have h := ((hw.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0 line
  simpa only [zero_smul, add_zero, Function.comp_def] using h

private theorem partialD_deriv (hw : ContDiff ℝ ∞ w) (j : Fin 3) (x : Place) :
    HasDerivAt (fun s : ℝ => w (x + s • Pi.single j 1)) (partialD w j x) 0 := by
  rw [partialD, (line_deriv hw j x).deriv]
  exact line_deriv hw j x

private theorem partialD_smooth (hw : ContDiff ℝ ∞ w) (j : Fin 3) :
    ContDiff ℝ ∞ (partialD w j) := by
  rw [show partialD w j = fun x => fderiv ℝ w x (Pi.single j 1) from
    funext fun x => (line_deriv hw j x).deriv]
  exact (hw.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partialD_periodic (hw : periodicField w) (j : Fin 3) :
    periodicField (partialD w j) := by
  intro x m
  unfold partialD
  congr 1
  funext s
  rw [add_right_comm, hw]

end

variable {u v : Wind} {p q : Scalar}

private def product (u : Wind) (j : Fin 3) : Wind := fun x => u x j • u x

private theorem product_smooth (hu : ContDiff ℝ ∞ u) (j : Fin 3) :
    ContDiff ℝ ∞ (product u j) :=
  (((contDiff_piLp 2).mp hu) j).smul hu

private def momentum (u : Wind) (j : Fin 3) : Wind :=
  fun x => partialD u j x - product u j x

private theorem momentum_smooth (hu : ContDiff ℝ ∞ u) (j : Fin 3) :
    ContDiff ℝ ∞ (momentum u j) :=
  (partialD_smooth hu j).sub (product_smooth hu j)

private theorem momentum_periodic (hu : periodicField u) (j : Fin 3) :
    periodicField (momentum u j) := by
  intro x m
  rw [momentum, partialD_periodic hu j x m, product, hu, momentum, product]

/-- Difference energy travels by diffusion, transport, and pressure work. -/
def energyFlux (u v : Wind) (p q : Scalar) (x : Place) (j : Fin 3) :=
  ⟪u x - v x, momentum u j x - momentum v j x⟫_ℝ - ⟪u x j - v x j, p x - q x⟫_ℝ

theorem energyFlux_smooth (hu : Slice u p) (hv : Slice v q) :
    ContDiff ℝ ∞ (energyFlux u v p q) := by
  apply contDiff_pi.mpr
  intro j
  exact ((hu.smooth.sub hv.smooth).inner ℝ
    ((momentum_smooth hu.smooth j).sub (momentum_smooth hv.smooth j))).sub
      (((((contDiff_piLp 2).mp hu.smooth) j).sub (((contDiff_piLp 2).mp hv.smooth) j)).inner ℝ
        (hu.pressure.sub hv.pressure))

theorem energyFlux_periodic (hu : Slice u p) (hv : Slice v q) :
    periodicField (energyFlux u v p q) := by
  intro x m
  funext j
  simp only [energyFlux, hu.periodic x m, hv.periodic x m, hu.periodicP x m, hv.periodicP x m,
    momentum_periodic hu.periodic j x m, momentum_periodic hv.periodic j x m]

theorem Slice.continuous_rhs (hu : Slice u p) : Continuous (rhs u p) := by
  have lap : Continuous (laplaceField u) :=
    continuous_finsetSum _ (fun j _ => (partialD_smooth (partialD_smooth hu.smooth j) j).continuous)
  have conv : Continuous (convection u) :=
    continuous_finsetSum _ (fun j _ => (partialD_smooth (product_smooth hu.smooth j) j).continuous)
  have grad : ContDiff ℝ ∞ (gradField p) :=
    (contDiff_piLp 2).mpr fun j => partialD_smooth hu.pressure j
  exact (lap.sub conv).sub grad.continuous

private theorem momentum_deriv (hu : ContDiff ℝ ∞ u) (j : Fin 3) (x : Place) :
    HasDerivAt (fun s : ℝ => momentum u j (x + s • Pi.single j 1))
      (partialD (partialD u j) j x - partialD (product u j) j x) 0 :=
  (partialD_deriv (partialD_smooth hu j) j x).sub
    (partialD_deriv (product_smooth hu j) j x)

private theorem component_deriv (hu : ContDiff ℝ ∞ u) (j : Fin 3) (x : Place) :
    HasDerivAt (fun s : ℝ => u (x + s • Pi.single j 1) j) (partialD u j x j) 0 := by
  let L : RefSpace →L[ℝ] ℂ := PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℂ) j
  exact L.hasFDerivAt.comp_hasDerivAt 0 (partialD_deriv hu j x)

private def remainder (u v : Wind) (j : Fin 3) (x : Place) : ℝ :=
  ⟪partialD u j x - partialD v j x, momentum u j x - momentum v j x⟫_ℝ

private theorem energy_flux_deriv (hu : Slice u p) (hv : Slice v q) (j : Fin 3) (x : Place) :
    deriv (fun s : ℝ => energyFlux u v p q (x + s • Pi.single j 1) j) 0 =
      ⟪u x - v x, partialD (partialD u j) j x - partialD (product u j) j x -
        (partialD (partialD v j) j x - partialD (product v j) j x)⟫_ℝ +
      remainder u v j x - (⟪u x j - v x j, partialD p j x - partialD q j x⟫_ℝ +
        ⟪partialD u j x j - partialD v j x j, p x - q x⟫_ℝ) := by
  have du := (partialD_deriv hu.smooth j x).sub (partialD_deriv hv.smooth j x)
  have dm := (momentum_deriv hu.smooth j x).sub (momentum_deriv hv.smooth j x)
  have dc := (component_deriv hu.smooth j x).sub (component_deriv hv.smooth j x)
  have dp := (partialD_deriv hu.pressure j x).sub (partialD_deriv hv.pressure j x)
  have h := ((du.inner ℝ dm).sub (dc.inner ℝ dp)).deriv
  simp only [Pi.sub_apply, zero_smul, add_zero] at h
  exact h

private theorem energy_flux_sum (hu : Slice u p) (hv : Slice v q) (x : Place) :
    (∑ j : Fin 3, deriv (fun s : ℝ => energyFlux u v p q (x + s • Pi.single j 1) j) 0) =
      ⟪u x - v x, rhs u p x - rhs v q x⟫_ℝ + ∑ j : Fin 3, remainder u v j x := by
  have grad : (∑ j : Fin 3, ⟪u x j - v x j, partialD p j x - partialD q j x⟫_ℝ) =
      ⟪u x - v x, gradField p x - gradField q x⟫_ℝ :=
    (PiLp.inner_apply (𝕜 := ℝ) (u x - v x) (gradField p x - gradField q x)).symm
  have cancel : (∑ j : Fin 3, ⟪partialD u j x j - partialD v j x j, p x - q x⟫_ℝ) = 0 := by
    rw [← sum_inner, Finset.sum_sub_distrib]
    change ⟪divField u x - divField v x, p x - q x⟫_ℝ = 0
    rw [hu.div, hv.div, sub_zero, inner_zero_left]
  simp_rw [energy_flux_deriv hu hv]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, grad, cancel,
    add_zero, ← inner_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib]
  change ⟪u x - v x, laplaceField u x - convection u x -
      (laplaceField v x - convection v x)⟫_ℝ + _ - _ = _
  rw [rhs, rhs]
  simp only [inner_sub_right]
  ring

private theorem product_bound (u v : Wind) (j : Fin 3) (x : Place)
    (M : ℝ) (hb : ‖u x‖ + ‖v x‖ ≤ M) :
    ‖product u j x - product v j x‖ ≤ M * ‖u x - v x‖ := by
  have decomp : product u j x - product v j x =
      u x j • (u x - v x) + (u x j - v x j) • v x := by
    rw [product, product, smul_sub, sub_smul]
    abel
  rw [decomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h := add_le_add
    (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u x) j) (norm_nonneg (u x - v x)))
    (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (u x - v x) j) (norm_nonneg (v x)))
  rw [PiLp.sub_apply, mul_comm ‖u x - v x‖ ‖v x‖, ← add_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

private theorem remainder_bound (u v : Wind) (j : Fin 3) (x : Place)
    (M : ℝ) (hb : ‖u x‖ + ‖v x‖ ≤ M) :
    -(M ^ 2 * ‖u x - v x‖ ^ 2) ≤ remainder u v j x := by
  let d := partialD u j x - partialD v j x
  let c := product u j x - product v j x
  have he : remainder u v j x = ‖d‖^2 - ⟪d,c⟫_ℝ := by
    have hm : momentum u j x - momentum v j x = d - c := by
      unfold d c momentum
      abel
    rw [remainder, hm, inner_sub_right, real_inner_self_eq_norm_sq]
  have h := (le_abs_self ⟪d,c⟫_ℝ).trans ((abs_real_inner_le_norm d c).trans
    (mul_le_mul_of_nonneg_left (product_bound u v j x M hb) (norm_nonneg _)))
  rw [he]
  linarith only [h, sq_nonneg (‖d‖ - M * ‖u x - v x‖), sq_nonneg ‖d‖,
    sq_nonneg (M * ‖u x - v x‖)]

theorem energy_spatial_point (hu : Slice u p) (hv : Slice v q) (x : Place)
    (M : ℝ) (hb : ‖u x‖ + ‖v x‖ ≤ M) :
    2 * ⟪u x - v x, rhs u p x - rhs v q x⟫_ℝ ≤
      2 * (∑ j : Fin 3, deriv (fun s : ℝ => energyFlux u v p q (x + s • Pi.single j 1) j) 0)
      + (6 * M ^ 2) * ‖u x - v x‖ ^ 2 := by
  rw [energy_flux_sum hu hv]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => remainder_bound u v j x M hb)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  norm_num at h
  linarith only [h]

end PeriodicFlow
