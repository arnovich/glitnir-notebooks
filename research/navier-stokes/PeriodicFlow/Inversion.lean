import PeriodicFlow.Initial
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Fourier inversion for smooth physical velocity data on the 2π torus.
Scale to the unit torus, use spatial-average coefficients, and reconstruct
each velocity component by the uniformly summable Fourier series. -/

noncomputable section
namespace PeriodicFlow

open MeasureTheory Set UnitAddTorus Topology
open scoped Pointwise

private abbrev Torus := UnitAddTorus (Fin 3)

private def wrap : C(Place, Torus) where
  toFun x := fun j => (x j : UnitAddCircle)
  continuous_toFun := continuous_pi fun j =>
    QuotientAddGroup.continuous_mk.comp (continuous_apply j)

private theorem wrap_quotient : IsQuotientMap wrap := by
  let f : Fin 3 → ℝ → UnitAddCircle := fun _ x => x
  have o (j : Fin 3) : IsOpenMap (f j) := QuotientAddGroup.isOpenMap_coe
  have s (j : Fin 3) : Function.Surjective (f j) := QuotientAddGroup.mk_surjective
  exact (IsOpenMap.piMap o (Filter.Eventually.of_forall s)).isQuotientMap
    wrap.continuous (Function.Surjective.piMap s)

private theorem unit_component {w : Wind} (hw : SmoothWind w) (j : Fin 3) :
    ∃ f : C(Torus, ℂ), ∀ y : Place, f (wrap y) = w ((2 * Real.pi) • y) j := by
  let g : C(Place, ℂ) := ⟨fun y => w ((2 * Real.pi) • y) j,
    (EuclideanSpace.proj j).continuous.comp
      (hw.smooth.continuous.comp (show Continuous (fun x : Place => (2 * Real.pi) • x) by fun_prop))⟩
  have h : Function.FactorsThrough g wrap := by
    intro x y he
    have H (i : Fin 3) : ∃ n : ℤ, n • (1:ℝ) = y i - x i := by
      rw [← AddCircle.coe_eq_zero_iff, AddCircle.coe_sub, sub_eq_zero]
      exact congrFun he.symm i
    choose m hm using H
    have e : y = x + (fun i => (m i : ℝ)) := by
      funext i
      simpa [zsmul_eq_mul] using (eq_add_of_sub_eq' (hm i).symm)
    change w ((2 * Real.pi) • x) j = w ((2 * Real.pi) • y) j
    rw [e, smul_add, hw.periodic _ m]
  exact ⟨wrap_quotient.lift g h, fun y => DFunLike.congr_fun (wrap_quotient.lift_comp g h) y⟩

private theorem unit_wave (k : RefGrid) (y : Place) :
    mFourier k (wrap y) = refCharacter k ((2 * Real.pi) • y) := by
  change (∏ j, fourier (k j) (y j : UnitAddCircle)) = _
  simp_rw [fourier_coe_apply]
  rw [refCharacter, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

private theorem scaled_cube : (2 * Real.pi) • Icc (0:Place) 1 = cell 0 := by
  have h := Real.two_pi_pos
  ext x
  rw [mem_smul_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    constructor
    · exact fun i => mul_nonneg h.le (hy.1 i)
    intro i
    change 2 * Real.pi * y i ≤ 0 + 2 * Real.pi
    rw [zero_add]
    exact mul_le_of_le_one_right h.le (hy.2 i)
  intro hx
  refine ⟨(2 * Real.pi)⁻¹ • x, ⟨fun i => mul_nonneg (inv_nonneg.mpr h.le) (hx.1 i), ?_⟩,
    smul_inv_smul₀ h.ne' x⟩
  intro i
  change (2 * Real.pi)⁻¹ * x i ≤ 1
  rw [inv_mul_le_iff₀ h, mul_one]
  simpa only [Pi.zero_apply, zero_add] using hx.2 i

private theorem scale_average (g : Place → ℂ) :
    (∫ y in {y : Place | ∀ i, y i ∈ Ioc (0:ℝ) 1}, g ((2 * Real.pi) • y)) =
      ((2 * Real.pi) ^ 3 : ℝ)⁻¹ • ∫ x in cell 0, g x := by
  have hset : {y : Place | ∀ i, y i ∈ Ioc (0:ℝ) 1} =ᵐ[volume] Icc (0:Place) 1 := by
    rw [volume_pi]
    have e : {y : Place | ∀ i, y i ∈ Ioc (0:ℝ) 1} =
        univ.pi (fun i : Fin 3 => Ioc ((0:Place) i) ((1:Place) i)) := by
      ext y
      exact mem_univ_pi.symm
    rw [e]
    exact Measure.univ_pi_Ioc_ae_eq_Icc
  rw [setIntegral_congr_set hset,
    Measure.setIntegral_comp_smul_of_pos volume g _ Real.two_pi_pos, scaled_cube,
    Module.finrank_pi, Fintype.card_fin]

private theorem coefficient_coordinate {w : Wind} (hw : SmoothWind w) (j : Fin 3)
    {f : C(Torus, ℂ)} (he : ∀ y : Place, f (wrap y) = w ((2 * Real.pi) • y) j)
    (k : RefGrid) : mFourierCoeff f k = coefficient w k j := by
  let L : RefSpace →L[ℂ] ℂ := EuclideanSpace.proj j
  let g := fun x => refCharacter (-k) x • w x
  have hc : Continuous (refCharacter (-k)) := by unfold refCharacter; fun_prop
  have hg : IntegrableOn g (cell 0) :=
    (hc.smul hw.smooth.continuous).continuousOn.integrableOn_compact isCompact_Icc
  change _ = L (((2 * Real.pi) ^ 3 : ℝ)⁻¹ • ∫ x in cell 0, g x)
  rw [mFourierCoeff_eq_integral f k (0:Place), L.map_smul_of_tower,
    ← L.integral_comp_comm hg, ← scale_average (fun x => L (g x))]
  simp only [Pi.zero_apply, zero_add]
  apply setIntegral_congr_fun (MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc))
  intro y _
  change mFourier (-k) (wrap y) • f (wrap y) = L (g ((2 * Real.pi) • y))
  rw [unit_wave, he]
  rfl

/-- Smooth periodic data equal their Fourier series at every point. -/
theorem coefficient_inversion {w : Wind} (hw : SmoothWind w)
    (hs : Summable fun k => ‖coefficient w k‖) : field (coefficient w) = w := by
  funext x
  apply PiLp.ext
  intro j
  obtain ⟨f, he⟩ := unit_component hw j
  let L : RefSpace →L[ℂ] ℂ := EuclideanSpace.proj j
  have coeff : mFourierCoeff f = fun k => L (coefficient w k) :=
    funext (coefficient_coordinate hw j he)
  have summable : Summable (mFourierCoeff f) := coeff.symm ▸ L.summable hs.of_norm
  let y := (2 * Real.pi)⁻¹ • x
  have xy : (2 * Real.pi) • y = x := smul_inv_smul₀ Real.two_pi_pos.ne' x
  have h := hasSum_mFourier_series_apply_of_summable summable (wrap y)
  rw [he y, xy] at h
  have hv : Summable fun k => refCharacter k x • coefficient w k := by
    refine hs.of_norm_bounded fun k => ?_
    rw [norm_smul, character_norm, one_mul]
  change L (∑' k, refCharacter k x • coefficient w k) = _
  rw [L.map_tsum hv, ← h.tsum_eq]
  apply tsum_congr
  intro k
  rw [L.map_smul, unit_wave k y, xy, coeff]
  exact mul_comm _ _

end PeriodicFlow
