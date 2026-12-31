module

public import Bridge.Contraction

/-! Transforming the fixed point back to concentration coordinates. -/
@[expose] public section
noncomputable section
namespace Bridge.Input
open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T K : ℝ} {F : ℝ → E → E} {z : ℝ → E} {x₀ : E}

def discounted (hc : ContinuousOn z (Icc 0 T)) (K : ℝ) : C(Icc (0 : ℝ) T, E) :=
  ⟨fun t => Real.exp (-(2*K*t)) • z t,
    (by fun_prop : Continuous (fun t : Icc (0 : ℝ) T => Real.exp (-(2*K*t)))).smul
      hc.domRestrict⟩

theorem discount_cancel (hc : ContinuousOn z (Icc 0 T)) (hT : 0 ≤ T) (K : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 T) : stretch hT K (discounted hc K) t = z t := by
  rw [stretch,projIcc_of_mem hT ht]
  change Real.exp (2*K*t) • Real.exp (-(2*K*t)) • z t = z t
  rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

theorem Uniform.is_fixed (h : Uniform F T K) (hz : Equation F x₀ T z) :
    Function.IsFixedPt (iteratePath h x₀) (discounted hz.continuous K) := by
  ext t
  change Real.exp (-(2*K*t)) • (x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
    F s (stretch h.horizon K (discounted hz.continuous K) s)) =
      Real.exp (-(2*K*t)) • z t
  refine congrArg (Real.exp (-(2*K*t)) • ·) ?_
  apply Eq.trans _ (hz.integral t t.property).symm
  apply congrArg (x₀ + ·)
  apply intervalIntegral.integral_congr
  intro s hs
  exact congrArg (F s) (discount_cancel hz.continuous h.horizon K
    (uIcc_subset_Icc (left_mem_Icc.mpr h.horizon) t.property hs))

theorem Uniform.unique (h : Uniform F T K) {y : ℝ → E}
    (hz : Equation F x₀ T z) (hy : Equation F x₀ T y) : EqOn z y (Icc 0 T) := by
  have he := (h.contract x₀).fixedPoint_unique' (h.is_fixed hz) (h.is_fixed hy)
  intro t ht
  rw [← discount_cancel hz.continuous h.horizon K ht, he, discount_cancel _ _ _ ht]

theorem Uniform.exists_solution [CompleteSpace E] (h : Uniform F T K) (x₀ : E) :
    ∃ z, Equation F x₀ T z := by
  let φ := ContractingWith.fixedPoint (iteratePath h x₀) (h.contract x₀)
  have hc := (stretch_continuous h.horizon K φ).continuousOn (s := Icc 0 T)
  refine ⟨_,hc,h.integrable _ hc,?_⟩
  intro t ht
  have he : iteratePath h x₀ φ = φ := (h.contract x₀).fixedPoint_isFixedPt
  rw [stretch,projIcc_of_mem h.horizon ht]
  have hv := DFunLike.congr_fun he (⟨t,ht⟩ : Icc (0 : ℝ) T)
  rw [← hv]
  change Real.exp (2*K*t) • Real.exp (-(2*K*t)) •
    (x₀ + ∫ s in (0 : ℝ)..t, F s (stretch h.horizon K φ s)) = _
  rw [smul_smul,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_smul]

end Bridge.Input
