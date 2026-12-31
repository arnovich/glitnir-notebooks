module

public import Bridge.IntegralEquation

/-! The weighted integral operator and its fixed points. -/
@[expose] public section
noncomputable section
namespace Bridge.Input
open MeasureTheory Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T K : ℝ} {F : ℝ → E → E} {z : ℝ → E} {x₀ : E}

theorem stretch_dist (hT : 0 ≤ T) (φ ψ : C(Icc (0 : ℝ) T, E)) (s : ℝ) :
    dist (stretch hT K φ s) (stretch hT K ψ s) ≤ Real.exp (2*K*s) * dist φ ψ := by
  unfold stretch
  rw [dist_eq_norm, ← smul_sub, norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (Real.exp_pos _).le

theorem Uniform.integral_bound (h : Uniform F T K) (φ ψ : C(Icc (0 : ℝ) T, E))
    (t : Icc (0 : ℝ) T) :
    ‖(∫ s in (0 : ℝ)..(t : ℝ), F s (stretch h.horizon K φ s)) -
      (∫ s in (0 : ℝ)..(t : ℝ), F s (stretch h.horizon K ψ s))‖ ≤
      dist φ ψ/2 * (Real.exp (2*K*t) - 1) := by
  have int (v : C(Icc (0 : ℝ) T, E)) :
      IntervalIntegrable (fun s => F s (stretch h.horizon K v s)) volume 0 (t : ℝ) :=
    (h.integrable _ (stretch_continuous h.horizon K v).continuousOn).mono_set
      (uIcc_subset_uIcc (left_mem_uIcc) ((uIcc_of_le h.horizon).symm ▸ t.property))
  rw [← intervalIntegral.integral_sub (int φ) (int ψ),← exp_integral]
  apply intervalIntegral.norm_integral_le_of_norm_le t.property.1 _
    ((by fun_prop : Continuous (fun s : ℝ => K * (Real.exp (2*K*s) * dist φ ψ))).intervalIntegrable _ _)
  filter_upwards with s hs
  rw [← dist_eq_norm]
  exact (h.bound s ⟨hs.1.le,hs.2.trans t.property.2⟩ _ _).trans
    (mul_le_mul_of_nonneg_left (stretch_dist _ _ _ _) h.positive.le)

theorem Uniform.contract (h : Uniform F T K) (x₀ : E) :
    ContractingWith (1/2) (iteratePath h x₀) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun φ ψ => ?_⟩
  apply (ContinuousMap.dist_le (by positivity)).mpr
  intro t
  change dist (Real.exp (-(2*K*t)) • (x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      F s (stretch h.horizon K φ s))) (Real.exp (-(2*K*t)) • (x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      F s (stretch h.horizon K ψ s))) ≤ _
  rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub,norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  apply (h.integral_bound φ ψ t).trans
  norm_num
  linarith only [dist_nonneg (x := φ) (y := ψ)]

end Bridge.Input
