import PeriodicFlow.Classical
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-! The two faces of a periodic cell have identical flux. -/
namespace PeriodicFlow
open MeasureTheory Set
open scoped ContDiff

theorem coord_divergence (f : Place → Fin 3 → ℝ) (hf : ContDiff ℝ ∞ f)
    (x : Place) (i : Fin 3) :
    deriv (fun s : ℝ => f (x + s • Pi.single i 1) i) 0 =
      fderiv ℝ f x (Pi.single i 1) i := by
  let e : Place := Pi.single i 1
  have line : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have d := ((hf.differentiable (by simp)) (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 line
  simp only [zero_smul, add_zero, Function.comp_def] at d
  let L : Place →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (L.hasFDerivAt.comp_hasDerivAt 0 d).deriv

theorem continuous_divergence (f : Place → Fin 3 → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => ∑ j : Fin 3, deriv (fun s : ℝ => f (x + s • Pi.single j 1) j) 0) := by
  simp_rw [coord_divergence f hf]
  have hc := hf.continuous_fderiv (by simp)
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp (hc.clm_apply continuous_const)

theorem periodic_integral (b : Place) (f : Place → Fin 3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hp : periodicField f) :
    (∫ x in cell b, ∑ j : Fin 3, deriv (fun s : ℝ => f (x + s • Pi.single j 1) j) 0) = 0 := by
  let c : Place := fun j => b j + 2 * Real.pi
  have le : b ≤ c := fun j => le_add_of_nonneg_right (by positivity)
  have hc := continuous_divergence f hf
  simp_rw [coord_divergence f hf] at hc ⊢
  have h := integral_divergence_of_hasFDerivAt_off_countable (n := 2) b c le f
    (fderiv ℝ f) ∅ countable_empty hf.continuous.continuousOn
    (fun x _ => ((hf.differentiable (by simp)) x).hasFDerivAt)
    (hc.continuousOn.integrableOn_compact isCompact_Icc)
  refine h.trans (Finset.sum_eq_zero fun i _ => sub_eq_zero.mpr ?_)
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  have eq : (i.insertNth (c i) x : Place) = i.insertNth (b i) x +
      (2 * Real.pi) • (fun j => ((Pi.single i 1 : RefGrid) j : ℝ)) := by
    funext j
    by_cases hj : j = i
    · subst j
      simp [c]
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
    simp [Pi.single_eq_of_ne]
  change f (i.insertNth (c i) x) i = f (i.insertNth (b i) x) i
  rw [eq]
  exact congrFun (hp _ (Pi.single i 1)) i

end PeriodicFlow
