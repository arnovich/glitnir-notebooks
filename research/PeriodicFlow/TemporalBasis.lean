import PeriodicFlow.Jet
import PeriodicFlow.TimeField
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Transfer time jets to the physical field, including one-sided derivatives
at both endpoints. No analytic continuation in time is assumed. -/

namespace PeriodicFlow
open Set Filter
open scoped Topology ContDiff

variable {T : ℝ} {a : ℝ → Spectrum} {n : ℕ}

theorem TimeJet.velocities (ha : TimeJet T n a) :
    TimeJet T n (fun t => velocity frequency (a t)) := by
  induction n generalizing a with
  | zero => exact ha.base.velocities
  | succ n ih =>
    obtain ⟨smooth, b, d, jet⟩ := ha
    exact ⟨smooth.velocities, (fun t => velocity frequency (b t)),
      fun k s hs => (d k s hs).const_smul (frequency k), ih jet⟩

theorem TimeJet.weight (ha : TimeJet T n a) (j : ℕ) :
    TimeJet T n (fun t k => (frequency k ^ j) • a t k) := by
  induction j with
  | zero => simpa only [pow_zero, one_smul] using ha
  | succ j ih =>
    simp only [pow_succ', mul_smul]
    exact ih.velocities

/-- Continuity of the derivative on the closed interval promotes an interior
derivative to a one-sided derivative at each endpoint. -/
theorem derivative_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (hT : 0 < T) (cf : ContinuousOn f (Icc 0 T)) (cg : ContinuousOn g (Icc 0 T))
    (d : ∀ t ∈ Ioo (0 : ℝ) T, HasDerivAt f (g t) t) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt f (g t) (Icc 0 T) t := by
  have diff : DifferentiableOn ℝ f (Ioo 0 T) :=
    fun s hs => (d s hs).differentiableAt.differentiableWithinAt
  have cont : ∀ s ∈ closure (Ioo (0 : ℝ) T), ContinuousWithinAt f (Ioo 0 T) s := by
    rw [closure_Ioo hT.ne]
    exact fun s hs => (cf s hs).mono Ioo_subset_Icc_self
  have lim : Tendsto (fun s => fderiv ℝ f s) (𝓝[Ioo 0 T] t)
      (𝓝 (ContinuousLinearMap.toSpanSingleton ℝ (g t))) := by
    let L : E ≃L[ℝ] (ℝ →L[ℝ] E) := ContinuousLinearMap.toSpanSingletonCLE
    have hlim : Tendsto (fun s => L (g s)) (𝓝[Ioo 0 T] t) (𝓝 (L (g t))) :=
      L.continuous.continuousAt.tendsto.comp ((cg t ht).mono Ioo_subset_Icc_self)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (d s hs).hasFDerivAt.fderiv.symm
  have result := hasFDerivWithinAt_closure_of_tendsto_fderiv diff (convex_Ioo _ _)
    isOpen_Ioo cont lim
  rw [closure_Ioo hT.ne] at result
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.mpr result

theorem TimeJet.field_order (ha : TimeJet T n a) (hT : 0 < T) (p : Fin 3 → ℝ) :
    ContDiffOn ℝ n (fun t => field (a t) p) (Icc 0 T) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact field_continuous ha.base.base p
  | succ n ih =>
    obtain ⟨smooth, b, d, jet⟩ := ha
    have unique := uniqueDiffOn_Icc hT
    have der := derivative_closed hT (field_continuous smooth.base p)
      (field_continuous jet.base.base p)
      (fun t ht => field_derivative smooth.base jet.base.base d ht p)
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin unique]
    exact ⟨fun t ht => (der t ht).differentiableWithinAt, by simp,
      (ih jet).congr fun t ht => (der t ht).derivWithin (unique t ht)⟩

end PeriodicFlow
