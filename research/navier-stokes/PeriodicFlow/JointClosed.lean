import PeriodicFlow.Joint
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-! Continuity of each derivative up to the boundary recovers the derivative
within the closed space-time slab, including both endpoint traces. -/

namespace PeriodicFlow
open Set Filter
open scoped ContDiff Topology

private abbrev SpaceTime := ℝ × (Fin 3 → ℝ)
private abbrev closedSlab (T : ℝ) : Set SpaceTime := Icc 0 T ×ˢ univ
private abbrev openSlab (T : ℝ) : Set SpaceTime := Ioo 0 T ×ˢ univ

variable {T : ℝ} {a : ℝ → Spectrum} {n : ℕ}

private theorem slab_continuous (ha : Regular T a) :
    ContinuousOn (fun z : SpaceTime => field (a z.1) z.2) (closedSlab T) := by
  obtain ⟨f, _, hf, bound⟩ := ha.dom
  refine continuousOn_tsum (f := fun k (z : SpaceTime) => refCharacter k z.2 • a z.1 k) ?_ hf ?_
  · intro k
    have hc : Continuous (fun z : SpaceTime => refCharacter k z.2) := by
      unfold refCharacter
      fun_prop
    exact hc.continuousOn.smul ((ha.cont k).comp' continuous_fst.continuousOn
      (fun z hz => hz.1))
  intro k z hz
  rw [norm_smul, character_norm, one_mul]
  exact bound _ hz.1 k

private theorem slab_derivative (ht : 0 < T) {f : SpaceTime → RefSpace}
    {g : SpaceTime → SpaceTime →L[ℝ] RefSpace}
    (cf : ContinuousOn f (closedSlab T)) (cg : ContinuousOn g (closedSlab T))
    (d : ∀ z ∈ openSlab T, HasFDerivAt f (g z) z) (z : SpaceTime)
    (hz : z ∈ closedSlab T) : HasFDerivWithinAt f (g z) (closedSlab T) z := by
  have cl : closure (openSlab T) = closedSlab T := by
    rw [openSlab, closure_prod_eq, closure_Ioo ht.ne, closure_univ]
  have sub : openSlab T ⊆ closedSlab T := prod_mono Ioo_subset_Icc_self (Subset.refl _)
  have diff : DifferentiableOn ℝ f (openSlab T) :=
    fun y hy => (d y hy).differentiableAt.differentiableWithinAt
  have cont : ∀ y ∈ closure (openSlab T), ContinuousWithinAt f (openSlab T) y := by
    rw [cl]
    exact fun y hy => (cf y hy).mono sub
  have lim : Tendsto (fun y => fderiv ℝ f y) (𝓝[openSlab T] z) (𝓝 (g z)) := by
    apply ((cg z hz).mono sub).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (d y hy).fderiv.symm
  rw [← cl]
  exact hasFDerivWithinAt_closure_of_tendsto_fderiv diff
    ((convex_Ioo _ _).prod convex_univ) (isOpen_Ioo.prod isOpen_univ) cont lim

private theorem joint_closed_order (ha : TimeJet T n a) (ht : 0 < T) :
    ContDiffOn ℝ n (fun z : SpaceTime => field (a z.1) z.2) (closedSlab T) := by
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact slab_continuous ha.base.base
  | succ n ih =>
    have prev := ha.pred
    obtain ⟨h, b, d, jet⟩ := ha
    have hc : ContDiffOn ℝ n (allCols a b) (closedSlab T) := by
      unfold allCols
      apply ContDiffOn.add
      · exact contDiffOn_const.smulRight (ih jet)
      apply ContDiffOn.sum
      intro j _
      exact contDiffOn_const.smulRight (ih (jet_col prev j))
    have der := slab_derivative ht (slab_continuous h.base) hc.continuousOn
      (joint_deriv h jet.base d)
    have unique : UniqueDiffOn ℝ (closedSlab T) := (uniqueDiffOn_Icc ht).prod uniqueDiffOn_univ
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderivWithin unique]
    exact ⟨fun z hz => (der z hz).differentiableWithinAt, by simp,
      hc.congr (fun z hz => (der z hz).fderivWithin (unique z hz))⟩

/-- All mixed orders, including derivatives from within the slab at time zero. -/
theorem joint_closed (jets : ∀ n : ℕ, TimeJet T n a) (ht : 0 < T) :
    ContDiffOn ℝ ∞ (fun z : ℝ × (Fin 3 → ℝ) => field (a z.1) z.2)
      (Icc 0 T ×ˢ univ) :=
  contDiffOn_infty.mpr (fun n => joint_closed_order (jets n) ht)

end PeriodicFlow
