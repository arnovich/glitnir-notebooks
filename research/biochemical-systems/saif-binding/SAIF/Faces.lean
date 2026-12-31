import Mathlib.Analysis.Calculus.Deriv.Slope
import SAIF.Model

/-! # A comparison principle for finitely many moving faces

Each constraint is written as a scalar function along the path. On a
boundary shared by several faces, every active constraint must decrease.
-/

namespace SAIF
open Set Filter Topology

/-- Strictly inward motion on each active face keeps all inequalities valid.
The right derivative suffices even at the initial endpoint. -/
theorem faces {ι : Type} [Fintype ι] {a b : ℝ} {f d : ℝ → ι → ℝ}
    (hd : ∀ t ∈ Icc a b, ∀ i, HasDerivWithinAt (fun s => f s i) (d t i) (Icc a b) t)
    (ha : ∀ i, f a i ≤ 0)
    (hin : ∀ t ∈ Ico a b, (∀ i, f t i ≤ 0) → ∀ i, f t i = 0 → d t i < 0) :
    ∀ t ∈ Icc a b, ∀ i, f t i ≤ 0 := by
  have hc : ContinuousOn f (Icc a b) :=
    continuousOn_pi.mpr fun i t ht => (hd t ht i).continuousWithinAt
  have closed : IsClosed (f ⁻¹' Iic 0 ∩ Icc a b) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  intro u hu
  refine closed.Icc_subset_of_forall_mem_nhdsWithin ha ?_ hu
  rintro t ⟨ht : ∀ i, f t i ≤ 0, hab⟩
  change ∀ᶠ s in 𝓝[>] t, ∀ i, f s i ≤ 0
  refine eventually_all.mpr fun i => ?_
  have h := (hd t (Ico_subset_Icc_self hab) i).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT_of_mem hab)
  rcases (ht i).lt_or_eq with hi | hi
  · exact (h.continuousWithinAt.eventually (gt_mem_nhds hi)).mono fun _ hs => le_of_lt hs
  · have limit := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp h
    filter_upwards [limit.eventually (gt_mem_nhds (hin t hab ht i hi)), self_mem_nhdsWithin]
      with s hs hts
    exact ((slope_neg_iff_of_le (le_of_lt hts)).mp hs).le.trans (ht i)

end SAIF
