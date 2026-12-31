import PeriodicFlow.EnergyTime
import PeriodicFlow.EnergySpatial

/-! Classical uniqueness on every finite interval for arbitrary competing
smooth solutions, without an assumption about their Fourier representation. -/
namespace PeriodicFlow
open Set MeasureTheory Filter Topology

theorem interior_cell (x : Place) : cell (fun i => x i - Real.pi) ∈ 𝓝 x := by
  have h : ∀ i, ∀ᶠ y : Place in 𝓝 x,
      y i ∈ Icc (x i - Real.pi) (x i - Real.pi + 2 * Real.pi) := by
    intro i
    exact (continuous_apply i).continuousAt
      (Icc_mem_nhds (by simpa using Real.pi_pos) (by linarith [Real.pi_pos]))
  filter_upwards [eventually_all.mpr h] with y hy
  exact ⟨fun i => (hy i).1, fun i => (hy i).2⟩

theorem physical_unique {T : ℝ} {u v : ℝ → Wind} {p q : ℝ → Scalar}
    (hu : ClassicalFlow T u p) (hv : ClassicalFlow T v q)
    (he : u 0 = v 0) : EqOn u v (Icc 0 T) := by
  intro t ht
  funext x
  let b : Place := fun i => x i - Real.pi
  have c : IsCompact (cell b) := isCompact_Icc
  have hc : ContinuousOn (fun z : ℝ × Place => ‖u z.1 z.2‖ + ‖v z.1 z.2‖) (Icc 0 T ×ˢ univ) :=
    hu.cont.norm.add hv.cont.norm
  obtain ⟨M, bound⟩ := (isCompact_Icc.prod c).exists_bound_of_continuousOn
    (hc.mono (prod_mono (Subset.refl _) (subset_univ _)))
  have zero := energy_bound hu hv b he M (fun s hs =>
    energy_spatial (hu.space s (Ioo_subset_Icc_self hs)) (hv.space s (Ioo_subset_Icc_self hs))
      b M (fun y hy => (le_abs_self _).trans (bound (s,y) ⟨Ioo_subset_Icc_self hs, hy⟩))) t ht
  let f := fun y => ‖u t y - v t y‖ ^ 2
  have hf : Continuous f :=
    (((hu.space t ht).smooth.continuous.sub (hv.space t ht).smooth.continuous).norm.pow 2)
  by_contra hne
  have hs : Function.support f ∈ 𝓝 x :=
    hf.continuousAt.eventually_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
  exact zero.not_gt ((setIntegral_pos_iff_support_of_nonneg_ae
    (f := f) (ae_of_all _ fun _ => sq_nonneg _) (hf.continuousOn.integrableOn_compact c)).mpr
      (Measure.measure_pos_of_mem_nhds volume (inter_mem hs (interior_cell x))))

end PeriodicFlow
