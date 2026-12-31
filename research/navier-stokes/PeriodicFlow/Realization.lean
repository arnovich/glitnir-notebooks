import PeriodicFlow.Classical
import PeriodicFlow.Joint
import PeriodicFlow.Temporal

/-! Reconstruction for arbitrary admissible perturbations. No bounds on the
order or number of excited frequencies are part of the conclusion. -/

namespace PeriodicFlow
open Set Filter
open scoped ContDiff

theorem continuous_reconstruction {a : ℝ → Spectrum} {T : ℝ} (ha : Regular T a) :
    ContinuousOn (fun z : ℝ × Place => field (a z.1) z.2) (Icc 0 T ×ˢ univ) := by
  obtain ⟨f, _, hf, bound⟩ := ha.dom
  refine continuousOn_tsum (f := fun k (z : ℝ × Place) => refCharacter k z.2 • a z.1 k) ?_ hf ?_
  · intro k
    have hc : Continuous (fun z : ℝ × Place => refCharacter k z.2) := by
      unfold refCharacter
      fun_prop
    exact hc.continuousOn.smul ((ha.cont k).comp continuous_fst.continuousOn (fun _ hz => hz.1))
  intro k z hz
  rw [norm_smul, character_norm, one_mul]
  exact bound _ hz.1 k

variable {A w : Spectrum} {u : ℝ → Spectrum}

theorem classical_reconstruction (h : ClassFlow A w u) (T : ℝ) (ht : 0 ≤ T) :
    ClassicalFlow T (flowField u) (flowPressure u) := by
  have seg := h.global.2.1 T ht
  have he := seg.evolution ref_direction_unit frequency_nonneg ref_length_add
  constructor
  · intro t hT
    have hd := h.physical t hT.1
    exact ⟨spatial_smooth hd.rapid, pressure_smooth hd.rapid, spatial_periodic _,
      pressure_periodic hd.rapid, div_field hd.rapid hd.div⟩
  · unfold flowField
    exact continuous_reconstruction (a := fun s => velocity frequency (u s)) he.vel
  · intro t hT x
    exact (pointwise_equation h t hT.1.le x).hasDerivAt (Ici_mem_nhds hT.1)
  · have hc := continuous_reconstruction (a := fun s => acceleration (velocity frequency (u s)))
      (he.velFlux.sub he.velLap)
    apply (hc.mono (prod_mono Ioo_subset_Icc_self (Subset.refl _))).congr
    intro z hz
    change rhs (flowField u z.1) (flowPressure u z.1) z.2 = _
    unfold rhs flowField flowPressure
    exact (physical_rhs (h.physical z.1 hz.1.1.le).rapid z.2).symm

theorem regular_spacetime (h : ClassFlow A w u) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Place => flowField u z.1 z.2) (Ioi 0 ×ˢ univ) := by
  intro z hz
  have hp : 0 < z.1 := hz.1
  have hlt : z.1 < z.1 + 1 := by linarith
  have hseg := h.global.2.1 (z.1+1) (by linarith)
  have hc := joint_field (temporal_smooth hseg)
  exact (hc.contDiffAt (prod_mem_nhds (Ioo_mem_nhds hp hlt) univ_mem)).contDiffWithinAt

end PeriodicFlow
