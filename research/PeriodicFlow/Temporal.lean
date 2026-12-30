import PeriodicFlow.JetFlux
import PeriodicFlow.TemporalBasis

/-! All orders of time differentiability for the physical velocity on the
closed half-line. The initial trace admits every right derivative. -/

namespace PeriodicFlow
open Set
open scoped ContDiff

variable {T : ℝ} {u : ℝ → Spectrum} {x : Spectrum}

theorem temporal_smooth (hu : Segment refDirection frequency T u) (n : ℕ) :
    TimeJet T n (fun t => velocity frequency (u t)) := by
  induction n with
  | zero => exact hu.smooth.velocities
  | succ n ih =>
    refine ⟨hu.smooth.velocities, (fun t => acceleration (velocity frequency (u t))),
      ?_, ih.flux.velocities.sub (ih.weight 2)⟩
    intro k s hs
    have d := (hu.eqn k s hs).const_smul (frequency k)
    rw [smul_sub, smul_comm (frequency k) (frequency k ^ 2)] at d
    exact d

theorem temporal_segment (hu : Segment refDirection frequency T u) (hT : 0 < T)
    (p : Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (fun t => field (velocity frequency (u t)) p) (Icc 0 T) :=
  contDiffOn_infty.mpr fun n => (temporal_smooth hu n).field_order hT p

theorem temporal_field (hu : GlobalFlow refDirection frequency x u) (p : Fin 3 → ℝ) :
    ContDiffOn ℝ ∞ (fun t => field (velocity frequency (u t)) p) (Ici 0) := by
  intro t ht
  change 0 ≤ t at ht
  have pos : 0 < t + 1 := by linarith
  have seg := temporal_segment (hu.2.1 (t + 1) pos.le) pos p
  apply (seg t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Iic (t+1), Iic_mem_nhds (by linarith), fun _ h => ⟨h.2, h.1⟩⟩

end PeriodicFlow
