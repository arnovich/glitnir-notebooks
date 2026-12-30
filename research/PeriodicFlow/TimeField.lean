import PeriodicFlow.InitialSpectrum
import PeriodicFlow.Spatial

/-! Termwise time differentiation of the reconstructed periodic velocity. -/

noncomputable section
namespace PeriodicFlow
open Set

def acceleration (a : Spectrum) := velocity frequency (flux refDirection a) -
  (fun k => (frequency k ^ 2) • a k)

variable {T t : ℝ} {a b u : ℝ → Spectrum} {x : Spectrum}

theorem field_series {v : Spectrum} (h : Summable fun k => ‖v k‖) (p : Fin 3 → ℝ) :
    Summable fun k => refCharacter k p • v k := by
  refine h.of_norm_bounded fun k => ?_
  rw [norm_smul, character_norm, one_mul]

set_option maxHeartbeats 850000 in
theorem field_continuous (ha : Regular T a) (p : Fin 3 → ℝ) :
    ContinuousOn (fun s => field (a s) p) (Icc 0 T) := by
  obtain ⟨f, _, hf, bound⟩ := ha.dom
  refine continuousOn_tsum (f := fun k s => refCharacter k p • a s k)
    (fun k => (continuousOn_const (c := refCharacter k p)).smul (ha.cont k)) hf ?_
  intro k s hs
  rw [norm_smul, character_norm, one_mul]
  exact bound s hs k

theorem field_derivative (ha : Regular T a) (hb : Regular T b)
    (diff : ∀ k, ∀ s ∈ Ioo (0 : ℝ) T, HasDerivAt (fun z => a z k) (b s k) s)
    (ht : t ∈ Ioo (0 : ℝ) T) (p : Fin 3 → ℝ) :
    HasDerivAt (fun s => field (a s) p) (field (b t) p) t := by
  obtain ⟨f, _, hf, bound⟩ := hb.dom
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun k s => refCharacter k p • a s k)
    (g' := fun k s => refCharacter k p • b s k)
    hf isOpen_Ioo isPreconnected_Ioo (fun k s h => (diff k s h).const_smul (refCharacter k p)) ?_
    ht (field_series (ha.series t (Ioo_subset_Icc_self ht)) p) ht
  intro k s hs
  rw [norm_smul, character_norm, one_mul]
  exact bound s (Ioo_subset_Icc_self hs) k

theorem time_field (hu : GlobalFlow refDirection frequency x u) (ht : 0 < t)
    (p : Fin 3 → ℝ) :
    HasDerivAt (fun s => field (velocity frequency (u s)) p)
      (field (acceleration (velocity frequency (u t))) p) t := by
  have seg := hu.2.1 (t + 1) (by linarith)
  have he := seg.evolution ref_direction_unit frequency_nonneg ref_length_add
  refine field_derivative he.vel (he.velFlux.sub he.velLap) ?_
    (show t ∈ Ioo (0 : ℝ) (t + 1) from ⟨ht, by linarith⟩) p
  intro k s hs
  convert (seg.eqn k s hs).const_smul (frequency k) using 1
  · rfl
  simp only [velocity, Pi.sub_apply, smul_sub]
  rw [smul_comm (frequency k) (frequency k ^ 2)]

end PeriodicFlow
