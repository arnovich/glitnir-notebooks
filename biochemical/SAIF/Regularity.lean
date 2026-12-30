import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Group.Bounded
import SAIF.Model

/-! # Regularity of the rates

The only potential singularity of the field comes from the denominator
in the precursor supply. On a compact subset of its positive domain,
the five rates share a finite Lipschitz bound.
-/

namespace SAIF
open Set
open scoped NNReal

/-- Every rate is continuously differentiable wherever the denominator is positive. -/
theorem field_smooth (L : ℝ) (p : State) (hp : 0 < kappa + p 3) :
    ContDiffAt ℝ 1 (field L) p := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [field, control, flux] <;> fun_prop (disch := exact hp.ne')

/-- One bound works on a compact set even when it is a union of two trajectories. -/
theorem field_lip (L : ℝ) (s : Set State) (hs : IsCompact s)
    (hpos : ∀ p ∈ s, 0 < kappa + p 3) :
    ∃ K : ℝ≥0, LipschitzOnWith K (field L) s := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro p hp
  obtain ⟨K, t, ht, h⟩ := (field_smooth L p (hpos p hp)).exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, h⟩

/-- Clipping each coordinate cannot increase the maximum distance between states. -/
theorem clip_lip (L : ℝ) : LipschitzWith 1 (clip L) := by
  apply LipschitzWith.mk_one
  intro p q
  refine (dist_pi_le_iff dist_nonneg).2 fun i => ?_
  have proj : LipschitzWith 1 (fun v : State => v i) :=
    LipschitzWith.mk_one (fun x y => dist_le_pi_dist x y i)
  simpa only [clip, NNReal.coe_one, one_mul] using
    ((proj.const_min (upper L i)).const_max 0).dist_le_mul p q

/-- The field evaluated at the clipped state is bounded and globally Lipschitz.
The image of the projection lies in a single compact box. -/
theorem clipped_regular {L : ℝ} (hL : 0 ≤ L) :
    ∃ K M : ℝ≥0, LipschitzWith K (fun p => field L (clip L p)) ∧
      ∀ p : State, ‖field L (clip L p)‖ ≤ (M : ℝ) := by
  have compact : IsCompact (Icc (0 : State) (upper L)) := isCompact_Icc
  have inside (p : State) : clip L p ∈ Icc (0 : State) (upper L) :=
    ⟨fun i => (clip_physical hL p i).1, fun i => (clip_physical hL p i).2⟩
  obtain ⟨K, lip⟩ := field_lip L _ compact
    (fun _ hp => add_pos_of_pos_of_nonneg kappa_pos (hp.1 3))
  obtain ⟨M, bound⟩ := compact.exists_bound_of_continuousOn lip.continuousOn
  have hM : 0 ≤ M := (norm_nonneg _).trans (bound _ (inside 0))
  refine ⟨K, ⟨M, hM⟩, LipschitzWith.of_dist_le_mul ?_, fun p => bound _ (inside p)⟩
  intro p q
  apply (lip.dist_le_mul _ (inside p) _ (inside q)).trans
  apply mul_le_mul_of_nonneg_left _ K.2
  simpa only [NNReal.coe_one, one_mul] using (clip_lip L).dist_le_mul p q

end SAIF
