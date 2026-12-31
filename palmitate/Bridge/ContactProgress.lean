module

public import Bridge.Supported

/-! No progress face can be a first contact, including the point
where its two definitions meet. -/
@[expose] public section
noncomputable section
namespace Bridge
open Turnover Set Filter Topology

variable {t : ℝ} {z : ℝ → X}
variable (hz : Phase 0 8000 z) (h0 : z 0 = start) (ht : t ∈ Icc 0 8000)
  (hp : 0 < t) (e : Enclosed (z t))

include hz h0 ht hp e in
theorem fails_s (he : zs (z t) = goalS (inventory (z t))) :
    FailsLeft (fun a => zs (z a) - goalS (inventory (z a))) t := by
  have hd := (hz t ht).2
  have hz' := zs_deriv hd (hz.feasible h0 ht).absent
  have hi := inventory_deriv hd
  refine fails_across (a := 2000) (f := fun a => zs (z a)) (l := lowS) (r := highS)
    (left_tendsto ht hp hi.continuousWithinAt) ?_ ?_
  · intro hl
    obtain ⟨g,_,hg,he',hd',h⟩ := lower_supported hz h0 ht e hl
    rw [goalS_left hl] at he
    have hh := fails_branch ht hp hz' hi hd' (h.sat he) (he.trans he'.symm)
    unfold FailsLeft at *
    filter_upwards [hh] with u hu
    exact lt_of_le_of_lt (sub_le_sub_left (hg _) _) hu
  · intro hu
    rw [goalS_right hu] at he
    exact fails_branch ht hp hz' hi (highS_deriv _) ((upper_supported hz h0 ht e hu).sat he) he

include hz h0 ht hp e in
theorem fails_u (he : zu (z t) = goalU (inventory (z t))) :
    FailsLeft (fun a => zu (z a) - goalU (inventory (z a))) t := by
  have hd := (hz t ht).2
  have hz' := zu_deriv hd (hz.feasible h0 ht).absent
  have hi := inventory_deriv hd
  refine fails_across (a := 2000) (f := fun a => zu (z a)) (l := lowU) (r := highU)
    (left_tendsto ht hp hi.continuousWithinAt) ?_ ?_
  · intro hl
    obtain ⟨_,_,_,_,_,h⟩ := lower_supported hz h0 ht e hl
    rw [goalU_left hl] at he
    exact fails_branch ht hp hz' hi (lowU_deriv _) (h.unsat he) he
  · intro hu
    rw [goalU_right hu] at he
    exact fails_branch ht hp hz' hi (highU_deriv _) ((upper_supported hz h0 ht e hu).unsat he) he

end Bridge
