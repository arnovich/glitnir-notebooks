import PeriodicFlow.LogPhysical
import PeriodicFlow.TerminalFlow

/-! A unit interval for every physical initial field suffices. Each restart
uses the actual velocity at the previous endpoint, and the zero Fourier
mode stays zero when the normalized coordinates are recovered. -/
namespace PeriodicFlow
open Set

theorem log_endpoint {Z : Spectrum} {u : ℝ → Spectrum} {T : ℝ}
    (data : PhysicalData Z) (seg : Segment refDirection frequency T u)
    (init : u 0 = inverseWeight Z) (ht : 0 ≤ T) :
    PhysicalData (velocity frequency (u T)) ∧ inverseWeight (velocity frequency (u T)) = u T := by
  refine ⟨log_physical_data data seg init T (right_mem_Icc.mpr ht),?_⟩
  have zero : u T 0 = 0 := by
    apply heat_zero_mode (z := fun s => u s 0) ht (frequency 0 ^ 2)
      (seg.smooth.base.cont 0) (by simp [init,inverseWeight,frequency_zero])
    intro s hs
    simpa [flux,bilinear,weightedPair] using seg.eqn 0 s hs
  funext k
  by_cases hk : k = 0
  · simp [hk,inverseWeight,velocity,zero]
  exact inv_smul_smul₀ (mt (ref_length_zero k).mp hk) _

/-- The same one-unit solvability statement may be used repeatedly,
with a fresh certificate and a fresh cutoff at each restart. -/
theorem log_restart (unit : ∀ Z : Spectrum, PhysicalData Z →
    ∃ u, Segment refDirection frequency 1 u ∧ u 0 = inverseWeight Z)
    (Z : Spectrum) (data : PhysicalData Z) : NoBlowup (field Z) := by
  have many (n : ℕ) : ∃ u, Segment refDirection frequency ((n:ℝ) + 1) u ∧
      u 0 = inverseWeight Z := by
    induction n with
    | zero => simpa using unit Z data
    | succ n ih =>
      obtain ⟨u,seg,init⟩ := ih
      have pos : 0 < (n:ℝ) + 1 := by positivity
      obtain ⟨physical,recover⟩ := log_endpoint data seg init pos.le
      obtain ⟨v,hv,start⟩ := unit _ physical
      obtain ⟨w,hw,trace⟩ := glue_segments ref_direction_unit pos zero_lt_one seg hv
        (start.trans recover).symm
      rw [Nat.cast_succ]
      exact ⟨w,hw,trace.trans init⟩
  obtain ⟨u,hu⟩ := class_from_segments data (by
    intro T _
    obtain ⟨v,seg,init⟩ := many ⌊T⌋₊
    exact ⟨v,seg.restrict (Nat.lt_floor_add_one T).le,init⟩)
  obtain ⟨v,p,sol,_⟩ := terminal_solution data hu
  exact ⟨v,p,sol⟩

end PeriodicFlow
