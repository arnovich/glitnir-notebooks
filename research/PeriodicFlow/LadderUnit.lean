import PeriodicFlow.LadderScale
import PeriodicFlow.CubicComparison

/-! A single rational certificate determines the response and localizes
the mixed forcing. Its unit bounds scale to the whole amplitude region. -/
namespace PeriodicFlow
set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private def primary : QTable :=
  ⟨{![-1,-1,0],![-1,0,0],![-1,1,0],![0,-1,0],![0,1,0],![1,-1,0],![1,0,0],![1,1,0]},
    shearRows 1 1⟩

private def secondary : QTable :=
  ⟨primary.keys, fun k =>
    if k = ![-1,-1,0] ∨ k = ![-1,1,0] then ![0,0,1/4]
    else if k = ![1,-1,0] ∨ k = ![1,1,0] then ![0,0,-1/4]
    else 0⟩

private theorem unit_initial : qNorm primary.val = ladderCenter 1 1 := by
  have axes : qVel primary.val = ladderCenter 1 1 := by
    simpa [ladderCenter] using table_modes primary 1 1 (by decide +kernel) (by decide +kernel)
  rw [qNorm,axes]
  funext k
  by_cases zero : ladderCenter 1 1 k = 0
  · simp [inverseWeight,zero]
  have unit : frequency k = 1 := by
    by_cases h : axisWave 0 1 1 1 k = 0
    · have nz : axisWave 1 2 1 1 k ≠ 0 := by simpa [ladderCenter,h] using zero
      simpa using axis_support _ _ _ _ (by decide) k nz
    simpa using axis_support _ _ _ _ (by decide) k h
  simp [inverseWeight,unit]

private theorem unit_response : ladderResponse 1 1 = qNorm secondary.val := by
  rw [ladderResponse,← unit_initial]
  exact checked_flux primary.off secondary.off (by decide +kernel) (by decide +kernel)

private def secondarySize (k : RefGrid) : ℚ := if secondary.val k = 0 then 0 else 1/4

private theorem secondary_rows :
    ∀ k ∈ primary.keys, drivenMode 2 (secondary.val k) k (secondarySize k) := by
  decide +kernel

theorem ladder_unit_lap :
    supportLap (ladderResponse 1 1) = (2:ℝ) • ladderResponse 1 1 := by
  rw [unit_response]
  simpa using driven_lap secondary.off secondary_rows

theorem ladder_unit_size : mass (velocity frequency (ladderResponse 1 1)) = 1 := by
  have total : ∑ k ∈ secondary.keys, secondarySize k = 1 := by decide +kernel
  rw [unit_response,q_velocity (by decide +kernel),driven_mass secondary.off secondary_rows,total]
  norm_num

theorem ladder_unit_shells (k : RefGrid)
    (nz : drivenCross (ladderCenter 1 1) (ladderResponse 1 1) k ≠ 0) :
    frequency k ^ 2 = 1 ∨ frequency k ^ 2 = 5 := by
  rw [← unit_initial,unit_response] at nz
  exact mixed_shells primary.off secondary.off (by decide +kernel) (by decide +kernel)
    (by decide +kernel) k nz

/-- Two unit outputs have size 1/4 each. The four outputs at squared
frequency five have size between 1/24 and 1/8 each. -/
private def mixedSize (c : ℚ) (k : RefGrid) : ℚ :=
  if k = ![0,-1,0] ∨ k = ![0,1,0] then 1/4
  else if k = ![-2,-1,0] ∨ k = ![-2,1,0] ∨ k = ![2,-1,0] ∨ k = ![2,1,0] then c
  else 0

theorem ladder_unit_bounds :
    2/3 ≤ mass (drivenCross (ladderCenter 1 1) (ladderResponse 1 1)) ∧
    mass (drivenCross (ladderCenter 1 1) (ladderResponse 1 1)) ≤ 1 := by
  rw [← unit_initial,unit_response,
    mixed_norm primary.off secondary.off (by decide +kernel) (by decide +kernel)]
  have supp := mixed_off primary.off secondary.off
  constructor
  · refine le_trans ?_ (q_norm_floor _ _ (mixedSize (1/24)) supp (by decide +kernel))
    rw [show ∑ k ∈ sumSupport primary.keys, mixedSize (1/24) k = 2/3 by decide +kernel]
    norm_num
  refine le_trans (q_norm_bound _ _ (mixedSize (1/8)) (q_off supp) (by decide +kernel)) ?_
  exact_mod_cast (show ∑ k ∈ sumSupport primary.keys, mixedSize (1/8) k ≤ 1 by decide +kernel)

end PeriodicFlow
