import PeriodicFlow.BurstJoint
import PeriodicFlow.NeighbourStart

/-! A high terminal enstrophy forces joint excess simultaneously at
all intermediate levels. A sufficient test can therefore select just
one successful level per cutoff and prescribed tolerance. -/
namespace PeriodicFlow
open Filter Set

/-- At scale W a high point anywhere in the second half of the window
suffices. The energy bound supplies a low point in its first half. -/
theorem scale_joint_of_high (surplus : BurstSurplusRule)
    {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T W t : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z)
    (hW : 0 < W) (fit : 1/W ≤ T) (mem : t ∈ Icc (T - 1/(2*W)) T)
    (high : (4*mass Z^2+1)*W ≤ viscRate (2^n) u t) :
    let A := (4*mass Z^2+1)*W
    let L := Real.sqrt W
    let H := A/(32*octaveFloor)
    A < jointExcess (2^n) u (octavePeak (2^n) u L H) A (T-1/W) T := by
  let d := 4*mass Z^2+1
  have hd : 0 < d := by unfold d; positivity
  have size : 4*mass Z^2 < d*1 := by unfold d; linarith
  obtain ⟨s,early,low⟩ := low_start cut data hW hd one_pos size fit
  have st := early.2.trans mem.1
  have hs := sub_nonneg.mpr fit
  have cont := (visc_rate_cont cut).mono (Icc_subset_Icc (hs.trans early.1) mem.2)
  have ha := mul_pos hd hW
  have half : viscRate (2^n) u s ≤ d*W/2 := by linarith only [low,ha]
  obtain ⟨r,v,sr,rv,vt,left,right,band⟩ := burst_cross cont st ha half high
  have hl := Real.sqrt_pos.mpr hW
  have small : (Real.sqrt W)^2*mass Z^2 ≤ d*W/4 := by
    rw [Real.sq_sqrt hW.le]
    unfold d
    linarith only [hW]
  have width : d*W ≤ 32*octaveFloor*(d*W/(32*octaveFloor)) := by
    rw [mul_div_cancel₀ _ (mul_pos (by norm_num) octave_floor_pos).ne']
  exact burst_joint surplus cut data hs le_rfl (early.1.trans sr) rv.le (vt.trans mem.2)
    ha left right band hl small width (octave_peak_spec cut hl hs le_rfl).1

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

/-- The same infinite set of cutoff indices works for every W in the
range, including W chosen after observing the trajectory. -/
theorem first_scale_joint (surplus : BurstSurplusRule)
    (bad : ¬ Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop,
      let τ := firstObstruction Z
      let P := farDrain (2^n) (u n) τ
      let d := 4*mass Z^2+1
      0 < P ∧ ∀ W : ℝ, 0 < W → 1/W ≤ τ → d*W ≤ ε*P →
        let A := d*W
        let L := Real.sqrt W
        let H := A/(32*octaveFloor)
        A < jointExcess (2^n) (u n) (octavePeak (2^n) (u n) L H) A (τ-1/W) τ := by
  obtain ⟨ε,he,often⟩ := first_spikes cuts data ht fail bad
  have last := (first_obstruction_spec cuts data ht fail).2.1
  refine ⟨2*ε,by positivity,often.mono ?_⟩
  rintro n ⟨hp,high⟩
  refine ⟨hp,?_⟩
  intro W hW fit size
  have endHigh := (le_div_iff₀ (mul_pos (by norm_num) hp)).mp high
  refine scale_joint_of_high surplus ((cuts n).shorten last) data hW fit
    (right_mem_Icc.mpr (sub_le_self _ (by positivity))) ?_
  exact size.trans (by rw [mul_comm (2:ℝ) ε,mul_assoc]; exact endHigh)

/-- A single successful scale at each sufficiently large cutoff suffices
for each prescribed tolerance. The scale need not be fixed in advance. -/
theorem first_transfer_of_one_scale (surplus : BurstSurplusRule)
    (quiet : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      let τ := firstObstruction Z
      let P := farDrain (2^n) (u n) τ
      let d := 4*mass Z^2+1
      ∃ W : ℝ, 0 < W ∧ 1/W ≤ τ ∧ d*W ≤ ε*P ∧
        let A := d*W
        let L := Real.sqrt W
        let H := A/(32*octaveFloor)
        jointExcess (2^n) (u n) (octavePeak (2^n) (u n) L H) A (τ-1/W) τ ≤ A) :
    Tendsto (transferFraction u (firstObstruction Z)) atTop (nhds 1) := by
  by_contra bad
  obtain ⟨ε,he,often⟩ := first_scale_joint cuts data ht fail surplus bad
  obtain ⟨n,⟨_,all⟩,W,hW,fit,size,cap⟩ := (often.and_eventually (quiet ε he)).exists
  exact (all W hW fit size).not_ge cap

end PeriodicFlow
