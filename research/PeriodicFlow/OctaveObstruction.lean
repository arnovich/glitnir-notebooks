import PeriodicFlow.OctaveScales
import PeriodicFlow.RegularUpperBound

/-! Failure of smooth continuation alone forces the joint lower
bound at every fixed admissible scale. For a fixed finite upper
scale, one common late peak works for all smaller admissible scales. -/
namespace PeriodicFlow
open Filter Set MeasureTheory

/-- Large integrated palinstrophy forces high enstrophy somewhere.
The initial contribution can absorb at most half the total work
under the stated lower bound on palinstrophy. -/
theorem peak_from_drain {n : ℕ} {u f : ℝ → Spectrum} {Z : Spectrum} {T A : ℝ}
    (cut : LogCut (2^n) T Z u f) (data : PhysicalData Z) (ht : 0 ≤ T) (ha : 0 ≤ A)
    (large : mass (velocity frequency Z)^2 < farDrain (2^n) u T)
    (high : 16000000*A^2*mass Z^2 < farDrain (2^n) u T) :
    ∃ t ∈ Icc (0:ℝ) T, A < viscRate (2^n) u t := by
  by_contra! bounded
  have work := burst_full_work cut data le_rfl ht le_rfl ha bounded
  rw [wide_balance cut ht,show viscLoss (2^n) u 0 = 0 by simp [viscLoss],
    show farDrain (2^n) u 0 = 0 by simp [farDrain],sub_zero,sub_zero] at work
  let P := farDrain (2^n) u T
  have hp : 0 < P := (sq_nonneg _).trans_lt large
  have gain : P/2 ≤ P + (viscRate (2^n) u T - viscRate (2^n) u 0)/2 := by
    have low : viscRate (2^n) u 0 < P := (transit_initial cut data).trans_lt large
    linarith only [low,visc_rate_nonneg (2^n) u T]
  have pay := (pow_le_pow_left₀ (half_pos hp).le gain 4).trans work
  have energy := visc_loss_bound cut data (by positivity) (right_mem_Icc.mpr ht)
  have bound := mul_le_mul_of_nonneg_right energy (show 0 ≤ A^2*P^3 by positivity)
  have less := mul_lt_mul_of_pos_right high (show 0 < P^3 by positivity)
  unfold P at pay bound less
  linarith only [pay,bound,less]

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T)
include cuts data ht fail

/-- Every sufficiently fine cutoff reaches any prescribed enstrophy
level after a fixed smooth prefix. No assumption on the ratio is used. -/
theorem obstruction_late_peak {U : ℝ} (hu : 0 < U) (before : U < firstObstruction Z) (A : ℝ) :
    ∀ᶠ n in atTop, ∃ t ∈ Ioc U (firstObstruction Z), A < viscRate (2^n) (u n) t := by
  obtain ⟨pos,last,spec⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨C,early⟩ := tri_rate_bound (fun i => (cuts i).shorten (before.le.trans last))
    data hu ((spec U).mpr before)
  let B := max 0 (max A C)
  have large := first_drain_large cuts data ht fail (mass (velocity frequency Z)^2+1)
  have high := first_drain_large cuts data ht fail (16000000*B^2*mass Z^2+1)
  filter_upwards [early,large,high] with n small big huge
  obtain ⟨t,mem,hit⟩ := peak_from_drain ((cuts n).shorten last) data pos.le
    (show 0 ≤ B from le_max_left _ _)
    ((lt_add_one _).trans_le big) ((lt_add_one _).trans_le huge)
  have both := (le_max_right (0:ℝ) (max A C)).trans_lt hit
  refine ⟨t,⟨?_,mem.2⟩,(le_max_left _ _).trans_lt both⟩
  exact lt_of_not_ge fun low =>
    ((le_max_right _ _).trans_lt both).not_ge (small t ⟨mem.1,low⟩)

/-- The cutoff threshold depends on the maximum scale V. -/
theorem obstruction_scales_joint (surplus : BurstSurplusRule)
    {V : ℝ} (hV : 0 < V) (fit : 1/V ≤ firstObstruction Z) :
    ∀ᶠ n in atTop, ∀ W : ℝ, 0 < W → 1/W ≤ firstObstruction Z → W ≤ V →
      let A := (4*mass Z^2+1)*W
      let L := Real.sqrt W
      let H := A/(32*octaveFloor)
      A < jointExcess (2^n) (u n) (octavePeak (2^n) (u n) L H)
        A (firstObstruction Z-1/W) (firstObstruction Z) := by
  let τ := firstObstruction Z
  let d := 4*mass Z^2+1
  have hd : 0 < d := by unfold d; positivity
  have short : 1/(2*V) < 1/V :=
    one_div_lt_one_div_of_lt hV (by linarith only [hV])
  have hi : 0 < τ - 1/(2*V) := sub_pos.mpr (short.trans_le fit)
  have late : τ - 1/(2*V) < τ := sub_lt_self _ (by positivity)
  have last := (first_obstruction_spec cuts data ht fail).2.1
  filter_upwards [obstruction_late_peak cuts data ht fail hi late (d*V)] with n peak
  obtain ⟨t,mem,high⟩ := peak
  intro W hW room small
  have len : 1/(2*V) ≤ 1/(2*W) :=
    one_div_le_one_div_of_le (by positivity) (by linarith only [small])
  exact scale_joint_of_high surplus ((cuts n).shorten last) data hW room
    ⟨(sub_le_sub_left len τ).trans mem.1.le,mem.2⟩
    ((mul_le_mul_of_nonneg_left small hd.le).trans high.le)

theorem obstruction_scale_joint (surplus : BurstSurplusRule)
    {W : ℝ} (hW : 0 < W) (fit : 1/W ≤ firstObstruction Z) :
    ∀ᶠ n in atTop,
      let A := (4*mass Z^2+1)*W
      let L := Real.sqrt W
      let H := A/(32*octaveFloor)
      A < jointExcess (2^n) (u n) (octavePeak (2^n) (u n) L H)
        A (firstObstruction Z-1/W) (firstObstruction Z) :=
  (obstruction_scales_joint cuts data ht fail surplus hW fit).mono
    fun _ all => all W hW fit le_rfl

end PeriodicFlow
