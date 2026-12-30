import PeriodicFlow.BurstExcess
import PeriodicFlow.RegularUpperBound

/-! No high octave can be inherited above threshold from a fixed
smooth prefix. A later active octave must cross both levels after
that prefix, even if its frequency depends on the cutoff and time. -/
namespace PeriodicFlow
open Filter Set

theorem octave_enstrophy (N R : ℝ) (u : ℝ → Spectrum) (t : ℝ) :
    R * criticalBand N R (2*R) u t ≤ viscRate N u t := by
  unfold criticalBand viscRate
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  split
  · rename_i mem
    rw [← mul_assoc, sq (frequency k)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right mem.1.le (frequency_nonneg k)) (sq_nonneg _)
  rw [mul_zero]
  positivity

variable {Z : Spectrum} {T : ℝ} {u f : ℕ → ℝ → Spectrum}

theorem octave_initial (data : PhysicalData Z) :
    ∃ L : ℝ, 0 < L ∧ ∀ {n : ℕ} {v g : ℝ → Spectrum} {S : ℝ},
      LogCut (2^n) S Z v g → 0 ≤ S →
      ∀ R : ℝ, L ≤ R → criticalBand (2^n) R (2*R) v 0 ≤ octaveFloor := by
  have pos := octave_floor_pos
  have big : 0 < (mass (velocity frequency Z)^2 + 1)/octaveFloor := by positivity
  refine ⟨_,big,?_⟩
  intro n v g S cut _ R large
  apply le_of_mul_le_mul_left _ (big.trans_le large)
  refine (octave_enstrophy _ _ _ _).trans ((transit_initial cut data).trans ?_)
  exact (le_add_of_nonneg_right zero_le_one).trans ((div_le_iff₀ pos).mp large)

variable (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z)
    (ht : 0 < T) (fail : ¬ LogRegular Z T) {a U ε : ℝ}
include cuts data ht fail

private theorem octave_left_large (ha : 0 < a) (L : ℝ) :
    ∀ᶠ n in atTop, L ≤ a*Real.sqrt (farDrain (2^n) (u n) (firstObstruction Z)) := by
  filter_upwards [first_drain_large cuts data ht fail ((L/a)^2)] with n large
  rw [← div_le_iff₀' ha]
  exact Real.le_sqrt_of_sq_le large

theorem first_octave_initial (ha : 0 < a) :
    ∀ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      ∀ R : ℝ, a*Real.sqrt P ≤ R → criticalBand (2^n) R (2*R) (u n) 0 ≤ octaveFloor := by
  obtain ⟨L,_,bound⟩ := octave_initial data
  filter_upwards [octave_left_large cuts data ht fail ha L] with n large
  exact fun R hr => bound (cuts n) ht.le R (large.trans hr)

/-- Every fixed smooth prefix admits an arbitrarily small common upper
bound at all radii beyond the growing left edge. -/
theorem first_octave_prefix (ha : 0 < a) (hu : U < firstObstruction Z) (he : 0 < ε) :
    ∀ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      ∀ t ∈ Icc (0:ℝ) U, ∀ R : ℝ, a*Real.sqrt P ≤ R →
        criticalBand (2^n) R (2*R) (u n) t ≤ ε := by
  obtain ⟨pos,last,spec⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨V,hV,before⟩ := exists_between (max_lt pos hu)
  obtain ⟨B,rate⟩ := tri_rate_bound (fun i => (cuts i).shorten (before.le.trans last))
    data ((le_max_left _ _).trans_lt hV) ((spec V).mpr before)
  filter_upwards [rate,octave_left_large cuts data ht fail ha (max 1 (B/ε))]
    with n bound large
  intro _ t mem R hr
  have high := large.trans hr
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le ((le_max_left _ _).trans high))
  refine (octave_enstrophy _ _ _ _).trans ((bound t ?_).trans ?_)
  · exact ⟨mem.1,mem.2.trans ((le_max_right _ _).trans hV.le)⟩
  exact (div_le_iff₀ he).mp ((le_max_right _ _).trans high)

/-- Each above-floor event requires a complete rise in its own octave,
on an interval later than U. -/
theorem first_octave_rise (ha : 0 < a) (hu : U < firstObstruction Z) :
    ∀ᶠ n in atTop,
      let P := farDrain (2^n) (u n) (firstObstruction Z)
      ∀ t ∈ Icc (0:ℝ) (firstObstruction Z), ∀ R : ℝ, a*Real.sqrt P ≤ R →
        let H := criticalBand (2^n) R (2*R) (u n)
        octaveFloor < H t → ∃ r v : ℝ, 0 ≤ r ∧ U < r ∧ r < v ∧ v ≤ t ∧
          H r = octaveFloor/2 ∧ H v = octaveFloor ∧
          ∀ x ∈ Icc r v, octaveFloor/2 ≤ H x ∧ H x ≤ octaveFloor := by
  obtain ⟨pos,last,_⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨V,hV,before⟩ := exists_between (max_lt pos hu)
  have hv := (le_max_left _ _).trans hV.le
  filter_upwards [first_octave_prefix cuts data ht fail ha before (half_pos octave_floor_pos)]
    with n quiet
  intro _ t mem R hr _ high
  have vt : V ≤ t := le_of_not_gt fun h =>
    high.not_ge ((quiet t ⟨mem.1,h.le⟩ R hr).trans (half_le_self octave_floor_pos.le))
  have cont := (critical_band_cont (cuts n) R (2*R)).mono
    (Icc_subset_Icc hv (mem.2.trans last))
  obtain ⟨r,v,vr,rise⟩ := burst_cross cont vt octave_floor_pos
    (quiet V ⟨hv,le_rfl⟩ R hr) high.le
  exact ⟨r,v,hv.trans vr,((le_max_right _ _).trans_lt hV).trans_le vr,rise⟩

end PeriodicFlow
