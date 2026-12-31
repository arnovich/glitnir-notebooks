import PeriodicFlow.TriadRegular

/-! Any first obstruction requires late, short bursts of the projected
triad convolution throughout each bounded range of large scales. -/
namespace PeriodicFlow
open Filter Set

theorem triad_late_burst {Z : Spectrum} {T U : ℝ} {u f : ℕ → ℝ → Spectrum}
    (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i)) (data : PhysicalData Z) (ht : 0 < T)
    (fail : ¬ LogRegular Z T) (hu : 0 < U) (before : U < firstObstruction Z)
    (rule : TriadAbsorbRule) (threshold : BurstThresholdRule) :
    ∃ W₀ : ℝ, 1 ≤ W₀ ∧ ∀ V : ℝ, ∀ᶠ n in atTop, ∀ W ∈ Icc W₀ V,
      ∃ j ∈ octaveGrid (Real.sqrt W) (((4*mass Z^2+1)*W)/(32*octaveFloor)),
        let R := 2^j*Real.sqrt W
        ∃ x y : ℝ, U ≤ x ∧ x < y ∧ y ≤ firstObstruction Z ∧ y-x ≤ 1/R^2 ∧
          octaveFloor/2 ≤ ∫ r in x..y, triadLoad (2^n) (u n) R r := by
  obtain ⟨_,last,spec⟩ := first_obstruction_spec cuts data ht fail
  obtain ⟨B,early⟩ := tri_rate_bound (fun i => (cuts i).shorten (before.le.trans last))
    data hu ((spec U).mpr before)
  let W₀ := max 1 ((B/(octaveFloor/2))^2)
  refine ⟨W₀,le_max_left _ _,fun V => ?_⟩
  have high := obstruction_late_peak cuts data ht fail hu before ((4*mass Z^2+1)*V)
  filter_upwards [early,high] with n small peak
  obtain ⟨x,mem,large⟩ := peak
  intro W hw
  have one : 1 ≤ W := (le_max_left _ _).trans hw.1
  have low := (small U ⟨hu.le,le_rfl⟩).trans ((div_le_iff₀ (half_pos octave_floor_pos)).mp
    (Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hw.1)))
  have big := (mul_le_mul_of_nonneg_left hw.2 (by positivity : 0 ≤ 4*mass Z^2+1)).trans_lt large
  let cut := (cuts n).shorten last
  by_contra none
  refine big.not_ge (triad_rate_from_band hu.le threshold cut data one low ?_ x
    ⟨mem.1.le,mem.2⟩).le
  intro t tmem j hj
  have highR : Real.sqrt W ≤ 2^j*Real.sqrt W :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num))
  have hr := (Real.sqrt_pos.mpr (zero_lt_one.trans_le one)).trans_le highR
  by_contra! reach
  obtain ⟨a,b,ha,ab,hb,len,cost⟩ := triad_window rule cut data hu.le tmem.1 tmem.2 hr
    octave_floor_pos (triad_base hr low highR) reach
  exact none ⟨j,hj,a,b,ha,ab,hb.trans tmem.2,len,cost⟩

end PeriodicFlow
