import PeriodicFlow.LogExist
import PeriodicFlow.TriadDecay
import PeriodicFlow.TriadPass

/-! A common choice of inverse time scale, independent of both the
observation time and the subsequence of Galerkin resolutions. -/
namespace PeriodicFlow
open Filter Set

variable {Z : Spectrum} {T : ℝ}

theorem triad_regular_iff {u f : ℕ → ℝ → Spectrum} (cuts : ∀ i, LogCut (2^i) T Z (u i) (f i))
    (data : PhysicalData Z) (ht : 0 < T) (rule : TriadAbsorbRule)
    (threshold : BurstThresholdRule) :
    LogRegular Z T ↔ ∃ W : ℝ, 1 ≤ W ∧ ∃ᶠ n in atTop,
      viscRate (2^n) (u n) 0 ≤ Real.sqrt W * (octaveFloor/2) ∧ TriadTest Z (2^n) (u n) T W := by
  constructor
  · intro reg
    obtain ⟨W,hw,event⟩ := regular_triad_test cuts data ht reg
    refine ⟨W,hw,event.frequently.mono ?_⟩
    intro n all
    obtain ⟨low,cap⟩ := all W le_rfl
    refine ⟨low,?_⟩
    intro j _ R x y hx xy hy _
    exact cap (2^j*Real.sqrt W) (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (by norm_num)))
      x y hx xy hy
  rintro ⟨W,hw,often⟩
  by_contra fail
  obtain ⟨pos,last,_⟩ := first_obstruction_spec cuts data ht fail
  have high := obstruction_late_peak cuts data ht fail (half_pos pos) (half_lt_self pos)
    ((4*mass Z^2+1)*W)
  obtain ⟨n,⟨low,pass⟩,x,mem,large⟩ := (often.and_eventually high).exists
  exact large.not_ge (triad_rate_bound rule threshold (cuts n) data hw low pass x
    ⟨((half_pos pos).trans mem.1).le,mem.2.trans last⟩).le

theorem triad_continuation (data : PhysicalData Z) (ht : 0 < T)
    (rule : TriadAbsorbRule) (threshold : BurstThresholdRule) :
    LogRegular Z T ↔ ∃ u f : ℕ → ℝ → Spectrum,
      (∀ i, LogCut (2^i) T Z (u i) (f i)) ∧ ∃ W : ℝ, 1 ≤ W ∧ ∃ᶠ n in atTop,
        viscRate (2^n) (u n) 0 ≤ Real.sqrt W * (octaveFloor/2) ∧ TriadTest Z (2^n) (u n) T W := by
  constructor
  · intro reg
    choose u f cuts using fun n : ℕ => log_exists (N := (2:ℝ)^n) data (by positivity) ht.le
    exact ⟨u,f,cuts,(triad_regular_iff cuts data ht rule threshold).mp reg⟩
  rintro ⟨u,f,cuts,check⟩
  exact (triad_regular_iff cuts data ht rule threshold).mpr check

end PeriodicFlow
