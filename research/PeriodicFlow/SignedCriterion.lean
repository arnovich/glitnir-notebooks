import PeriodicFlow.RegularUpperBound
import PeriodicFlow.SignedObstruction

/-! The cutoff criterion with coefficient two applies to every admissible
field and every exact sequence of spherical Galerkin solves. -/
namespace PeriodicFlow
open Filter Set

theorem twice_iff {Z : Spectrum} {T A : ℝ} {z g : ℕ → ℝ → Spectrum}
    (cuts : ∀ i : ℕ, LogCut (2^i) T Z (z i) (g i))
    (data : PhysicalData Z) (ht : 0 < T) (ha : 0 ≤ A) (K : ℝ) :
    LogRegular Z T ↔ ∃ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) T,
      triPrefix (2^n) (z n) A t ≤ 2 * Real.log ((n:ℝ)+1) + K := by
  constructor
  · intro reg
    obtain ⟨C,bound⟩ := tri_upper cuts data ht reg A
    refine Eventually.frequently ?_
    have grow : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ)
        tendsto_natCast_atTop_atTop)
    filter_upwards [bound,grow.eventually_ge_atTop (C-K)] with n low large
    intro t mem
    have nn := Real.log_nonneg (show (1:ℝ) ≤ n + 1 from le_add_of_nonneg_left (Nat.cast_nonneg _))
    linarith only [low t mem,large,nn]
  intro rare
  by_contra fail
  obtain ⟨_,low,t,mem,high⟩ :=
    (rare.and_eventually (twice_surplus cuts data ht fail ha K)).exists
  exact high.not_ge (low t mem)

theorem twice_global_iff {A : ℝ} (ha : 0 ≤ A) :
    (∀ Z, PhysicalData Z → NoBlowup (field Z)) ↔
    ∀ Z, PhysicalData Z → ∀ z g : ℕ → ℝ → Spectrum,
      (∀ i : ℕ, LogCut (2^i) 1 Z (z i) (g i)) →
      ∃ᶠ n : ℕ in atTop, ∀ t ∈ Icc (0:ℝ) 1,
        triPrefix (2^n) (z n) A t ≤ 2 * Real.log ((n:ℝ)+1) := by
  rw [log_unit_iff]
  constructor
  · intro all Z data z g cuts
    have reg := (log_characterization data zero_lt_one).mpr (all Z data)
    simpa only [add_zero] using (twice_iff cuts data zero_lt_one ha 0).mp reg
  intro bound Z data
  choose z g cuts using fun i : ℕ => log_exists data (by positivity : (0:ℝ) < 2^i) zero_le_one
  apply (log_characterization data zero_lt_one).mp
  exact (twice_iff cuts data zero_lt_one ha 0).mpr (by
    simpa only [add_zero] using bound Z data z g cuts)

end PeriodicFlow
