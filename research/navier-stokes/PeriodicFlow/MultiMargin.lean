import PeriodicFlow.MultiBeyond

/-! Quantitative comparisons in the research note. Distances refer to
the initial Fourier spectra, with the same perturbation allowance as the
global regularity theorem. -/
namespace PeriodicFlow

theorem multi_tenfold : mass (inverseWeight (multiCenter 300)) =
    10 * mass (inverseWeight (multiCenter 3)) := by
  rw [multi_mass,multi_mass,show (↑(300:ℕ) : ℝ) = 10^2 * (↑(3:ℕ) : ℝ) by norm_num,
    Real.sqrt_mul (by positivity),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 10)]
  ring

theorem multi_family_distance (n : ℕ) {Y P : Spectrum}
    (hy : PhysicalData Y) (hp : PhysicalData P)
    (near : mass (inverseWeight Y - inverseWeight (multiCenter (3*n))) ≤ 3/16)
    (simple : ¬ FullSpan P ∨ ∃ d : ℝ, ∀ k, P k ≠ 0 → frequency k ^ 2 = d) :
    2 * Real.sqrt (3*(n:ℝ))/3 - 3/16 ≤ mass (inverseWeight Y - inverseWeight P) := by
  let Z := multiCenter (3*n)
  have data : PhysicalData Z := physical_data_sum multi_wave_data
  have third : mass (inverseWeight Z) = 3 * (n * multiSlope (3*n)) := by
    unfold Z multiCenter
    rw [multi_part,Finset.card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  have low : n * multiSlope (3*n) ≤ mass (inverseWeight Z - inverseWeight P) := by
    rcases simple with plane | ⟨d,shell⟩
    · exact multi_plane n hp plane
    have count : (n:ℝ) ≤ ((3*n-1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 3*n-1 by omega)
    exact (mul_le_mul_of_nonneg_right count (show 0 ≤ multiSlope (3*n) by
      unfold multiSlope; positivity)).trans (multi_shell (3*n) hp shell)
  have one := ((multi_series data).of_norm.sub (multi_series hy).of_norm).norm
  have two := ((multi_series hy).of_norm.sub (multi_series hp).of_norm).norm
  have tri := (mass_add (inverseWeight Z - inverseWeight Y) (inverseWeight Y - inverseWeight P) one two).2
  rw [sub_add_sub_cancel] at tri
  have symm : mass (inverseWeight Z - inverseWeight Y) = mass (inverseWeight Y - inverseWeight Z) :=
    tsum_congr fun t => norm_sub_rev (inverseWeight Z t) (inverseWeight Y t)
  rw [symm] at tri
  change mass (inverseWeight Y - inverseWeight Z) ≤ 3/16 at near
  unfold Z at third
  rw [multi_mass,Nat.cast_mul,Nat.cast_ofNat] at third
  linarith only [tri,near,low,third]

end PeriodicFlow
