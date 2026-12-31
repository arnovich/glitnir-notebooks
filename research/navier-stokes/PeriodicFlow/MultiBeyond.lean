import PeriodicFlow.MultiDistance
import PeriodicFlow.MultiInteraction

/-! Any prescribed separation from planar and single-shell fields can
be achieved throughout a closed ball of radius 3/16. The center has
nonzero projected nonlinear forcing at an initially absent frequency. -/
namespace PeriodicFlow

theorem multi_beyond (R : ℝ) : ∃ Z : Spectrum, PhysicalData Z ∧ R < mass (inverseWeight Z) ∧
    (let k := axisKey 0 1 + axisKey 1 32
     Z k = 0 ∧ flux refDirection Z k ≠ 0) ∧
    (∀ w : Wind, SpatialPerturbation (3/16) w → NoBlowup (field Z + w)) ∧
    ∀ Y : Spectrum, PhysicalData Y → mass (inverseWeight Y - inverseWeight Z) ≤ 3/16 →
      FullSpan Y ∧ ∀ P : Spectrum, PhysicalData P →
        (¬ FullSpan P ∨ ∃ d : ℝ, ∀ k, P k ≠ 0 → frequency k ^ 2 = d) →
        R < mass (inverseWeight Y - inverseWeight P) := by
  obtain ⟨n,high⟩ := exists_nat_gt ((3*(|R|+1))^2)
  have hn : 0 < n := by exact_mod_cast (sq_nonneg _).trans_lt high
  let Z := multiCenter (3*n)
  have data : PhysicalData Z := physical_data_sum multi_wave_data
  have large : 3*(|R|+1) < mass (inverseWeight Z) := by
    unfold Z
    rw [multi_mass,Nat.cast_mul,Nat.cast_ofNat]
    have sq : (3*(|R|+1))^2 < 3*(n:ℝ) := by linarith only [high,Nat.cast_nonneg (α := ℝ) n]
    have gt := Real.sqrt_lt_sqrt (sq_nonneg _) sq
    rw [Real.sqrt_sq (by positivity)] at gt
    linarith only [gt,Real.sqrt_nonneg (3*(n:ℝ))]
  have eq : mass (inverseWeight Z) = 3 * (n * multiSlope (3*n)) := by
    unfold Z multiCenter
    rw [multi_part,Finset.card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
  refine ⟨Z,data,by linarith only [large,le_abs_self R,abs_nonneg R],
    multi_first (N := 3*n) (by omega),multi_family _,?_⟩
  intro Y hy near
  have far (P : Spectrum) (hp : PhysicalData P)
      (simple : ¬ FullSpan P ∨ ∃ d : ℝ, ∀ k, P k ≠ 0 → frequency k ^ 2 = d) :
      |R| < mass (inverseWeight Y - inverseWeight P) := by
    have low : n * multiSlope (3*n) ≤ mass (inverseWeight Z - inverseWeight P) := by
      rcases simple with plane | ⟨d,shell⟩
      · exact multi_plane n hp plane
      have count : (n:ℝ) ≤ ((3*n-1 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 3*n-1 by omega)
      exact (mul_le_mul_of_nonneg_right count (show 0 ≤ multiSlope (3*n) by
        unfold multiSlope; positivity)).trans (multi_shell (3*n) hp shell)
    have one := ((multi_series data).of_norm.sub (multi_series hy).of_norm).norm
    have two := ((multi_series hy).of_norm.sub (multi_series hp).of_norm).norm
    have add := (mass_add (inverseWeight Z - inverseWeight Y) (inverseWeight Y - inverseWeight P) one two).2
    rw [sub_add_sub_cancel] at add
    have symm : mass (inverseWeight Z - inverseWeight Y) = mass (inverseWeight Y - inverseWeight Z) :=
      tsum_congr fun t => norm_sub_rev (inverseWeight Z t) (inverseWeight Y t)
    linarith only [low,large,eq,near,add,symm]
  refine ⟨?_,fun P hp simple => (le_abs_self R).trans_lt (far P hp simple)⟩
  by_contra plane
  have no := far Y hy (.inl plane)
  simp [mass] at no
  exact (abs_nonneg R).not_gt no

end PeriodicFlow
