import PeriodicFlow.TriadComparable
import PeriodicFlow.TriadShape

/-! A constant-scale gap independent of path length for a sequence
reusing the same advecting mode. The test only needs the first and last
efficiencies. Intermediate steps need not be active or monotone. -/
namespace PeriodicFlow

private theorem near_short (rule : TriadComparableRule) {v : Spectrum} (phys : PhysicalData v)
    {K : ℝ} {k q : RefGrid} (high : 99/100 < triadEfficiency K v k q) :
    frequency (k-q) < 3/4 * frequency q := by
  by_contra! long
  have tri : frequency k ≤ frequency q + frequency (k-q) := ref_length_add k q
  have comp : 8/25*(frequency k * frequency q) ≤ frequency (k-q)^2 := by
    have d := frequency_nonneg (k-q)
    have x : frequency k ≤ 7/3 * frequency (k-q) := by linarith only [tri,long]
    have y : frequency q ≤ 4/3 * frequency (k-q) := by linarith only [long]
    linarith only [mul_le_mul x y (frequency_nonneg _) (by positivity),sq_nonneg (frequency (k-q))]
  have up := triad_comparable_bound rule phys K k q (by norm_num) (by norm_num) comp
  rcases (triad_denominator_nonneg v k q).eq_or_lt with zero | pos
  · rw [triadEfficiency,← zero,div_zero] at high
    norm_num at high
  have work := (lt_div_iff₀ pos).mp high
  unfold triadDenominator at work
  linarith only [work,up]

theorem triad_fixed_gap (size : TriadComparableRule) (shape : TriadShapeRule)
    {v : ℕ → Spectrum} (phys : ∀ i, PhysicalData (v i)) (K : ℕ → ℝ)
    (q : ℕ → RefGrid) {L : ℕ} (start : 0 < frequency (q 0))
    (cross : 2*frequency (q 0) ≤ frequency (q (L+1)))
    (same : ∀ i < L, q (i+2) - q (i+1) = q (i+1) - q i) :
    triadEfficiency (K 0) (v 0) (q 1) (q 0) ≤ 99/100 ∨
    triadEfficiency (K L) (v L) (q (L+1)) (q L) ≤ 99/100 := by
  by_contra! near
  have run (j : ℕ) (hj : j ≤ L) :
      q (j+1) - q j = q 1 - q 0 ∧ triadAltitude (q (j+1)) (q j) ≤ triadAltitude (q 1) (q 0) := by
    induction j with
    | zero => exact ⟨rfl,le_rfl⟩
    | succ i ih =>
      have s := same i hj
      have prior := ih (Nat.le_of_succ_le hj)
      exact ⟨s.trans prior.1,(triad_altitude_step s).trans prior.2⟩
  obtain ⟨step,flat⟩ := run L le_rfl
  have d := near_short size (phys 0) near.1
  have first : frequency (q 1) ≤ 7/4 * frequency (q 0) := by
    have h : frequency (q 1) ≤ frequency (q 0) + frequency (q 1 - q 0) := ref_length_add _ _
    linarith only [h,d]
  have last : 5/4 * frequency (q 0) ≤ frequency (q L) := by
    have h : frequency (q (L+1)) ≤ frequency (q L) + frequency (q (L+1) - q L) := ref_length_add _ _
    rw [step] at h
    linarith only [h,cross,d]
  have small := (triad_near_shape shape (phys 0) near.1).2
  have large := (triad_near_shape shape (phys L) near.2).1
  linarith only [small,large,pow_le_pow_left₀ (triad_altitude_nonneg _ _) flat 2,
    mul_le_mul_of_nonneg_right first start.le,
    mul_le_mul cross last (by positivity) (frequency_nonneg _),sq_nonneg (frequency (q 0))]

end PeriodicFlow
