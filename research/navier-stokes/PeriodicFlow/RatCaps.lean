import PeriodicFlow.RatMode

/-! Exact rational bounds for velocity and normalized residual modes, and
physical initial data from a finite odd transverse rational table. -/
namespace PeriodicFlow

/-- A nonnegative upper bound, checked by squaring over the rationals. -/
def capOK (d : ℚ) (v : QVec) (c : ℚ) : Prop :=
  0 ≤ c ∧ (∑ j, (v j)^2) ≤ c^2*d

instance (d : ℚ) (v : QVec) (c : ℚ) : Decidable (capOK d v c) := by
  unfold capOK
  infer_instance

private theorem cap_square {d c : ℚ} {v : QVec} (h : capOK d v c) :
    ‖oddVec v‖ ^ 2 ≤ (c : ℝ) ^ 2 * (d : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [oddVec, Complex.norm_ratCast, sq_abs]
  exact_mod_cast h.2

theorem cap_velocity {v : QVec} {c : ℚ} (h : capOK 1 v c) : ‖oddVec v‖ ≤ (c : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (Rat.cast_nonneg.mpr h.1)).mp
  simpa using cap_square h

theorem cap_normal {k : RefGrid} {v : QVec} {c : ℚ} (h : capOK (waveSq k) v c) :
    ‖(frequency k)⁻¹ • oddVec v‖ ≤ (c : ℝ) := by
  have hc : 0 ≤ (c : ℝ) := Rat.cast_nonneg.mpr h.1
  rcases (frequency_nonneg k).eq_or_lt with hz | hp
  · simpa [← hz] using hc
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_le_iff₀ hp, mul_comm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc hp.le)).mp
  rw [mul_pow, ← wave_sq]
  exact cap_square h

/-- Checking the stored rows suffices even if the table has unpaired zeros. -/
theorem rat_data {S : Finset RefGrid} {u : RefGrid → QVec}
    (supp : ∀ k ∉ S, u k = 0)
    (valid : ∀ k ∈ S, u (-k) = -(u k) ∧ dotK k (u k) = 0) :
    PhysicalData (fun k => oddVec (u k)) := by
  have odd (k : RefGrid) : u (-k) = -(u k) := by
    by_cases hk : k ∈ S
    · exact (valid k hk).1
    by_cases hn : -k ∈ S
    · simpa using congrArg Neg.neg (valid (-k) hn).1.symm
    rw [supp _ hn, supp _ hk, neg_zero]
  constructor
  · intro j
    apply summable_of_ne_finset_zero (s := S)
    intro k hk
    simp [supp k hk]
  · intro k j
    simp [oddVec, odd k]
  · intro k
    by_cases hk : k ∈ S
    · simp [odd_inner, (valid k hk).2]
    simp [supp k hk]
  · have hz : u 0 = 0 := neg_eq_self.mp (by simpa using (odd 0).symm)
    rw [hz, odd_zero]

end PeriodicFlow
