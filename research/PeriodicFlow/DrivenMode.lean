import PeriodicFlow.RatField

/-! Exact rational mode lengths and eigenvalues for a driven comparison path.
The normalized length on shell two has an irrational factor, so its lower
bound uses 707/1000 ≤ 1/√2. -/
namespace PeriodicFlow

def drivenMode (d : ℚ) (v : QVec) (k : RefGrid) (c : ℚ) : Prop :=
  0 ≤ c ∧ (∑ j, (v j)^2) = c^2 ∧ (v = 0 ∨ waveSq k = d)

instance (d : ℚ) (v : QVec) (k : RefGrid) (c : ℚ) : Decidable (drivenMode d v k c) := by
  unfold drivenMode
  infer_instance

variable {S : Finset RefGrid} {u : QField} {m : RefGrid → ℚ} {d : ℚ}

theorem driven_lap (supp : ∀ k ∉ S, u k = 0)
    (rows : ∀ k ∈ S, drivenMode d (u k) k (m k)) :
    supportLap (qNorm u) = (d : ℝ) • qNorm u := by
  rw [q_lap, ← q_norm_scale]
  congr 1
  funext k
  rw [qLap, Pi.smul_apply]
  by_cases hk : k ∈ S
  · rcases (rows k hk).2.2 with zero | eigen
    · simp [zero]
    rw [eigen]
  simp [supp k hk]

theorem driven_mass (supp : ∀ k ∉ S, u k = 0)
    (rows : ∀ k ∈ S, drivenMode d (u k) k (m k)) :
    mass (qVel u) = ((∑ k ∈ S, m k : ℚ) : ℝ) := by
  rw [mass, tsum_eq_sum (s := S), Rat.cast_sum]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have h := rows k hk
    apply (sq_eq_sq₀ (norm_nonneg _) (Rat.cast_nonneg.mpr h.1)).mp
    rw [EuclideanSpace.norm_sq_eq]
    simp [qVel, oddVec, Complex.norm_ratCast, sq_abs]
    exact_mod_cast h.2.1
  intro k hk
  simp [qVel, supp k hk]

theorem driven_mass_same (supp : ∀ k ∉ S, u k = 0)
    (rows : ∀ k ∈ S, drivenMode 1 (u k) k (m k)) :
    mass (qNorm u) = mass (qVel u) := by
  suffices qNorm u = qVel u by rw [this]
  funext k
  by_cases hk : k ∈ S
  · rcases (rows k hk).2.2 with zero | eigen
    · simp [qNorm, qVel, inverseWeight, zero]
    have rate : frequency k = 1 := by
      apply (sq_eq_sq₀ (frequency_nonneg _) zero_le_one).mp
      rw [← wave_sq, eigen]
      norm_num
    simp [qNorm, inverseWeight, rate]
  simp [qNorm, qVel, inverseWeight, supp k hk]

theorem driven_mass_lower (supp : ∀ k ∉ S, u k = 0)
    (rows : ∀ k ∈ S, drivenMode 2 (u k) k (m k)) :
    707 / 1000 * mass (qVel u) ≤ mass (qNorm u) := by
  have v : ∀ k ∉ S, ‖qVel u k‖ = 0 := fun k hk => by simp [qVel, supp k hk]
  have z : ∀ k ∉ S, ‖qNorm u k‖ = 0 := fun k hk => by simp [q_off supp k hk]
  rw [mass, mass, tsum_eq_sum v, tsum_eq_sum z, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  rcases (rows k hk).2.2 with zero | eigen
  · simp [qNorm, qVel, inverseWeight, zero]
  have rate : frequency k ^ 2 = 2 := by rw [← wave_sq, eigen]; norm_num
  have pos : 0 < frequency k := by nlinarith [frequency_nonneg k]
  have lower : (707 / 1000 : ℝ) ≤ (frequency k)⁻¹ := by
    rw [← one_div, le_div_iff₀ pos]
    nlinarith [sq_nonneg (frequency k - 1000 / 707)]
  rw [qNorm, inverseWeight, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr pos.le)]
  exact mul_le_mul_of_nonneg_right lower (norm_nonneg _)

end PeriodicFlow
