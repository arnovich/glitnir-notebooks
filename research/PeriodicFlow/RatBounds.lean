import PeriodicFlow.RatField

/-! Lift finitely many exact norm checks to bounds on full lattice sums. -/
namespace PeriodicFlow

theorem q_norm_bound (S : Finset RefGrid) (u : QField) (c : RefGrid → ℚ)
    (supp : ∀ k ∉ S, qNorm u k = 0)
    (ok : ∀ k ∈ S, capOK (waveSq k) (u k) (c k)) :
    mass (qNorm u) ≤ ((∑ k ∈ S, c k : ℚ) : ℝ) := by
  rw [mass, tsum_eq_sum (s := S) (fun k hk => by rw [supp k hk, norm_zero]), Rat.cast_sum]
  exact Finset.sum_le_sum fun k hk => cap_normal (ok k hk)

theorem q_vel_bound (S : Finset RefGrid) (u : QField) (c : RefGrid → ℚ)
    (supp : ∀ k ∉ S, u k = 0) (ok : ∀ k ∈ S, capOK 1 (u k) (c k)) :
    mass (qVel u) ≤ ((∑ k ∈ S, c k : ℚ) : ℝ) := by
  rw [mass, tsum_eq_sum (s := S) (fun k hk => by simp [qVel, supp k hk]), Rat.cast_sum]
  exact Finset.sum_le_sum fun k hk => cap_velocity (ok k hk)

end PeriodicFlow
