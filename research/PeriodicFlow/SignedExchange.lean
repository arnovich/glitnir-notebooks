import PeriodicFlow.NeighbourBalance
import PeriodicFlow.SignedWeights
import PeriodicFlow.TriadProjection

/-! The radial difference and the solenoidal projection cannot both
be maximal. The factor 1/2 comes from their joint geometry. -/
namespace PeriodicFlow
open Set

def SignedAngleRule : Prop :=
  ∀ x y d h : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ d → 0 ≤ h →
    4*d^2*h^2 = 4*d^2*y^2 - (x^2-y^2-d^2)^2 →
    2 * |x-y| * h ≤ d*Real.sqrt (x*y)

theorem signed_angle_rule : SignedAngleRule := by
  intro x y d h hx hy hd hh id
  rcases hd.eq_or_lt with zero | pos
  · subst d
    have eq : x^2 = y^2 := by
      have z : (x^2-y^2)^2 = 0 := by linarith only [id]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp z)
    simp [(sq_eq_sq₀ hx hy).mp eq]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_abs,mul_pow d,Real.sq_sqrt (mul_nonneg hx hy)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  have rem := mul_nonneg (mul_nonneg hx hy) (sq_nonneg (d^2-2*(x-y)^2))
  have side := mul_nonneg (sq_nonneg (x-y)) (sq_nonneg (d^2-(x-y)^2))
  linarith only [rem,side,congrArg (fun z => (x-y)^2*z) id]

theorem signed_weight_lipschitz (K : ℝ) (k q : RefGrid) :
    |signedWeight K k - signedWeight K q| ≤ |frequency k - frequency q| := by
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le le_rfl ?_)
  rw [sub_sub_sub_cancel_left,abs_sub_comm]

theorem signed_angle (rule : SignedAngleRule) (K : ℝ) (k q : RefGrid) :
    2 * |signedWeight K k - signedWeight K q| * triadAltitude k q ≤
      frequency (k-q) * Real.sqrt (frequency k * frequency q) := by
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (signed_weight_lipschitz K k q) (by norm_num : (0:ℝ) ≤ 2))
    (triad_altitude_nonneg k q)).trans
    (rule _ _ _ _ (frequency_nonneg _) (frequency_nonneg _) (frequency_nonneg _)
      (triad_altitude_nonneg k q) (triad_altitude_identity k q))

theorem signed_pair_bound (rule : SignedAngleRule) {v : Spectrum} (phys : PhysicalData v)
    (K : ℝ) (k q : RefGrid) :
    2 * |(signedWeight K k - signedWeight K q) * triExchange v k q| ≤
      frequency (k-q) * Real.sqrt (frequency k * frequency q) * ‖v k‖ * ‖v (k-q)‖ * ‖v q‖ := by
  rw [abs_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (triad_projection phys k q) (by positivity)).trans ?_
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (signed_angle rule K k q) (norm_nonneg _))
    (norm_nonneg _)) (norm_nonneg _)

theorem signed_exchange_deriv {N T t : ℝ} {Z : Spectrum} {u f : ℝ → Spectrum}
    (cut : LogCut N T Z u f) (data : PhysicalData Z) (hn : 0 < N)
    (ht : t ∈ Ioo (0:ℝ) T) (K : ℝ) :
    HasDerivAt (bandStock N u (fun k => Real.sqrt (signedWeight K k)))
      (signedExchange N K (velocity frequency (u t)) -
        2 * bandDiss N u (fun k => Real.sqrt (signedWeight K k)) t) t := by
  rw [← signed_exchange cut data hn (Ioo_subset_Icc_self ht),← mul_sub]
  simpa only [Real.sq_sqrt (signed_weight_nonneg _ _)] using
    band_stock_deriv cut ht (fun k => Real.sqrt (signedWeight K k))

end PeriodicFlow
