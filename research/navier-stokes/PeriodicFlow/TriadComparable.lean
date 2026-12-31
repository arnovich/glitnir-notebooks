import PeriodicFlow.SignedExchange

/-! A scale-dependent strict improvement of the single-pair estimate.
The variables A, D and B stand for (x-y)², d² and xy, respectively. -/
namespace PeriodicFlow

def TriadComparableRule : Prop :=
  ∀ A D B δ : ℝ, 0 ≤ A → 0 < D → 0 ≤ B → 0 ≤ δ → δ ≤ 1 → δ*B ≤ D →
    δ*B*D^2 ≤ 16*(B*(D-2*A)^2 + A*(D-A)^2)

theorem triad_comparable_rule : TriadComparableRule := by
  intro A D B δ ha hd hb hp ho hc
  have one : 0 ≤ 16*B - 4*δ*B := by
    linarith only [hb,mul_le_mul_of_nonneg_right ho hb]
  have x := mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg ha (sq_nonneg (D-A)))
  have y := mul_nonneg (mul_nonneg hd.le one) (sq_nonneg (D-2*A))
  have z : 0 ≤ δ*B*(16*(3*A+D)*(3*A-2*D)^2 + 17*D^3) := by positivity
  apply le_of_mul_le_mul_left _ hd
  linarith only [x,y,z]

private theorem comparable_scalar (rule : TriadComparableRule) {x y d h δ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d) (hh : 0 ≤ h)
    (id : 4*d^2*h^2 = 4*d^2*y^2 - (x^2-y^2-d^2)^2)
    (pos : 0 ≤ δ) (one : δ ≤ 1) (comp : δ*(x*y) ≤ d^2) :
    2 * |x-y| * h ≤ (1-δ/32) * (d*Real.sqrt (x*y)) := by
  rcases hd.eq_or_lt with zero | hp
  · subst d
    have z : (x^2-y^2)^2 = 0 := by linarith only [id]
    simp [(sq_eq_sq₀ hx hy).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp z))]
  have low : 0 ≤ 1-δ/32 := by linarith only [one]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,sq_abs,mul_pow,mul_pow d,Real.sq_sqrt (mul_nonneg hx hy)]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  have pay := rule ((x-y)^2) (d^2) (x*y) δ (sq_nonneg _) (sq_pos_of_pos hp)
    (mul_nonneg hx hy) pos one comp
  have spare : 0 ≤ δ^2*d^4*(x*y) := by positivity
  linarith only [pay,spare,congrArg (fun z => (x-y)^2*z) id]

theorem triad_comparable_angle (rule : TriadComparableRule) (K : ℝ) (k q : RefGrid)
    {δ : ℝ} (pos : 0 ≤ δ) (one : δ ≤ 1) (comp : δ*(frequency k * frequency q) ≤ frequency (k-q)^2) :
    2 * |signedWeight K k - signedWeight K q| * triadAltitude k q ≤
      (1-δ/32) * (frequency (k-q) * Real.sqrt (frequency k * frequency q)) :=
  (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (signed_weight_lipschitz K k q) (by norm_num : (0:ℝ) ≤ 2))
    (triad_altitude_nonneg k q)).trans
    (comparable_scalar rule (frequency_nonneg _) (frequency_nonneg _) (frequency_nonneg _)
      (triad_altitude_nonneg k q) (triad_altitude_identity k q) pos one comp)

theorem triad_comparable_bound (rule : TriadComparableRule) {v : Spectrum} (phys : PhysicalData v) (K : ℝ) (k q : RefGrid)
    {δ : ℝ} (pos : 0 ≤ δ) (one : δ ≤ 1) (comp : δ*(frequency k * frequency q) ≤ frequency (k-q)^2) :
    2 * |(signedWeight K k - signedWeight K q) * triExchange v k q| ≤
      (1-δ/32) * (frequency (k-q) * Real.sqrt (frequency k * frequency q) *
        ‖v k‖ * ‖v (k-q)‖ * ‖v q‖) := by
  rw [abs_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (triad_projection phys k q) (by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (triad_comparable_angle rule K k q pos one comp) (norm_nonneg (v k)))
    (norm_nonneg (v (k-q)))) (norm_nonneg (v q))
  linarith only [h]

end PeriodicFlow
