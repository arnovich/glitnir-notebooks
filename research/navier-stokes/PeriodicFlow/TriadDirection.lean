import PeriodicFlow.SignedExchange

/-! Resolve the signed pair bound along the actual polarization of the
transporting coefficient. Zero denominators give efficiency zero. -/
noncomputable section
namespace PeriodicFlow
open scoped InnerProductSpace

def triadUnit (z : RefSpace) := ‖z‖⁻¹ • z

theorem triad_unit_bound (z : RefSpace) : ‖triadUnit z‖ ≤ 1 := by
  by_cases zero : z = 0
  · simp [zero,triadUnit]
  rw [triadUnit,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr zero)]

private theorem unit_recover (z : RefSpace) : (‖z‖ : ℂ) • triadUnit z = z := by
  by_cases zero : z = 0
  · simp [zero]
  rw [Complex.coe_smul,triadUnit,smul_inv_smul₀ (norm_ne_zero_iff.mpr zero)]

private def transverse (k q : RefGrid) : RefSpace :=
  if k = q then 0 else
    refVector q - ((frequency k^2 - frequency q^2 - frequency (k-q)^2) /
      (2 * frequency (k-q)^2)) • refVector (k-q)

def triadDirection (k q : RefGrid) := triadUnit (transverse k q)

private theorem transverse_norm (k q : RefGrid) : ‖transverse k q‖ = triadAltitude k q := by
  by_cases h : k = q
  · simp [transverse,h,triad_altitude_self]
  rw [transverse,triadAltitude,ite_eq_right h,ite_eq_right h]
  rfl

def triadDenominator (v : Spectrum) (k q : RefGrid) :=
  frequency (k-q) * Real.sqrt (frequency k * frequency q) * ‖v k‖ * ‖v (k-q)‖ * ‖v q‖

theorem triad_denominator_nonneg (v : Spectrum) (k q : RefGrid) :
    0 ≤ triadDenominator v k q := by
  unfold triadDenominator
  have := frequency_nonneg (k-q)
  positivity

def triadEfficiency (K : ℝ) (v : Spectrum) (k q : RefGrid) :=
  2 * |(signedWeight K k - signedWeight K q) * triExchange v k q| / triadDenominator v k q

theorem triad_efficiency_nonneg (K : ℝ) (v : Spectrum) (k q : RefGrid) :
    0 ≤ triadEfficiency K v k q := div_nonneg (by positivity) (triad_denominator_nonneg _ _ _)

private theorem directional_kernel {v : Spectrum} (phys : PhysicalData v) (k q : RefGrid) :
    |triExchange v k q| ≤ triadAltitude k q * ‖v k‖ * ‖v (k-q)‖ * ‖v q‖ *
      ‖⟪triadDirection k q, triadUnit (v (k-q))⟫_ℂ‖ := by
  by_cases h : k = q
  · have zero : triExchange v q q = 0 := by linarith only [tri_swap phys q q]
    simp [h,zero,triad_altitude_self]
  have proj : ⟪refVector k, v (k-q)⟫_ℂ = ⟪transverse k q, v (k-q)⟫_ℂ := by
    conv_lhs => arg 2; rw [← sub_add_cancel k q,ref_add]
    rw [transverse,ite_eq_right h,inner_add_left,inner_sub_left,← Complex.coe_smul,
      inner_smul_left,phys.div]
    simp
  have scale : ‖⟪transverse k q, v (k-q)⟫_ℂ‖ =
      triadAltitude k q * ‖v (k-q)‖ * ‖⟪triadDirection k q, triadUnit (v (k-q))⟫_ℂ‖ := by
    conv_lhs => rw [← unit_recover (transverse k q),← unit_recover (v (k-q))]
    rw [inner_smul_left,inner_smul_right,Complex.conj_ofReal,norm_mul,norm_mul,
      Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      Real.norm_of_nonneg (norm_nonneg _),transverse_norm,triadDirection,mul_assoc]
  change |-(Complex.I * ⟪refVector k, v (k-q)⟫_ℂ * ⟪v k, v q⟫_ℂ).re| ≤ _
  rw [abs_neg,proj]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
  refine (mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)).trans_eq ?_
  rw [scale]
  ring

theorem triad_direction_bound (rule : SignedAngleRule) {v : Spectrum}
    (phys : PhysicalData v) (K : ℝ) (k q : RefGrid) :
    triadEfficiency K v k q ≤ ‖⟪triadDirection k q, triadUnit (v (k-q))⟫_ℂ‖ := by
  unfold triadEfficiency
  rcases (triad_denominator_nonneg v k q).eq_or_lt with zero | pos
  · rw [← zero,div_zero]
    exact norm_nonneg _
  rw [div_le_iff₀ pos,abs_mul,← mul_assoc,triadDenominator]
  refine (mul_le_mul_of_nonneg_left (directional_kernel phys k q) (by positivity)).trans ?_
  have h := mul_le_mul_of_nonneg_right (signed_angle rule K k q)
    (show 0 ≤ ‖v k‖ * ‖v (k-q)‖ * ‖v q‖ * ‖⟪triadDirection k q, triadUnit (v (k-q))⟫_ℂ‖ by positivity)
  linarith only [h]

end PeriodicFlow
