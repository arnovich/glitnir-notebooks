import PeriodicFlow.TriBound

/-! The advecting mode p = k - q is solenoidal. Subtract any real
multiple of p from q before estimating the exchange. The optimal
multiple gives the altitude of the frequency triangle. -/
noncomputable section
namespace PeriodicFlow
open scoped InnerProductSpace

private def slope (k q : RefGrid) : ℝ :=
  (frequency k^2 - frequency q^2 - frequency (k-q)^2) / (2 * frequency (k-q)^2)

/-- Distance of q from the line through k-q. At k=q the advecting
coefficient is the zero mode and its exchange vanishes. -/
def triadAltitude (k q : RefGrid) : ℝ :=
  if k = q then 0 else ‖refVector q - slope k q • refVector (k-q)‖

theorem triad_altitude_self (k : RefGrid) : triadAltitude k k = 0 := by
  simp [triadAltitude]

theorem triad_altitude_nonneg (k q : RefGrid) : 0 ≤ triadAltitude k q := by
  unfold triadAltitude
  split
  · exact le_rfl
  · exact norm_nonneg _

private theorem mode_sum (k q : RefGrid) :
    refVector q + refVector (k-q) = refVector k := by
  rw [← ref_add, add_sub_cancel]

private theorem residual_sq (k q : RefGrid) (c : ℝ) :
    ‖refVector q - c • refVector (k-q)‖^2 =
      frequency q^2 - c * (frequency k^2 - frequency q^2 - frequency (k-q)^2) +
      c^2 * frequency (k-q)^2 := by
  have sq := norm_add_sq_real (refVector q) (refVector (k-q))
  rw [mode_sum] at sq
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold frequency
  rw [sq]
  ring

private theorem slope_eq {k q : RefGrid} (ne : k ≠ q) :
    2 * frequency (k-q)^2 * slope k q =
      frequency k^2 - frequency q^2 - frequency (k-q)^2 := by
  have hn : frequency (k-q) ≠ 0 := fun h => ne (sub_eq_zero.mp ((ref_length_zero _).mp h))
  unfold slope
  exact mul_div_cancel₀ _ (by positivity)

/-- The coefficient is the shortest possible projected derivative. -/
theorem triad_altitude_minimal (k q : RefGrid) (c : ℝ) :
    triadAltitude k q ≤ ‖refVector q - c • refVector (k-q)‖ := by
  by_cases ne : k = q
  · rw [ne,triad_altitude_self]
    exact norm_nonneg _
  rw [triadAltitude, ite_eq_right ne]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [residual_sq, residual_sq, ← slope_eq ne]
  linarith only [mul_nonneg (sq_nonneg (c - slope k q)) (sq_nonneg (frequency (k-q)))]

theorem triad_altitude_le (k q : RefGrid) :
    triadAltitude k q ≤ min (frequency k) (frequency q) := by
  apply le_min
  · simpa [mode_sum,frequency] using triad_altitude_minimal k q (-1)
  · simpa [frequency] using triad_altitude_minimal k q 0

/-- This polynomial identity uses only the three side lengths. -/
theorem triad_altitude_identity (k q : RefGrid) :
    4 * frequency (k-q)^2 * triadAltitude k q^2 =
      4 * frequency (k-q)^2 * frequency q^2 -
      (frequency k^2 - frequency q^2 - frequency (k-q)^2)^2 := by
  by_cases ne : k = q
  · simp [ne,frequency_zero]
  rw [triadAltitude,ite_eq_right ne,residual_sq,← slope_eq ne]
  ring

theorem triad_altitude_collinear {k q : RefGrid} (c : ℝ)
    (h : refVector q = c • refVector (k-q)) : triadAltitude k q = 0 :=
  le_antisymm ((triad_altitude_minimal k q c).trans_eq (norm_sub_eq_zero_iff.mpr h))
    (triad_altitude_nonneg k q)

theorem triad_projection {a : Spectrum} (data : PhysicalData a) (k q : RefGrid) :
    |triExchange a k q| ≤ triadAltitude k q * ‖a k‖ * ‖a (k-q)‖ * ‖a q‖ := by
  by_cases ne : k = q
  · subst k
    have zero : triExchange a q q = 0 := by linarith only [tri_swap data q q]
    simp [zero,triad_altitude_self]
  have proj : ⟪refVector k, a (k-q)⟫_ℂ =
      ⟪refVector q - slope k q • refVector (k-q), a (k-q)⟫_ℂ := by
    conv_lhs => arg 2; rw [← mode_sum k q]
    rw [inner_add_left,inner_sub_left,← Complex.coe_smul,inner_smul_left,data.div]
    simp
  change |-(Complex.I * ⟪refVector k, a (k-q)⟫_ℂ * ⟪a k, a q⟫_ℂ).re| ≤ _
  rw [proj,abs_neg,triadAltitude,ite_eq_right ne]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul]
  refine (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
  ring

theorem triad_collinear {a : Spectrum} (data : PhysicalData a) {k q : RefGrid} (c : ℝ)
    (h : refVector q = c • refVector (k-q)) : triExchange a k q = 0 := by
  have bound := triad_projection data k q
  rw [triad_altitude_collinear c h, zero_mul, zero_mul, zero_mul] at bound
  exact abs_nonpos_iff.mp bound

end PeriodicFlow
