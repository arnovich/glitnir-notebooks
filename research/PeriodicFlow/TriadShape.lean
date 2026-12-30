import PeriodicFlow.TriadDirection

/-! A near-maximal exchange requires the squared altitude to be close
to half the product of the two radii. -/
namespace PeriodicFlow

def TriadShapeRule : Prop :=
  ∀ A D B U : ℝ, 0 < D → 0 < B → 0 ≤ U →
    D*U ≤ (D-A)*B → 48*D*B < 196*A*U → 3*B < 7*U ∧ 7*U < 4*B

theorem triad_shape_rule : TriadShapeRule := by
  intro A D B U hd hb hu low high
  have tight : (7*(2*U-B))^2 < B^2 := by
    apply lt_of_mul_lt_mul_left _ hd.le
    linarith only [mul_lt_mul_of_pos_left high hb,mul_le_mul_of_nonneg_left low hu]
  rw [← sq_abs] at tight
  have h := abs_lt.mp ((sq_lt_sq₀ (abs_nonneg _) hb.le).mp tight)
  constructor <;> linarith only [h.1,h.2]

private theorem angle_near {v : Spectrum} (phys : PhysicalData v) {K : ℝ} {k q : RefGrid}
    (high : 99/100 < triadEfficiency K v k q) :
    99/100 * (frequency (k-q) * Real.sqrt (frequency k * frequency q)) <
      2 * |frequency k - frequency q| * triadAltitude k q := by
  rcases (triad_denominator_nonneg v k q).eq_or_lt with zero | pos
  · rw [triadEfficiency,← zero,div_zero] at high
    norm_num at high
  have gap := (lt_div_iff₀ pos).mp high
  rw [abs_mul,← mul_assoc,triadDenominator] at gap
  have hi := gap.trans_le (mul_le_mul
    (mul_le_mul_of_nonneg_left (signed_weight_lipschitz K k q) (by norm_num : (0:ℝ) ≤ 2))
    (triad_projection phys k q) (abs_nonneg _) (by positivity))
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ ‖v k‖ * ‖v (k-q)‖ * ‖v q‖ by positivity)
  linarith only [hi]

theorem triad_near_shape (rule : TriadShapeRule) {v : Spectrum} (phys : PhysicalData v)
    {K : ℝ} {k q : RefGrid} (high : 99/100 < triadEfficiency K v k q) :
    3*(frequency k * frequency q) < 7*triadAltitude k q^2 ∧
    7*triadAltitude k q^2 < 4*(frequency k * frequency q) := by
  have gap := angle_near phys high
  have hd := frequency_nonneg (k-q)
  have hb := mul_nonneg (frequency_nonneg k) (frequency_nonneg q)
  have sq := pow_lt_pow_left₀ gap (by positivity) (by decide : 2 ≠ 0)
  rw [mul_pow,mul_pow,Real.sq_sqrt hb,mul_pow,mul_pow,sq_abs] at sq
  have active : 0 < triadDenominator v k q := by
    refine (triad_denominator_nonneg v k q).lt_of_ne (fun zero => ?_)
    rw [triadEfficiency,← zero,div_zero] at high
    norm_num at high
  unfold triadDenominator at active
  have dpos := hd.lt_of_ne (fun z => by rw [← z] at active; simp at active)
  have bpos := hb.lt_of_ne (fun z => by rw [← z] at active; simp at active)
  apply rule ((frequency k-frequency q)^2) _ _ _ (sq_pos_of_pos dpos) bpos (sq_nonneg _)
  · linarith only [triad_altitude_identity k q,
      sq_nonneg (frequency (k-q)^2 - (frequency k - frequency q)^2)]
  linarith only [sq,mul_nonneg (sq_nonneg (frequency (k-q))) hb]

/-- Translating the pair one more step along the same line preserves
the transverse offset. Only the upper bound is needed. -/
theorem triad_altitude_step {k q l : RefGrid} (step : l-k = k-q) :
    triadAltitude l k ≤ triadAltitude k q := by
  by_cases same : k = q
  · have eq : l = k := sub_eq_zero.mp (by simpa [same] using step)
    simp [eq,same,triad_altitude_self]
  let a := (frequency k^2 - frequency q^2 - frequency (k-q)^2) / (2 * frequency (k-q)^2)
  have vec : refVector k = refVector q + refVector (k-q) := by
    rw [← ref_add,add_sub_cancel]
  have work := triad_altitude_minimal l k (a+1)
  rw [step,add_smul,one_smul,vec,add_sub_add_right_eq_sub] at work
  conv_rhs => rw [triadAltitude,ite_eq_right same]
  exact work

end PeriodicFlow
