import PeriodicFlow.RefinementCriterion

/-! Upper bounds for inverse powers of the nonzero lattice frequencies. -/
noncomputable section
namespace PeriodicFlow

def viscWeight (N : ℝ) : ℝ :=
  ∑ k ∈ (log_finite N).toFinset, (frequency k)⁻¹ ^ 2

private def viscCube (r : ℕ) : Finset RefGrid :=
  Fintype.piFinset fun _ => Finset.Icc (-(r : ℤ)) (r : ℤ)

private theorem visc_cube_card (r : ℕ) :
    ((viscCube r).card : ℝ) = (2 * (r : ℝ) + 1)^3 := by
  rw [viscCube, Fintype.card_piFinset_const, Int.card_Icc,
    show ((r : ℤ) + 1 - -r).toNat = 2 * r + 1 by omega]
  push_cast
  rfl

private theorem visc_cube_mem (r : ℕ) (k : RefGrid) :
    k ∈ viscCube r ↔ ∀ j, |(k j : ℝ)| ≤ r := by
  rw [viscCube, Fintype.mem_piFinset]
  apply forall_congr'
  intro j
  rw [Finset.mem_Icc, abs_le]
  norm_cast

private theorem visc_ball_subset (r : ℕ) :
    (log_finite r).toFinset ⊆ viscCube r := by
  intro k hk
  apply (visc_cube_mem r k).mpr
  intro j
  rw [← Complex.norm_intCast]
  exact (PiLp.norm_apply_le (refVector k) j).trans ((log_finite r).mem_toFinset.mp hk)

theorem visc_inv_sq_unit (k : RefGrid) : (frequency k)⁻¹ ^ 2 ≤ 1 := by
  by_cases zero : k = 0
  · simp [zero, frequency_zero]
  have h : 1 ≤ frequency k := lattice_gap k zero
  simpa using pow_le_pow_left₀ (inv_nonneg.mpr (frequency_nonneg _))
    (inv_anti₀ zero_lt_one h) 2

theorem visc_inv_sq_outside {r : ℝ} (pos : 0 < r) {k : RefGrid}
    (out : k ∉ (log_finite r).toFinset) : (frequency k)⁻¹ ^ 2 ≤ r⁻¹ ^ 2 := by
  have gt : r < frequency k :=
    lt_of_not_ge fun h => out ((log_finite r).mem_toFinset.mpr h)
  exact pow_le_pow_left₀ (inv_nonneg.mpr (frequency_nonneg _)) (inv_anti₀ pos gt.le) 2

private theorem visc_weight_step (r : ℕ) (hr : 0 < r) :
    viscWeight (2 * r) ≤ 125 * r + viscWeight r := by
  have pos : (0:ℝ) < r := by exact_mod_cast hr
  have one : (1:ℝ) ≤ r := by exact_mod_cast hr
  let S := (log_finite (2 * r)).toFinset
  let B := (log_finite r).toFinset
  have sub : B ⊆ S := by
    intro k hk
    have mem : frequency k ≤ r := (log_finite _).mem_toFinset.mp hk
    exact (log_finite _).mem_toFinset.mpr (mem.trans (by linarith))
  have card : ((S \ B).card : ℝ) ≤ (5 * (r:ℝ))^3 := by
    have enclose : S ⊆ viscCube (2 * r) := by
      simpa [S] using visc_ball_subset (2 * r)
    have h := Finset.card_le_card (Finset.sdiff_subset.trans enclose : S \ B ⊆ _)
    refine (Nat.cast_le.mpr h).trans ?_
    rw [visc_cube_card]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  unfold viscWeight
  rw [← Finset.sum_sdiff sub]
  refine add_le_add_left ?_ _
  refine (Finset.sum_le_card_nsmul _ _ ((r:ℝ)⁻¹ ^ 2) ?_).trans ?_
  · exact fun _ hk => visc_inv_sq_outside pos (Finset.mem_sdiff.mp hk).2
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right card (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

/-- Enclose each shell in a cube, and bound its weight by the
inverse square of the inner radius. -/
theorem visc_weight_upper (i : ℕ) : viscWeight (2^i) ≤ 125 * 2^i := by
  induction i with
  | zero =>
    rw [pow_zero]
    have card : ((log_finite 1).toFinset.card : ℝ) ≤ 27 := by
      have sub : (log_finite 1).toFinset ⊆ viscCube 1 := by
        simpa using visc_ball_subset 1
      refine (Nat.cast_le.mpr (Finset.card_le_card sub)).trans ?_
      rw [visc_cube_card]
      norm_num
    unfold viscWeight
    refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans ?_
    · exact fun k _ => visc_inv_sq_unit k
    rw [nsmul_eq_mul]
    linarith
  | succ i ih =>
    have step := visc_weight_step (2^i) (by positivity)
    push_cast at step
    rw [pow_succ']
    linarith only [step, ih]

private theorem transit_fourth_bound (i : ℕ) :
    (∑ k ∈ (log_finite (2^i)).toFinset, (frequency k)⁻¹ ^ 4) ≤ 625 - 500 / 2^i := by
  induction i with
  | zero =>
    refine le_trans ?_ ((visc_weight_upper 0).trans_eq (by norm_num))
    unfold viscWeight
    refine Finset.sum_le_sum fun k _ => ?_
    rw [show 4 = 2 + 2 by decide, pow_add]
    exact mul_le_of_le_one_left (sq_nonneg _) (visc_inv_sq_unit k)
  | succ i ih =>
    let S := (log_finite (2^(i+1))).toFinset
    let B := (log_finite (2^i)).toFinset
    have pos : (0:ℝ) < 2^i := by positivity
    have sub : B ⊆ S := by
      intro k hk
      have mem : frequency k ≤ 2^i := (log_finite _).mem_toFinset.mp hk
      exact (log_finite _).mem_toFinset.mpr (mem.trans
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_succ i)))
    have weight : (∑ k ∈ S \ B, (frequency k)⁻¹ ^ 2) ≤ 125 * 2^(i+1) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => sq_nonneg _)) (visc_weight_upper (i+1))
    have shell : (∑ k ∈ S \ B, (frequency k)⁻¹ ^ 4) ≤
        ((2:ℝ)^i)⁻¹ ^ 2 * (125 * 2^(i+1)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left weight (sq_nonneg _))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [show 4 = 2 + 2 by decide, pow_add]
      exact mul_le_mul_of_nonneg_right
        (visc_inv_sq_outside pos (Finset.mem_sdiff.mp hk).2) (sq_nonneg _)
    rw [← Finset.sum_sdiff sub]
    refine (add_le_add shell ih).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring

/-- Each new dyadic shell contributes at most 250 divided by its inner radius. -/
theorem transit_fourth (i : ℕ) :
    (∑ k ∈ (log_finite (2^i)).toFinset, (frequency k)⁻¹ ^ 4) ≤ 625 :=
  (transit_fourth_bound i).trans (sub_le_self _ (by positivity))

private theorem rise_subset {k n : ℕ} (h : k ≤ n) :
    (log_finite (2^k)).toFinset ⊆ (log_finite (2^n)).toFinset := by
  intro p hp
  have low : frequency p ≤ 2^k := (log_finite _).mem_toFinset.mp hp
  exact (log_finite _).mem_toFinset.mpr (low.trans (pow_le_pow_right₀ (by norm_num) h))

private theorem rise_shell (i : ℕ) :
    (∑ p ∈ (log_finite (2^(i+1))).toFinset \ (log_finite (2^i)).toFinset,
      (frequency p)⁻¹ ^ 4) ≤ 500 / (2:ℝ)^i - 500 / 2^(i+1) := by
  let S := (log_finite (2^(i+1))).toFinset \ (log_finite (2^i)).toFinset
  have weight : (∑ p ∈ S, (frequency p)⁻¹ ^ 2) ≤ 125 * 2^(i+1) :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
      (fun _ _ _ => sq_nonneg _)) (visc_weight_upper (i+1))
  refine le_trans ?_ (le_of_eq (show ((2:ℝ)^i)⁻¹ ^ 2 * (125 * 2^(i+1)) =
      500 / (2:ℝ)^i - 500 / 2^(i+1) by rw [pow_succ]; field_simp; ring))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left weight (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [show 4 = 2 + 2 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right
    (visc_inv_sq_outside (by positivity) (Finset.mem_sdiff.mp hp).2) (sq_nonneg _)

/-- The high-mode weight decays like the reciprocal of the inner radius. -/
theorem rise_tail (n k : ℕ) :
    (∑ p ∈ (log_finite (2^n)).toFinset \ (log_finite (2^k)).toFinset,
      (frequency p)⁻¹ ^ 4) ≤ 500 / (2:ℝ)^k := by
  rcases le_total n k with h | h
  · rw [Finset.sdiff_eq_empty_iff_subset.mpr (rise_subset h), Finset.sum_empty]
    positivity
  refine le_trans ?_ (sub_le_self (500 / (2:ℝ)^k) (by positivity : 0 ≤ 500 / (2:ℝ)^n))
  rw [Finset.sum_sdiff_eq_sub (rise_subset h)]
  induction n, h using Nat.le_induction with
  | base => simp
  | succ i _ ih =>
    have step := rise_shell i
    rw [Finset.sum_sdiff_eq_sub (rise_subset (Nat.le_succ i))] at step
    linarith only [step,ih]

end PeriodicFlow
