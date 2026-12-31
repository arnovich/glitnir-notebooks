import PeriodicFlow.AxisWave

/-! A rational test for the normalized projected interaction. Combine the two
orders of convection before projecting. The cost is in twentieths. -/
namespace PeriodicFlow
open scoped InnerProductSpace

def latticeSq (k : RefGrid) : ℤ := k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2

def validAngle (k : RefGrid) (j l : Fin 3) (c : ℕ) : Prop :=
  (k j = 0 ∧ k l = 0) ∨ (j ≠ l ∧
    400 * ((k j ^ 2 + k l ^ 2) * latticeSq k - 4 * k j ^ 2 * k l ^ 2)
      ≤ (c : ℤ) ^ 2 * latticeSq k ^ 2)

instance (k : RefGrid) (j l : Fin 3) (c : ℕ) : Decidable (validAngle k j l c) := by
  unfold validAngle
  infer_instance

private theorem length_sq (k : RefGrid) : ‖refVector k‖ ^ 2 = (latticeSq k : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, refVector, latticeSq, Complex.norm_intCast, sq_abs]

theorem direction_sq (k : RefGrid) (j : Fin 3) :
    ‖refDirection k j‖ ^ 2 = (k j : ℝ) ^ 2 / (latticeSq k : ℝ) := by
  rw [← length_sq]
  simp [refDirection, refVector, mul_pow, inv_pow, Complex.norm_intCast, sq_abs, div_eq_mul_inv, mul_comm]

noncomputable def axisPair (n : RefSpace) (j l : Fin 3) : RefSpace :=
  EuclideanSpace.single l (n j) + EuclideanSpace.single j (n l)

theorem projected_sq (k : RefGrid) (hk : k ≠ 0) (j l : Fin 3) (hj : j ≠ l) :
    ‖leray (refDirection k) (axisPair (refDirection k) j l)‖ ^ 2 =
      ‖refDirection k j‖ ^ 2 + ‖refDirection k l‖ ^ 2 -
      4 * ‖refDirection k j‖ ^ 2 * ‖refDirection k l‖ ^ 2 := by
  let n := refDirection k
  have orth : ⟪EuclideanSpace.single l (n j), EuclideanSpace.single j (n l)⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_single_left]
    simp [EuclideanSpace.single, Ne.symm hj]
  have proj : ⟪n, axisPair n j l⟫_ℂ = 2 * n j * n l := by
    simp only [axisPair, inner_add_right, EuclideanSpace.inner_single_right, n, ref_conj]
    ring
  have h := leray_split (ref_direction_unit k hk) (axisPair n j l)
  have ho := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth
  simp only [← sq] at ho
  rw [proj, norm_mul, norm_mul, Complex.norm_ofNat, axisPair, ho] at h
  simp only [EuclideanSpace.single, PiLp.norm_single, n] at h
  unfold axisPair EuclideanSpace.single
  nlinarith only [h]

theorem projected_bound (k : RefGrid) (hk : k ≠ 0) (j l : Fin 3) (c : ℕ)
    (h : validAngle k j l c) :
    ‖leray (refDirection k) (axisPair (refDirection k) j l)‖ ≤ (c : ℝ) / 20 := by
  rcases h with ⟨hj,hl⟩ | ⟨hj,h⟩
  · have zero (i : Fin 3) (hi : k i = 0) : refDirection k i = 0 := by
      simp [refDirection, refVector, hi]
    have hz (i : Fin 3) : (EuclideanSpace.single i (0 : ℂ) : RefSpace) = 0 := by
      ext r
      simp [EuclideanSpace.single]
    simp [axisPair, zero _ hj, zero _ hl, hz, leray]
    positivity
  have hp : 0 < (latticeSq k : ℝ) := by
    rw [← length_sq]
    exact sq_pos_of_ne_zero (mt (ref_length_zero k).mp hk)
  have he : (400 : ℝ) * (((k j : ℝ) ^ 2 + (k l : ℝ) ^ 2) * latticeSq k -
      4 * (k j : ℝ) ^ 2 * (k l : ℝ) ^ 2) ≤ (c : ℝ) ^ 2 * (latticeSq k : ℝ) ^ 2 := by
    exact_mod_cast h
  apply le_of_sq_le_sq _ (by positivity)
  rw [projected_sq k hk j l hj, direction_sq, direction_sq]
  field_simp
  linarith only [he]

end PeriodicFlow
