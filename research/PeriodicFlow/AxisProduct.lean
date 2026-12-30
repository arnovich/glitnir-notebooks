import PeriodicFlow.AxisGeometry

/-! Transfer the rational geometry bound to a bilinear convolution of two
real sine waves, retaining both signs of each wave. -/
namespace PeriodicFlow
open scoped InnerProductSpace

theorem projected_pair (k : RefGrid) (j l : Fin 3) (z w : ℂ) :
    let n := refDirection k
    let a : RefSpace := EuclideanSpace.single j z
    let b : RefSpace := EuclideanSpace.single l w
    ⟪n,a⟫_ℂ • leray n b + ⟪n,b⟫_ℂ • leray n a =
      (z*w) • leray n (axisPair n j l) := by
  dsimp only
  simp only [axisPair, leray, inner_add_right, EuclideanSpace.inner_single_right, ref_conj]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single, PiLp.single_apply]
  split_ifs <;> ring

theorem mode_product (p q : RefGrid) (j l : Fin 3) (z w : ℂ) (c : ℕ)
    (h : validAngle (p+q) j l c) :
    mass (bilinear refDirection (axisMode p j z) (axisMode q l w)) ≤
      (c : ℝ) / 20 * ‖z‖ * ‖w‖ / 2 := by
  have fiber (k : RefGrid) : bilinear refDirection (axisMode p j z) (axisMode q l w) k =
      weightedPair refDirection (axisMode p j z) (axisMode q l w) k p := by
    apply tsum_eq_single
    intro i hi
    simp [weightedPair, axisMode, hi, leray]
  unfold mass
  simp_rw [fiber]
  rw [tsum_eq_single (p+q)]
  · by_cases hk : p + q = 0
    · simp [weightedPair, hk]
      positivity
    rw [weightedPair, ite_eq_right hk, add_sub_cancel_left]
    simp only [axisMode, ↓reduceIte, projected_pair, norm_smul, norm_div, norm_one,
      Complex.norm_ofNat, norm_mul]
    have bound := projected_bound _ hk _ _ _ h
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound
      (by positivity : 0 ≤ ‖z‖ * ‖w‖)) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)
  intro k hk
  have ne : k - p ≠ q := by rwa [Ne, sub_eq_iff_eq_add, add_comm]
  simp [weightedPair, axisMode, ne, leray]

def validPair (i j k l : Fin 3) (m n : ℤ) (c : ℕ) : Prop :=
  validAngle (axisKey i m + axisKey k n) j l c ∧
  validAngle (axisKey i m + axisKey k (-n)) j l c ∧
  validAngle (axisKey i (-m) + axisKey k n) j l c ∧
  validAngle (axisKey i (-m) + axisKey k (-n)) j l c

instance (i j k l : Fin 3) (m n : ℤ) (c : ℕ) : Decidable (validPair i j k l m n c) := by
  unfold validPair
  infer_instance

theorem expand_product {u v w z : Spectrum}
    (hu : Summable fun k => ‖u k‖) (hv : Summable fun k => ‖v k‖)
    (hw : Summable fun k => ‖w k‖) (hz : Summable fun k => ‖z k‖) :
    mass (bilinear refDirection (u+v) (w+z)) ≤
      mass (bilinear refDirection u w) + mass (bilinear refDirection u z) +
      (mass (bilinear refDirection v w) + mass (bilinear refDirection v z)) := by
  have hn := ref_direction_unit
  rw [bilinear_add_left _ _ _ _ hn hu hv (mass_add _ _ hw hz).1,
    bilinear_add_right _ _ _ _ hn hu hw hz, bilinear_add_right _ _ _ _ hn hv hw hz]
  have first := mass_add (bilinear refDirection u w) (bilinear refDirection u z)
    (convolution_bound _ _ _ hn hu hw).2.1 (convolution_bound _ _ _ hn hu hz).2.1
  have second := mass_add (bilinear refDirection v w) (bilinear refDirection v z)
    (convolution_bound _ _ _ hn hv hw).2.1 (convolution_bound _ _ _ hn hv hz).2.1
  exact (mass_add _ _ first.1 second.1).2.trans (add_le_add first.2 second.2)

theorem wave_product (i j k l : Fin 3) (m n : ℤ) (c : ℕ) (a b : ℝ)
    (h : validPair i j k l m n c) :
    2 * mass (bilinear refDirection (axisWave i j m a) (axisWave k l n b)) ≤
      (c : ℝ) / 20 * |a| * |b| := by
  have bound := expand_product
    (axisMode_series (axisKey i m) j (↑a / (2 * Complex.I)))
    (axisMode_series (axisKey i (-m)) j (-(↑a / (2 * Complex.I))))
    (axisMode_series (axisKey k n) l (↑b / (2 * Complex.I)))
    (axisMode_series (axisKey k (-n)) l (-(↑b / (2 * Complex.I))))
  have hb := bound.trans (add_le_add
    (add_le_add (mode_product _ _ _ _ _ _ _ h.1) (mode_product _ _ _ _ _ _ _ h.2.1))
    (add_le_add (mode_product _ _ _ _ _ _ _ h.2.2.1) (mode_product _ _ _ _ _ _ _ h.2.2.2)))
  simp only [norm_neg, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs] at hb
  unfold axisWave
  linarith only [hb]

end PeriodicFlow
