import PeriodicFlow.Spatial
import PeriodicFlow.Solenoidal
import PeriodicFlow.LocalSpectrum

/-! Coordinate derivatives in physical space. Rapid moments justify two
derivatives of the full Fourier series and all finite sums over coordinates. -/

noncomputable section
namespace PeriodicFlow

def spaceD (f : (Fin 3 → ℝ) → RefSpace) (j : Fin 3) (x : Fin 3 → ℝ) : RefSpace :=
  deriv (fun s : ℝ => f (x + s • Pi.single j 1)) 0

def laplaceField (f : (Fin 3 → ℝ) → RefSpace) (x : Fin 3 → ℝ) : RefSpace :=
  ∑ j : Fin 3, spaceD (spaceD f j) j x

def divField (f : (Fin 3 → ℝ) → RefSpace) (x : Fin 3 → ℝ) : ℂ :=
  ∑ j : Fin 3, (spaceD f j x) j

variable {a : RefGrid → RefSpace}

theorem rapid_partial (ha : Rapid frequency a) (i : Fin 3) :
    Rapid frequency (fun k => (Complex.I * (k i : ℂ)) • a k) := by
  intro j
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (frequency_nonneg k) j) (norm_nonneg _)) ?_ (ha (j+1))
  intro k
  rw [norm_smul, norm_mul, Complex.norm_I, one_mul, pow_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (refVector k) i) (norm_nonneg _))
    (pow_nonneg (frequency_nonneg _) _)

theorem spaceD_field (ha : Rapid frequency a) (j : Fin 3) :
    spaceD (field a) j = field (fun k => (Complex.I * (k j : ℂ)) • a k) :=
  funext fun x => (spatial_partial ha x j).deriv

theorem rapid_field_sum (ha : Rapid frequency a) (x : Fin 3 → ℝ) :
    HasSum (fun k => refCharacter k x • a k) (field a x) := by
  apply Summable.hasSum
  apply Summable.of_norm
  simp only [norm_smul, character_norm, one_mul]
  simpa only [pow_zero, one_mul] using ha 0

private theorem laplace_factor (k : RefGrid) :
    (∑ j, (Complex.I * (k j : ℂ)) * (Complex.I * (k j : ℂ))) =
      -((frequency k ^ 2 : ℝ) : ℂ) := by
  rw [frequency, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change _ = -((‖(k j : ℂ)‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.norm_intCast, sq_abs, Complex.ofReal_pow, Complex.ofReal_intCast,
    ← sq, mul_pow, Complex.I_sq, neg_one_mul]

theorem laplace_field (ha : Rapid frequency a) (x : Fin 3 → ℝ) :
    laplaceField (field a) x = -field (fun k => (frequency k ^ 2) • a k) x := by
  let d := fun (j : Fin 3) (k : RefGrid) => (Complex.I * (k j : ℂ)) •
    ((Complex.I * (k j : ℂ)) • a k)
  have terms (j : Fin 3) : HasSum (fun k => refCharacter k x • d j k)
      (spaceD (spaceD (field a) j) j x) := by
    rw [spaceD_field ha, spaceD_field (rapid_partial ha j)]
    exact rapid_field_sum (rapid_partial (rapid_partial ha j) j) x
  have total := hasSum_sum (s := Finset.univ) (fun j _ => terms j)
  rw [laplaceField, ← total.tsum_eq, field, ← tsum_neg]
  apply tsum_congr
  intro k
  rw [← Finset.smul_sum]
  simp only [d, smul_smul]
  rw [← Finset.sum_smul, laplace_factor, neg_smul, Complex.coe_smul, smul_neg]

private theorem frequency_dot (a : RefGrid → RefSpace) (k : RefGrid) :
    inner ℂ (refVector k) (a k) = ∑ j, (k j : ℂ) * (a k) j := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℂ (k j : ℂ) (a k j) = _
  simp [RCLike.inner_apply, mul_comm]

theorem div_field (ha : Rapid frequency a) (hd : Solenoidal a) (x : Fin 3 → ℝ) :
    divField (field a) x = 0 := by
  let d := fun (j : Fin 3) (k : RefGrid) =>
    (refCharacter k x • ((Complex.I * (k j : ℂ)) • a k)) j
  have terms (j : Fin 3) : HasSum (d j) ((spaceD (field a) j x) j) := by
    rw [spaceD_field ha]
    exact (rapid_field_sum (rapid_partial ha j) x).mapL (PiLp.proj 2 (𝕜 := ℂ) (fun _ => ℂ) j)
  have total := hasSum_sum (s := Finset.univ) (fun j _ => terms j)
  have eq (k : RefGrid) : ∑ j, d j k = 0 := by
    simp only [d, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      ← frequency_dot a k, hd k, mul_zero]
  rw [divField, ← total.tsum_eq]
  simp only [eq, tsum_zero]

end PeriodicFlow
