import PeriodicFlow.Pressure
import PeriodicFlow.Differential

/-! Synthesis of the real pressure and its spatial gradient. We use the first
coordinate of a vector series to reuse the spatial differentiation theorems. -/

noncomputable section
namespace PeriodicFlow
open scoped ContDiff ComplexConjugate

def pressure (a : RefGrid → RefSpace) (x : Fin 3 → ℝ) : ℂ :=
  ∑' k, refCharacter k x * pressureMode a k

def gradField (p : (Fin 3 → ℝ) → ℂ) (x : Fin 3 → ℝ) : RefSpace :=
  WithLp.toLp 2 (fun j => deriv (fun s : ℝ => p (x + s • Pi.single j 1)) 0)

variable {a : RefGrid → RefSpace}

private def embeddedPressure (a : RefGrid → RefSpace) (k : RefGrid) : RefSpace :=
  EuclideanSpace.single 0 (pressureMode a k)

private theorem embedded_rapid (ha : Rapid frequency a) :
    Rapid frequency (embeddedPressure a) := by
  intro j
  simpa only [embeddedPressure, EuclideanSpace.single, PiLp.norm_single]
    using pressure_rapid ha j

private theorem field_coordinate (ha : Rapid frequency a) (x : Fin 3 → ℝ) (i : Fin 3) :
    field a x i = ∑' k, refCharacter k x * a k i := by
  exact (EuclideanSpace.proj i).map_tsum (rapid_field_sum ha x).summable

private theorem embedded_coordinate (ha : Rapid frequency a) (x : Fin 3 → ℝ) :
    field (embeddedPressure a) x 0 = pressure a x := by
  rw [field_coordinate (embedded_rapid ha)]
  simp [pressure, embeddedPressure, EuclideanSpace.single]

theorem pressure_smooth (ha : Rapid frequency a) : ContDiff ℝ ∞ (pressure a) := by
  let L : RefSpace →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 0).restrictScalars ℝ
  rw [show pressure a = L ∘ field (embeddedPressure a) from
    funext (fun x => (embedded_coordinate ha x).symm)]
  exact L.contDiff.comp (spatial_smooth (embedded_rapid ha))

theorem pressure_periodic (ha : Rapid frequency a) (x : Fin 3 → ℝ) (m : RefGrid) :
    pressure a (x + (2 * Real.pi) • (fun j => (m j : ℝ))) = pressure a x := by
  rw [← embedded_coordinate ha, spatial_periodic, embedded_coordinate ha]

theorem pressure_real (ha : Rapid frequency a) (hr : RealCoeffs a) (x : Fin 3 → ℝ) :
    (pressure a x).im = 0 := by
  rw [← Complex.conj_eq_iff_im, pressure, Complex.conj_tsum, ← (Equiv.neg RefGrid).tsum_eq]
  exact tsum_congr fun k => by simp [ref_character_neg, pressure_reality ha hr]

theorem pressure_partial (ha : Rapid frequency a) (x : Fin 3 → ℝ) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => pressure a (x + s • Pi.single j 1))
      (field (fun k => (Complex.I * pressureMode a k) • refVector k) x j) 0 := by
  let L : RefSpace →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 3) 0).restrictScalars ℝ
  have h := L.hasFDerivAt.comp_hasDerivAt 0 (spatial_partial (embedded_rapid ha) x j)
  have hc : L (field (fun k => (Complex.I * (k j : ℂ)) • embeddedPressure a k) x) =
      field (fun k => (Complex.I * pressureMode a k) • refVector k) x j := by
    change field _ x 0 = _
    rw [field_coordinate (rapid_partial (embedded_rapid ha) j),
      field_coordinate (pressure_gradient_rapid ha)]
    apply tsum_congr
    intro k
    simp [refVector, embeddedPressure, EuclideanSpace.single, mul_right_comm]
  rw [hc] at h
  simp_rw [← embedded_coordinate ha]
  exact h

theorem pressure_gradient (ha : Rapid frequency a) (x : Fin 3 → ℝ) :
    gradField (pressure a) x =
      field (fun k => (Complex.I * pressureMode a k) • refVector k) x := by
  exact PiLp.ext (fun j => (pressure_partial ha x j).deriv)

end PeriodicFlow
