import PeriodicFlow.AxisWave

/-! The two signed modes form a real solenoidal field on a single shell. -/

namespace PeriodicFlow
open scoped ComplexConjugate

theorem axisMode_mass (k : RefGrid) (j : Fin 3) (z : ℂ) :
    mass (axisMode k j z) = ‖z‖ := by
  rw [mass, tsum_eq_single k]
  · simp [axisMode, EuclideanSpace.single]
  intro p hp
  simp [axisMode, hp]

theorem axis_size (i j : Fin 3) (m : ℤ) (a : ℝ) : mass (axisWave i j m a) ≤ |a| := by
  unfold axisWave
  refine (mass_add _ _ (axisMode_series _ _ _) (axisMode_series _ _ _)).2.trans ?_
  rw [axisMode_mass, axisMode_mass, norm_neg, norm_div, norm_mul, Complex.norm_I,
    Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
  exact le_of_eq (by ring)

private theorem key_length (i : Fin 3) (m : ℤ) : frequency (axisKey i m) = |(m:ℝ)| := by
  have he : refVector (axisKey i m) = EuclideanSpace.single i (m:ℂ) := by
    ext j
    by_cases h : j = i <;> simp [refVector, axisKey, EuclideanSpace.single, h]
  rw [frequency, he, EuclideanSpace.single, PiLp.norm_single, Complex.norm_intCast]

theorem axis_support (i j : Fin 3) (m : ℤ) (a : ℝ) (hm : 0 < m) :
    ∀ k, axisWave i j m a k ≠ 0 → frequency k = m := by
  intro k hk
  have hp : (0:ℝ) ≤ m := by exact_mod_cast hm.le
  by_cases h : k = axisKey i m
  · rw [h, key_length, abs_of_nonneg hp]
  by_cases h' : k = axisKey i (-m)
  · rw [h', key_length, Int.cast_neg, abs_neg, abs_of_nonneg hp]
  exact (hk (by simp [axisWave, axisMode, h, h'])).elim

private theorem axis_conj (k p : RefGrid) (j l : Fin 3) (z : ℂ) :
    conj (axisMode k j z p l) = axisMode (-k) j (conj z) (-p) l := by
  by_cases hp : p = k
  · rw [hp, axisMode, axisMode, ite_eq_left rfl, ite_eq_left rfl]
    by_cases h : l = j <;> simp [EuclideanSpace.single, h]
  simp [axisMode, hp]

private theorem axis_real (i j : Fin 3) (m : ℤ) (a : ℝ) :
    RealCoeffs (axisWave i j m a) := by
  intro k l
  have neg : axisKey i (-m) = -axisKey i m := by
    funext q
    by_cases h : q = i <;> simp [axisKey, h]
  have hc : conj ((a:ℂ) / (2 * Complex.I)) = -((a:ℂ) / (2 * Complex.I)) := by
    rw [map_div₀, map_mul, map_ofNat, Complex.conj_I, Complex.conj_ofReal, mul_neg,
      div_neg_eq_neg_div]
  simp only [axisWave, neg, Pi.add_apply, PiLp.add_apply, map_add, axis_conj,
    map_neg, hc, neg_neg, add_comm]

private theorem axis_transverse (i j : Fin 3) (m : ℤ) (z : ℂ) (hij : i ≠ j) :
    Solenoidal (axisMode (axisKey i m) j z) := by
  intro k
  by_cases h : k = axisKey i m
  · rw [h, axisMode, ite_eq_left rfl, EuclideanSpace.inner_single_right]
    simp [refVector, axisKey, Ne.symm hij]
  simp [axisMode, h]

theorem axis_data (i j : Fin 3) (m : ℤ) (a : ℝ) (hm : 0 < m) (hij : i ≠ j) :
    PhysicalData (axisWave i j m a) := by
  refine ⟨?_, axis_real i j m a, ?_, ?_⟩
  · intro l
    apply summable_of_ne_finset_zero (s := {axisKey i m, axisKey i (-m)})
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [axisWave, axisMode, hk.1, hk.2]
  · intro k
    rw [axisWave, Pi.add_apply, inner_add_right, axis_transverse i j m _ hij k,
      axis_transverse i j (-m) _ hij k, add_zero]
  · by_contra hn
    have hz := axis_support i j m a hm 0 hn
    rw [frequency_zero] at hz
    exact (show (0:ℝ) < m by exact_mod_cast hm).ne hz

end PeriodicFlow
