import PeriodicFlow.SupportPolynomial

/-! Exact odd velocity tables use physical Fourier coefficients -i v_k. -/
namespace PeriodicFlow

abbrev QVec := Fin 3 → ℚ

def dotK (k : RefGrid) (v : QVec) : ℚ := ∑ j, (k j : ℚ) * v j

def waveSq (k : RefGrid) : ℚ := ∑ j, (k j : ℚ)^2

noncomputable section

def oddVec (v : QVec) : RefSpace := WithLp.toLp 2 (fun j => -Complex.I * (v j : ℂ))

@[simp] theorem odd_zero : oddVec 0 = 0 := by
  ext j
  simp [oddVec]

theorem wave_sq (k : RefGrid) : (waveSq k : ℝ) = frequency k ^ 2 := by
  rw [frequency, EuclideanSpace.norm_sq_eq]
  simp [waveSq, refVector, sq_abs]

theorem odd_inner (k : RefGrid) (v : QVec) :
    inner ℂ (refVector k) (oddVec v) = -Complex.I * (dotK k v : ℂ) := by
  simp [PiLp.inner_apply, RCLike.inner_apply, refVector, oddVec, dotK, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

end
end PeriodicFlow
