import PeriodicFlow.RatMode

/-! Symmetric convection and pressure projection for a pair of rational odd
velocity modes. The output divides by the frequency only upon normalization. -/
namespace PeriodicFlow

def ratPair (k : RefGrid) (v w : QVec) : QVec :=
  fun j => -(dotK k v * w j + dotK k w * v j) / 2 + dotK k v * dotK k w * (k j : ℚ) / waveSq k

theorem rat_pair (k p : RefGrid) (u v : RefGrid → QVec) :
    (-Complex.I) • weightedPair refDirection (fun j => oddVec (u j)) (fun j => oddVec (v j)) k p =
      (frequency k)⁻¹ • oddVec (ratPair k (u p) (v (k-p))) := by
  by_cases hk : k = 0
  · simp [weightedPair, hk, frequency_zero]
  have dir : refDirection k = ((frequency k : ℂ)⁻¹) • refVector k := by
    rw [← Complex.ofReal_inv, Complex.coe_smul]
    rfl
  have sq : (waveSq k : ℂ) = (frequency k : ℂ) ^ 2 := by
    rw [← Complex.ofReal_ratCast, wave_sq, Complex.ofReal_pow]
  rw [weightedPair, ite_eq_right hk, ← Complex.coe_smul, Complex.ofReal_inv]
  simp only [leray, dir, inner_smul_left, map_inv₀, Complex.conj_ofReal, odd_inner]
  apply PiLp.ext
  intro j
  simp only [PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, refVector, oddVec,
    ratPair, Rat.cast_add, Rat.cast_mul, Rat.cast_neg, Rat.cast_intCast,
    Rat.cast_div, Rat.cast_ofNat, sq]
  ring_nf
  rw [Complex.I_pow_three]
  ring

end PeriodicFlow
