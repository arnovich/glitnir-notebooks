import PeriodicFlow.ReverseSplit

/-! Each ordered pair is charged once. The advecting mode has to be
above the gap, and reality permits the same bound in either direction. -/
noncomputable section
namespace PeriodicFlow

def carrierWeight (V : Spectrum) (h : ℝ) (p : RefGrid) :=
  if h < frequency p then ‖V p‖ else 0

def carrierEnergy (V : Spectrum) (k : RefGrid) := frequency k ^ 4 * ‖V k‖ ^ 2

def carrierPair (V : Spectrum) (h : ℝ) (k q : RefGrid) :=
  if h < frequency q ∧ h < frequency k - frequency q then
    |(frequency k^2 - frequency q^2) * triExchange V k q| else 0

variable {V : Spectrum} {h : ℝ}

theorem carrier_even (real : RealCoeffs V) (h : ℝ) (k q : RefGrid) :
    carrierWeight V h (q-k) = carrierWeight V h (k-q) := by
  have neg : refVector (-(k-q)) = -refVector (k-q) := by ext; simp [refVector]
  have eq : V (-(k-q)) = conjugateVec (V (k-q)) := by ext j; exact real (k-q) j
  rw [← neg_sub k q]
  simp only [carrierWeight,frequency,neg,norm_neg,eq,conjugate_vec_norm]
  split <;> simp_all only [ite_true,ite_false]

private theorem carrier_half (data : PhysicalData V) (hh : 0 ≤ h)
    (k q : RefGrid) (mem : h < frequency q ∧ h < frequency k - frequency q) :
    2*h * carrierPair V h k q ≤
      carrierWeight V h (k-q) * (carrierEnergy V k + carrierEnergy V q) := by
  have hq := frequency_nonneg q
  have order : frequency q ≤ frequency k := by linarith only [hh,mem.2]
  have le := pow_le_pow_left₀ hq order 2
  rw [carrierPair,ite_eq_left mem,abs_mul,abs_of_nonneg (sub_nonneg.mpr le),
    carrierWeight,ite_eq_left (far_legs mem.1 mem.2).2.2]
  have first := mul_le_mul (sub_le_self (frequency k ^ 2) (sq_nonneg (frequency q)))
    (tri_kernel data k q) (abs_nonneg _) (sq_nonneg _)
  have cost := mul_le_mul mem.1.le first
    (mul_nonneg (sub_nonneg.mpr le) (abs_nonneg _)) hq
  unfold carrierEnergy
  linarith only [cost,mul_nonneg (norm_nonneg (V (k-q)))
    (sq_nonneg (frequency k^2 * ‖V k‖ - frequency q^2 * ‖V q‖))]

theorem carrier_pair (data : PhysicalData V) (hh : 0 ≤ h) (k q : RefGrid) :
    2*h * (carrierPair V h k q + carrierPair V h q k) ≤
      carrierWeight V h (k-q) * (carrierEnergy V k + carrierEnergy V q) := by
  by_cases a : h < frequency q ∧ h < frequency k - frequency q
  · have no : ¬ (h < frequency k ∧ h < frequency q - frequency k) := by
      intro b
      linarith only [hh,a.2,b.2]
    rw [show carrierPair V h q k = 0 from ite_eq_right no,add_zero]
    exact carrier_half data hh k q a
  rw [show carrierPair V h k q = 0 from ite_eq_right a,zero_add]
  by_cases b : h < frequency k ∧ h < frequency q - frequency k
  · rw [← carrier_even data.real h k q,add_comm (carrierEnergy V k)]
    exact carrier_half data hh q k b
  rw [show carrierPair V h q k = 0 from ite_eq_right b,mul_zero]
  unfold carrierWeight carrierEnergy
  split <;> positivity

end PeriodicFlow
