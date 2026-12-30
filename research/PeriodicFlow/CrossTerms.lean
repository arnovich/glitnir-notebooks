import PeriodicFlow.ShellCriterion
/-! A finite collection of shells with exact self-cancellation. Charge only
ordered pairs of different components to the residual. Each pair decays
at the sum of its two rates. The stability cost still includes every pair. -/
noncomputable section
namespace PeriodicFlow

variable {N : ℕ} {U : Fin N → Spectrum} {d L : Fin N → ℝ} {x : ℝ}

def curlLoss (d L : Fin N → ℝ) :=
  ∑ i, ∑ j, (if i = j then 0 else L i * L j / 2) / (d i + d j)

theorem curl_pairs (data : ∀ i, PhysicalData (U i)) (cap : ∀ i, mass (U i) ≤ L i)
    (cancel : ∀ i, bilinear refDirection (U i) (U i) = 0) (i j : Fin N) :
    mass (bilinear refDirection (U i) (U j)) ≤ if i = j then 0 else L i * L j / 2 := by
  by_cases same : i = j
  · subst j
    simp [cancel i, mass]
  have summable (n : Fin N) : Summable fun k => ‖U n k‖ := by simpa using (data n).rapid 0
  rw [ite_eq_right same]
  refine (convolution_bound refDirection (U i) (U j) ref_direction_unit
    (summable i) (summable j)).2.2.trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul (cap i) (cap j) (mass_nonneg _) ((mass_nonneg _).trans (cap i))) (by norm_num)

end PeriodicFlow
