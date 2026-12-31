import PeriodicFlow.GeometricRows

/-! Quadratic control of all cross-shell interactions. Keep the diagonal
terms in the stability estimate but remove them from the defect. -/
namespace PeriodicFlow

variable {N : ℕ} {r : ℝ} {a h : Fin N → ℝ}

theorem multi_loss (hr : 1 < r) (pos : ∀ i, 0 < h i)
    (gap : ∀ i j, i < j → r * h i ≤ h j) (a : Fin N → ℝ) :
    curlLoss (fun i => h i ^ 2) (fun i => a i * h i) ≤ (∑ i, a i^2)/(r-1) := by
  let f := fun i j => a i^2 * multiKernel h i j / 4
  have pair (i j : Fin N) :
      (if i = j then 0 else a i * h i * (a j * h j) / 2) / (h i^2+h j^2) ≤
        f i j + f j i := by
    by_cases same : i = j
    · simp [same,f,multiKernel]
    have nn := mul_nonneg (sq_nonneg (a i - a j)) (mul_nonneg (pos i).le (pos j).le)
    unfold f multiKernel
    rw [ite_eq_right same,ite_eq_right same,ite_eq_right (Ne.symm same),add_comm (h j^2)]
    have den : 0 < h i^2+h j^2 := add_pos (sq_pos_of_pos (pos i)) (sq_pos_of_pos (pos j))
    field_simp
    linarith only [nn]
  have row (i : Fin N) : (∑ j, f i j) ≤ a i^2 * (2/(r-1)) / 4 := by
    unfold f
    rw [← Finset.sum_div, ← Finset.mul_sum]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (multi_row hr pos gap i) (sq_nonneg _)) (by norm_num)
  have both : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pair i j) ?_
  simp only [Finset.sum_add_distrib, both]
  refine (add_le_add (Finset.sum_le_sum fun i _ => row i)
    (Finset.sum_le_sum fun i _ => row i)).trans ?_
  rw [← Finset.sum_div, ← Finset.sum_mul]
  exact le_of_eq (by ring)

theorem multi_diagonal (pos : ∀ i, 0 < h i) (a : Fin N → ℝ) :
    shellCost (fun i => h i ^ 2) (fun i => a i * h i) =
      (∑ i, a i^2)/4 + curlLoss (fun i => h i ^ 2) (fun i => a i * h i) := by
  unfold shellCost curlLoss
  rw [Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : a i ^ 2 / 4 = ∑ j : Fin N, if i = j then a i ^ 2 / 4 else 0 := by simp
  rw [eq,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  by_cases same : i = j
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl,zero_div,add_zero]
    have hn := pos i
    field_simp
    ring
  rw [ite_eq_right same,ite_eq_right same,zero_add,div_mul_eq_div_div]

theorem multi_bounds (pos : ∀ i, 0 < h i) (gap : ∀ i j, i < j → 32 * h i ≤ h j)
    (cap : (∑ i, a i^2) ≤ 4) :
    curlLoss (fun i => h i ^ 2) (fun i => a i * h i) ≤ 4/31 ∧
    shellCost (fun i => h i ^ 2) (fun i => a i * h i) ≤ 1 + 4/31 := by
  rw [multi_diagonal pos]
  have loss := multi_loss (by norm_num : (1:ℝ) < 32) pos gap a
  constructor <;> linarith only [cap,loss]

end PeriodicFlow
