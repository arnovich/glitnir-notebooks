import PeriodicFlow.CrossTerms
import Mathlib.Data.Finset.Max

/-! A geometric gap between successive radii controls every row of the
mixed heat kernel independently of the number of shells. -/
noncomputable section
namespace PeriodicFlow

variable {N : ℕ} {r : ℝ} {h : Fin N → ℝ}

def multiKernel (h : Fin N → ℝ) (i j : Fin N) :=
  if i = j then 0 else h i * h j / (h i ^ 2 + h j ^ 2)

private theorem side {ι : Type} [LinearOrder ι] {f : ι → ℝ}
    (pos : ∀ i, 0 < f i) (gap : ∀ i j, i < j → r * f i ≤ f j)
    (s : Finset ι) (i : ι) (below : ∀ j ∈ s, j < i) :
    (r-1) * (∑ j ∈ s, f j) ≤ f i := by
  induction s using Finset.induction_on_max generalizing i with
  | empty => simpa using (pos i).le
  | insert j s lt ih =>
    have out : j ∉ s := fun hj => (lt j hj).false
    rw [Finset.sum_insert out]
    linarith only [ih j lt, gap j i (below j (Finset.mem_insert_self _ _))]

private theorem ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a*b / (a^2+b^2) ≤ a/b := by
  rw [div_le_div_iff₀ (by positivity) hb]
  linarith only [mul_nonneg ha.le (sq_nonneg a)]

theorem multi_row (hr : 1 < r) (pos : ∀ i, 0 < h i)
    (gap : ∀ i j, i < j → r * h i ≤ h j) (i : Fin N) :
    (∑ j, multiKernel h i j) ≤ 2/(r-1) := by
  let left := Finset.univ.filter fun j => j < i
  let right := Finset.univ.filter fun j => i < j
  have split : (∑ j, multiKernel h i j) =
      (∑ j ∈ left, multiKernel h i j) + ∑ j ∈ right, multiKernel h i j := by
    unfold left right
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy j i with lt | eq | gt
    · simp [lt,lt.not_gt]
    · simp [eq,multiKernel]
    · simp [gt,gt.not_gt]
  have low : (r-1) * (∑ j ∈ left, multiKernel h i j) ≤ 1 := by
    have le : (∑ j ∈ left, multiKernel h i j) ≤ (∑ j ∈ left, h j) / h i := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun j hj => ?_
      have lt : j < i := (Finset.mem_filter.mp hj).2
      rw [multiKernel, ite_eq_right lt.ne',mul_comm,add_comm]
      exact ratio (pos j) (pos i)
    refine (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hr.le)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (pos i),one_mul]
    exact side pos gap left i (fun j hj => (Finset.mem_filter.mp hj).2)
  have high : (r-1) * (∑ j ∈ right, multiKernel h i j) ≤ 1 := by
    have le : (∑ j ∈ right, multiKernel h i j) ≤ h i * ∑ j ∈ right, 1/h j := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have lt : i < j := (Finset.mem_filter.mp hj).2
      rw [multiKernel, ite_eq_right lt.ne, ← mul_div_assoc, mul_one]
      exact ratio (pos i) (pos j)
    refine (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hr.le)).trans ?_
    rw [mul_left_comm, ← le_div_iff₀' (pos i)]
    refine side (ι := (Fin N)ᵒᵈ) (f := fun j => 1/h j) (fun j => one_div_pos.mpr (pos j))
      ?_ right i fun j hj => (Finset.mem_filter.mp hj).2
    intro j k lt
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (pos j) (pos k),one_mul]
    exact gap k j lt
  rw [split,le_div_iff₀' (sub_pos.mpr hr)]
  linarith only [low,high]

end PeriodicFlow
