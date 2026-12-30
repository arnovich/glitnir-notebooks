import PeriodicFlow.OrderRoot

/-! Any two real shear amplitudes admit a positive perturbation radius.
The finite trial order depends on the strict margin in the scalar comparison.
Only the coefficient estimates pass to a limit. The solution follows from
a single finite order chosen using factorial decay. -/
noncomputable section
namespace PeriodicFlow
open Filter Topology

theorem order_amp_formula (a b : ℝ) (r : ℕ) :
    orderAmp a b r = |b| * (|a|^r / (r.factorial : ℝ)) := by
  induction r with
  | zero => simp [orderAmp]
  | succ r ih =>
    rw [orderAmp, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ, div_eq_mul_inv _ ((_ + _) * _), mul_inv_rev]
    ring

theorem order_size_bound (a b : ℝ) (r : ℕ) :
    orderSize a b r ≤ |b| * (Real.exp |a| - 1) := by
  have eq (n : ℕ) : |b| + orderSize a b n =
      |b| * ∑ i ∈ Finset.range (n+1), |a|^i / (i.factorial : ℝ) := by
    induction n with
    | zero => simp [orderSize]
    | succ n ih =>
      rw [orderSize, ← add_assoc, ih, order_amp_formula, Finset.sum_range_succ _ (n+1), mul_add]
  have bound := mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (abs_nonneg a) (r+1))
    (abs_nonneg b)
  rw [← eq] at bound
  linarith only [bound]

theorem order_remainder_limit (a b : ℝ) :
    Tendsto (fun r => |a| * orderAmp a b r) atTop (𝓝 0) := by
  simpa only [order_amp_formula, mul_zero] using
    ((FloorSemiring.tendsto_pow_div_factorial_atTop |a|).const_mul |b|).const_mul |a|

def orderCeiling (a b : ℝ) :=
  orderCost (|a|+|b|) (|b| * (Real.exp |a| - 1)) 1

theorem order_limit (a b : ℝ) {x : ℝ} (hx : x < Real.exp (-orderCeiling a b)) :
    RegularBall (axisWave 0 1 1 a + axisWave 1 2 1 b) x := by
  obtain ⟨r, hr⟩ := ((order_remainder_limit a b).eventually_lt_const (sub_pos.mpr hx)).exists
  obtain ⟨S, z, g, trial, start, size, loss⟩ := order_estimates a b r
  let u := |b| * (Real.exp |a| - 1)
  have hu : 0 ≤ u := (order_size_pos a b r).trans (order_size_bound a b r)
  have size' (t : ℝ) (ht : 0 ≤ t) : mass (velocity frequency (z t)) ≤
      (|a|+|b|+u*(1-Real.exp (-t))) * Real.exp (-t) := by
    have decay := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    exact (size t ht).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (order_size_bound a b r)
        (sub_nonneg.mpr decay))) (Real.exp_pos _).le)
  have hA := mul_nonneg (abs_nonneg a) (order_amp_pos a b r)
  rw [← start]
  refine chain_root trial (.last (C := orderCeiling a b) (D := |a| * orderAmp a b r) ?_ ?_ ?_)
  · intro t ht
    have cost := order_cost_budget trial (add_nonneg (abs_nonneg _) (abs_nonneg _))
      hu size' le_rfl ht (top := 1) (by simp) le_rfl le_rfl (Real.exp_pos _).le
    simpa [orderCeiling, orderCost, u] using cost
  · intro t ht
    refine le_trans (order_loss_budget trial hA loss le_rfl ht (top := 1)
      (by simp) le_rfl le_rfl (Real.exp_pos _).le) ?_
    apply mul_le_of_le_one_right hA
    simp only [orderLoss, sub_zero, sub_self, one_pow, zero_pow (Nat.succ_ne_zero _),
      zero_div]
    exact (sub_le_self _ (by positivity)).trans (div_le_self zero_le_one (by simp))
  rw [← lt_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg]
  linarith only [hr]

theorem order_any (a b : ℝ) :
    ∃ x : ℝ, 0 < x ∧ RegularBall (axisWave 0 1 1 a + axisWave 1 2 1 b) x :=
  ⟨Real.exp (-orderCeiling a b)/2, half_pos (Real.exp_pos _),
    order_limit a b (half_lt_self (Real.exp_pos _))⟩

end PeriodicFlow
