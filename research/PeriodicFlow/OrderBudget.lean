import PeriodicFlow.FiniteSupport
import PeriodicFlow.ExponentialBounds

/-! Integrated budgets for all finite orders. Use the decay variable z = exp(-t)
for the cost tail and q = 1 - z for the accumulated loss. Both primitives are
increasing on [0,1], so outward bounds on z suffice at each end of an interval. -/
noncomputable section
namespace PeriodicFlow
open Set MeasureTheory

def orderCost (m u z : ℝ) :=
  m^2/4*z^2 + m*u*(z^2/2-z^3/3) + u^2*(z^2/4-z^3/3+z^4/8)

def orderLoss (r : ℕ) (q : ℝ) :=
  q^(r+1)/((r:ℝ)+1) - q^(r+2)/((r:ℝ)+2)

private theorem cost_slope (m u z : ℝ) :
    HasDerivAt (orderCost m u) (z/2*(m+u*(1-z))^2) z := by
  have d := hasDerivAt_id' z
  have d₁ := (d.pow 2).const_mul (m^2/4)
  have d₂ := (((d.pow 2).div_const 2).sub ((d.pow 3).div_const 3)).const_mul (m*u)
  have d₃ := ((((d.pow 2).div_const 4).sub ((d.pow 3).div_const 3)).add
    ((d.pow 4).div_const 8)).const_mul (u^2)
  convert (d₁.add d₂).add d₃ using 1
  · rfl
  norm_num
  ring

private theorem loss_slope (r : ℕ) (q : ℝ) :
    HasDerivAt (orderLoss r) (q^r * (1-q)) q := by
  have d := hasDerivAt_id' q
  convert ((d.pow (r+1)).div_const ((r:ℝ)+1)).sub
    ((d.pow (r+2)).div_const ((r:ℝ)+2)) using 1
  · rfl
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.add_sub_cancel, mul_one]
  rw [show r+2-1 = r+1 by omega, pow_succ]
  field_simp

theorem ladder_cost_mono (m u : ℝ) : MonotoneOn (orderCost m u) (Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (by unfold orderCost; fun_prop) (fun x _ => (cost_slope m u x).hasDerivWithinAt) ?_
  intro x hx
  exact mul_nonneg (div_nonneg (interior_subset hx).1 (by norm_num)) (sq_nonneg _)

theorem ladder_loss_mono (r : ℕ) : MonotoneOn (orderLoss r) (Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (by unfold orderLoss; fun_prop) (fun x _ => (loss_slope r x).hasDerivWithinAt) ?_
  intro x hx
  have h : x ∈ Icc (0:ℝ) 1 := interior_subset hx
  exact mul_nonneg (pow_nonneg h.1 _) (sub_nonneg.mpr h.2)

private theorem cost_time (m u t : ℝ) :
    HasDerivAt (fun s => -orderCost m u (Real.exp (-s)))
      (((m+u*(1-Real.exp (-t))) * Real.exp (-t))^2/2) t := by
  have d : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  convert ((cost_slope m u (Real.exp (-t))).comp t d).neg using 1
  · rfl
  ring

private theorem loss_time (A t : ℝ) (r : ℕ) :
    HasDerivAt (fun s => A * orderLoss r (1-Real.exp (-s)))
      (A * Real.exp (-t)^2 * (1-Real.exp (-t))^r) t := by
  have d : HasDerivAt (fun s => 1-Real.exp (-s)) (Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp.const_sub 1
  convert ((loss_slope r (1-Real.exp (-t))).comp t d).const_mul A using 1
  · rfl
  ring

variable {S : Finset RefGrid} {z g : ℝ → Spectrum} {m u A a b top bot : ℝ} {r : ℕ}

theorem order_cost_budget (trial : FiniteTrial S z g) (_hm : 0 ≤ m) (_hu : 0 ≤ u)
    (size : ∀ t : ℝ, 0 ≤ t → mass (velocity frequency (z t)) ≤
      (m+u*(1-Real.exp (-t))) * Real.exp (-t))
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : Real.exp (-a) ≤ top) (ht1 : top ≤ 1)
    (hb : 0 ≤ bot) (hb1 : bot ≤ Real.exp (-b)) :
    (∫ t in a..b, mass (velocity frequency (z t))^2 / 2) ≤
      orderCost m u top - orderCost m u bot := by
  have ci := (((trial.path b).vel.total.pow 2).div_const 2).mono (Icc_subset_Icc ha le_rfl)
  have cs : Continuous (fun t => ((m+u*(1-Real.exp (-t))) * Real.exp (-t))^2/2) :=
    by fun_prop
  refine le_trans (intervalIntegral.integral_mono_on hab (ci.intervalIntegrable_of_Icc hab)
    (cs.intervalIntegrable _ _) fun t h => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (mass_nonneg _) (size t (ha.trans h.1)) 2) (by norm_num)) ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => cost_time m u t)
    (cs.intervalIntegrable _ _), sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  have left := (Real.exp_pos (-a)).le
  have right := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha.trans hab))
  exact sub_le_sub
    (ladder_cost_mono m u ⟨left, ht.trans ht1⟩ ⟨left.trans ht, ht1⟩ ht)
    (ladder_cost_mono m u ⟨hb, hb1.trans right⟩ ⟨hb.trans hb1, right⟩ hb1)

theorem order_loss_budget (trial : FiniteTrial S z g) (hA : 0 ≤ A)
    (bound : ∀ t : ℝ, 0 ≤ t → mass (residualDefect (z t) (g t)) ≤
      A * Real.exp (-t)^2 * (1-Real.exp (-t))^r)
    (ha : 0 ≤ a) (hab : a ≤ b) (ht : Real.exp (-a) ≤ top) (ht1 : top ≤ 1)
    (hb : 0 ≤ bot) (hb1 : bot ≤ Real.exp (-b)) :
    (∫ t in a..b, mass (residualDefect (z t) (g t))) ≤
      A * (orderLoss r (1-bot) - orderLoss r (1-top)) := by
  have ci := (trial.path b).residual.total.mono (Icc_subset_Icc ha le_rfl)
  have cs : Continuous (fun t => A * Real.exp (-t)^2 * (1-Real.exp (-t))^r) := by fun_prop
  refine le_trans (intervalIntegral.integral_mono_on hab (ci.intervalIntegrable_of_Icc hab)
    (cs.intervalIntegrable _ _) fun t h => bound t (ha.trans h.1)) ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => loss_time A t r)
    (cs.intervalIntegrable _ _), ← mul_sub]
  have inside {x : ℝ} (l : 0 ≤ x) (h : x ≤ 1) : 1-x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr h, sub_le_self _ l⟩
  have left := (Real.exp_pos (-a)).le
  have right := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (ha.trans hab))
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (ladder_loss_mono r (inside (hb.trans hb1) right) (inside hb (hb1.trans right))
      (sub_le_sub_left hb1 1))
    (ladder_loss_mono r (inside (left.trans ht) ht1) (inside left (ht.trans ht1))
      (sub_le_sub_left ht 1))) hA

end PeriodicFlow
