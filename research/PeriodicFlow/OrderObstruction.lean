import PeriodicFlow.OrderSubdivision
import PeriodicFlow.ShearExamples

/-! No finite truncation cap suffices uniformly for these scalar budgets.
The obstruction already holds at zero initial discrepancy. -/
noncomputable section
namespace PeriodicFlow
open Filter

private theorem half_loss (r : ℕ) : 0 < orderLoss r (1/2) := by
  rw [orderLoss,sub_pos,div_lt_div_iff₀ (by positivity) (by positivity),
    pow_succ _ (r+1),mul_assoc]
  exact mul_lt_mul_of_pos_left (by linarith only [Nat.cast_nonneg (α := ℝ) r]) (by positivity)

/-- If this threshold is reached, the loss before decay 1/2 times
the growth remaining after that level is already at least one. -/
def ladderThreshold (r : ℕ) : ℝ := 16 * r.factorial / orderLoss r (1/2)

theorem ladder_reject {a x : ℝ} {r : ℕ} (ha : 1 ≤ a)
    (wide : ladderThreshold r ≤ a) (hx : 0 ≤ x) :
    ¬ LadderCuts (|a|+|1/a^2|) (orderSize a (1/a^2) r)
      (|a| * orderAmp a (1/a^2) r) r 1 x := by
  intro cuts
  let b := 1/a^2
  have pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hb : 0 < b := by unfold b; positivity
  have hu := order_size_pos a b r
  have amp := mul_nonneg (abs_nonneg a) (order_amp_pos a b r)
  apply (ladder_barrier amp hx cuts).not_ge
  have growth : a^2/16 ≤ Real.exp (orderCost (|a|+|b|) (orderSize a b r) (1/2)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have hm := (le_abs_self a).trans (le_add_of_nonneg_right (abs_nonneg b))
    unfold orderCost
    linarith only [pow_le_pow_left₀ pos.le hm 2,mul_nonneg (pos.le.trans hm) hu,
      sq_nonneg (orderSize a b r),zero_le_one (α := ℝ)]
  have loss := half_loss r
  refine le_trans ?_ (mul_le_mul (le_add_of_nonneg_left hx) growth (by positivity)
    (add_nonneg hx (mul_nonneg amp loss.le)))
  have wide' := (div_le_iff₀ loss).mp wide
  have powered := wide'.trans (le_mul_of_one_le_right
    (mul_nonneg pos.le loss.le) (one_le_pow₀ (n := r) ha))
  have fact : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  rw [order_amp_formula,abs_of_pos pos,abs_of_pos hb]
  dsimp [b]
  field_simp
  linarith only [powered]

/-- The canonical exact last interval passes for all sufficiently large orders. -/
theorem ladder_eventual (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) (small : x < Real.exp (-orderCeiling a b)) :
    ∀ᶠ r in atTop, LadderCuts (|a|+|b|) (orderSize a b r) (|a| * orderAmp a b r) r 1 x := by
  filter_upwards [(order_remainder_limit a b).eventually_lt_const (sub_pos.mpr small)] with r hr
  have amp := mul_nonneg (abs_nonneg a) (order_amp_pos a b r)
  have bound : (x + |a| * orderAmp a b r) * Real.exp (orderCeiling a b) < 1 := by
    rw [← lt_div_iff₀ (Real.exp_pos _),one_div,← Real.exp_neg]
    linarith only [hr]
  have cost : orderCost (|a|+|b|) (orderSize a b r) 1 -
      orderCost (|a|+|b|) (orderSize a b r) 0 ≤ orderCeiling a b := by
    have hu := order_size_bound a b r
    have hm := mul_le_mul_of_nonneg_left hu (add_nonneg (abs_nonneg a) (abs_nonneg b))
    have sq := pow_le_pow_left₀ (order_size_pos a b r) hu 2
    unfold orderCeiling orderCost
    linarith only [hm,sq]
  have loss : orderLoss r (1-0) - orderLoss r (1-1) ≤ 1 := by
    simp only [orderLoss,sub_zero,sub_self,one_pow,zero_pow (Nat.succ_ne_zero _),zero_div]
    exact (sub_le_self _ (by positivity)).trans (div_le_self zero_le_one (by simp))
  refine .step (.endpt ?_) le_rfl le_rfl le_rfl le_rfl zero_le_one le_rfl
  exact lt_of_le_of_lt (mul_le_mul (add_le_add le_rfl (mul_le_of_le_one_right amp loss))
    (Real.exp_le_exp.mpr cost) (Real.exp_pos _).le (add_nonneg hx amp)) bound

theorem ladder_orders (K : ℕ) (R : ℝ) :
    ∃ a b x : ℝ, R ≤ a ∧ 0 < x ∧
      (∀ r ≤ K, ∀ y : ℝ, 0 ≤ y →
        ¬ Schedule (|a|+|b|) (orderSize a b r) (|a| * orderAmp a b r) r 0 y) ∧
      (∃ r > K, LadderCuts (|a|+|b|) (orderSize a b r) (|a| * orderAmp a b r) r 1 x) ∧
      (∀ w : Wind, SpatialPerturbation x w →
        NoBlowup (axisSine 0 1 1 a + axisSine 1 2 1 b + w)) := by
  obtain ⟨M,cap⟩ := ((Set.finite_Iic K).image ladderThreshold).bddAbove
  let a := max R (max (15/2) M)
  let b := 1/a^2
  let x := Real.exp (-orderCeiling a b) / 2
  have large : 15/2 ≤ a := (le_max_left _ _).trans (le_max_right _ _)
  have hx : 0 < x := half_pos (Real.exp_pos _)
  have small : x < Real.exp (-orderCeiling a b) := half_lt_self (Real.exp_pos _)
  refine ⟨a,b,x,le_max_left _ _,hx,?_,?_,?_⟩
  · intro r hr y hy s
    have wide : ladderThreshold r ≤ a := (cap ⟨r,hr,rfl⟩).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    exact ladder_reject (by linarith only [large]) wide hy (ladder_schedule s)
  · exact ((eventually_gt_atTop K).and (ladder_eventual a b hx.le small)).exists
  obtain ⟨big,high⟩ := ladder_edge large
  exact (ladder_region big (by rw [high]; norm_num) high.le).1 x small

end PeriodicFlow
