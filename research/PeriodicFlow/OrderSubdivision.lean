import PeriodicFlow.OrderSchedule

/-! A necessary condition at *every* decay level. Cuts may use exact
exponentials or outward enclosures and need no specified mesh size. -/
noncomputable section
namespace PeriodicFlow
open Set

inductive LadderCuts (m u A : ℝ) (r : ℕ) : ℝ → ℝ → Prop where
  | endpt {x : ℝ} (pass : x < 1) : LadderCuts m u A r 0 x
  | step {z t x y top bot : ℝ} (rest : LadderCuts m u A r t y)
      (left : z ≤ top) (cap : top ≤ 1) (right : bot ≤ t) (pos : 0 ≤ bot) (cut : t ≤ z)
      (next : (x + A * (orderLoss r (1-bot) - orderLoss r (1-top))) *
        Real.exp (orderCost m u top - orderCost m u bot) ≤ y) :
      LadderCuts m u A r z x

variable {m u A x a : ℝ} {r : ℕ}

set_option maxRecDepth 8192 in
private theorem from_schedule (s : Schedule m u A r a x) :
    LadderCuts m u A r (Real.exp (-a)) x := by
  have above {t z : ℝ} (ht : 0 ≤ t) (h : 1 ≤ z * (1+t/256)^256) : Real.exp (-t) ≤ z := by
    have hz : 0 ≤ z := nonneg_of_mul_nonneg_left (zero_le_one.trans h) (by positivity)
    have bound := support_exp_lower (c := t) 256 (by decide) (by positivity)
    norm_num only [Nat.cast_ofNat] at bound
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    exact h.trans (mul_le_mul_of_nonneg_left bound hz)
  have below {c : ℝ} (hc : c ≤ 256) : (1-c/256)^256 ≤ Real.exp (-c) := by
    have bound := support_exp_lower (c := -c) 256 (by decide) (by norm_num; linarith only [hc])
    simpa only [Nat.cast_ofNat,neg_div,← sub_eq_add_neg] using bound
  induction s with
  | last guard =>
    obtain ⟨ha,cap,upper,pass⟩ := guard
    exact .step (.endpt (guard_pass pass)) (above ha upper) cap le_rfl le_rfl
      (Real.exp_pos _).le le_rfl
  | @step a b x y top bot _ guard ih =>
    obtain ⟨ha,hab,hb,cap,upper,pos,lower,cost,advance,hy,_⟩ := guard
    refine .step ih (above ha upper) cap (lower.trans (below hb)) pos
      (Real.exp_le_exp.mpr (neg_le_neg hab.le)) ?_
    rw [← le_div_iff₀ (Real.exp_pos _),div_eq_mul_inv y,← Real.exp_neg]
    exact advance.le.trans (mul_le_mul_of_nonneg_left (below cost.le) hy)

theorem ladder_schedule (s : Schedule m u A r 0 x) : LadderCuts m u A r 1 x := by
  simpa only [neg_zero,Real.exp_zero] using from_schedule s

theorem ladder_at_level {z w : ℝ} (hA : 0 ≤ A) (cuts : LadderCuts m u A r z x)
    (hx : 0 ≤ x) (hw : 0 ≤ w) (inside : w ≤ z) :
    (x + A * (orderLoss r (1-w) - orderLoss r (1-z))) * Real.exp (orderCost m u w) < 1 := by
  have loss {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (le : s ≤ t) :
      orderLoss r (1-t) ≤ orderLoss r (1-s) :=
    ladder_loss_mono r ⟨sub_nonneg.mpr ht,sub_le_self _ (hs.trans le)⟩
      ⟨sub_nonneg.mpr (le.trans ht),sub_le_self _ hs⟩ (sub_le_sub_left le _)
  induction cuts generalizing w with
  | endpt pass =>
    rw [le_antisymm inside hw]
    simpa [orderCost] using pass
  | @step z t x y top bot _ left cap right pos cut next ih =>
    have bt := right.trans cut
    have z1 := left.trans cap
    have inc := loss pos cap (bt.trans left)
    have fee := ladder_cost_mono m u ⟨pos,bt.trans z1⟩ ⟨pos.trans (bt.trans left),cap⟩ (bt.trans left)
    have raised := le_trans (le_mul_of_one_le_right
      (add_nonneg hx (mul_nonneg hA (sub_nonneg.mpr inc)))
      (Real.one_le_exp_iff.mpr (sub_nonneg.mpr fee))) next
    have hy := (add_nonneg hx (mul_nonneg hA (sub_nonneg.mpr inc))).trans raised
    rcases le_total w bot with late | early
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
        (ih hy hw (late.trans right))
      linarith only [raised,mul_le_mul_of_nonneg_left (loss pos (cut.trans z1) right) hA,
        mul_le_mul_of_nonneg_left (loss (hw.trans inside) cap left) hA]
    have tail := ih hy pos right
    have paid : y * Real.exp (orderCost m u bot) < 1 := by
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) tail
      exact le_add_of_nonneg_right (mul_nonneg hA (sub_nonneg.mpr (loss pos (cut.trans z1) right)))
    have total := lt_of_le_of_lt (mul_le_mul_of_nonneg_right next
      (Real.exp_pos (orderCost m u bot)).le) paid
    rw [mul_assoc,← Real.exp_add,sub_add_cancel] at total
    refine lt_of_le_of_lt (mul_le_mul ?_ ?_ (Real.exp_pos _).le
      (add_nonneg hx (mul_nonneg hA (sub_nonneg.mpr inc)))) total
    · exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub
        (loss pos (inside.trans z1) early) (loss (hw.trans inside) cap left)) hA) _
    exact Real.exp_le_exp.mpr (ladder_cost_mono m u ⟨hw,inside.trans z1⟩
      ⟨hw.trans (inside.trans left),cap⟩ (inside.trans left))

theorem ladder_barrier (hA : 0 ≤ A) (hx : 0 ≤ x) (cuts : LadderCuts m u A r 1 x) :
    (x + A * orderLoss r (1/2)) * Real.exp (orderCost m u (1/2)) < 1 := by
  have cap := ladder_at_level (w := 1/2) hA cuts hx (by norm_num) (by norm_num)
  have zero : orderLoss r 0 = 0 := by simp [orderLoss]
  rwa [sub_self,zero,sub_zero,show (1:ℝ)-1/2 = 1/2 by norm_num] at cap

end PeriodicFlow
